#!/usr/bin/env python3
"""independent IHC certificates.
Version 1.00 · 2026-12-12 · convert rational exponents before Arb multiplication.
Run --test first, then --check weights.json. No optimizer is needed for verification.
"""
import argparse
from fractions import Fraction as Rat
import json
from pathlib import Path
from flint import arb, ctx, fmpq, fmpq_poly


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def ball(number):
    if isinstance(number, Rat):
        return arb(fmpq(number.numerator, number.denominator))
    return arb(number)


def power(number, exponent):
    ratio = Rat(exponent)
    return ball(number).root(ratio.denominator) ** ratio.numerator


def near(number):
    return f"{float(number):.10g}"


def floor_string(number):
    # A displayed lower endpoint is checked again as an exact rational.
    digits = 9 - int(f"{float(number):e}".split('e')[1])
    denom = 10 ** digits
    lower = int(float(number) * denom) - 1
    require(ball(Rat(lower, denom)) < number, "unsafe display rounding")
    return f"{lower/denom:.9e}"


def interval_optimal(leading, penalty, degree, gap):
    raw = power(degree * leading / (ball(degree + gap) * penalty), 1/gap)
    if raw > 1:
        return leading - penalty
    require(raw < 1, "layer width straddled one")
    return leading * ball(gap / (degree + gap)) * raw ** degree


def velocity(case, rayleigh, mass):
    energy = rayleigh / 2
    thermal = arb(1) / (4 * mass)
    if case == "energy":
        return Rat(1, 2), (energy / 2).sqrt()
    if case == "free":
        factor = rayleigh.sqrt() * energy.root(4)**3 * thermal.root(4)
        return Rat(1), (factor / (3*arb(3).sqrt())).sqrt()
    if case == "rotated_rigid":
        return Rat(3, 2), rayleigh.sqrt() * (energy * thermal).root(4) / arb(3).sqrt()
    require(case == "rigid", "unknown case")
    trace = arb(3).root(4) * (1 + 2/arb(105).sqrt()) / 2
    return Rat(2), trace * energy.root(8) * (rayleigh * thermal.sqrt()).root(4)**3


def flux(case, rayleigh, mass):
    beta, speed = velocity(case, rayleigh, mass)
    order = 1 if mass == 12 else 2
    normal = ball(beta + 3 - order) * ball(4 * mass * (2*beta + 3)).sqrt()
    layer = interval_optimal(arb(1)/2, speed/normal, order, beta+1)
    # The piecewise polynomial SOS test of the paper, independently optimized.
    slope = speed / ball(2*(beta+1)*(beta+2))
    gain = arb(1)/order
    simple = interval_optimal(gain/3, gain*slope, order, beta+1)
    return layer, simple


def legacy_zenodo_upper(rayleigh, rigid, divisions):
    # Upper bound for the *previous unconditional guarantee*, not actual B.
    # Lower wall-functions: z(1-z)/20 or z^2(1-z)^2/4. Lambda >= R/2.
    mass = arb(0)
    moment = arb(0)
    left, density = arb(0), arb(1)
    for index in range(1, divisions+1):
        right = (arb(index)/divisions)**2
        primitive = (right**3/3 - right**4/2 + right**5/5)/4 if rigid else (
            right**2/2 - right**3/3)/20
        lower = (-rayleigh * primitive / 2).exp()
        mass += (right-left)*lower
        moment += (right-left)*(right+left)*density/2
        left, density = right, lower
    return moment/mass


def arslan_envelope(rayleigh, rigid):
    if rigid:
        return power(rayleigh, "-2/3") - power(rayleigh, "-1/2") * (
            1-2*power(rayleigh, "-1/3")).log()
    return 2*power(rayleigh, "-40/29") - power(rayleigh, "-35/29") * (
        1-power(rayleigh, "-10/29")).log()


def exact_moments(coefficients):
    unit = fmpq_poly([1])
    var = fmpq_poly([0, 1])
    scaled = 2*var - 1
    modes = [unit, scaled]
    for index in range(2, len(coefficients)):
        modes.append(2*scaled*modes[-1] - modes[-2])
    shape = sum((fmpq(coef)*mode for coef, mode in zip(coefficients, modes)), fmpq_poly())
    squared = shape**2
    integral = squared.integral()(1)
    require(integral > 0, "zero profile")
    weight = squared / integral
    primitive = (var*weight).integral()
    first = primitive(1)
    second = (weight**2).integral()(1)
    third = ((first - primitive)**2).integral()(1)
    return first, second, third


def check_mean(sample):
    require(type(sample["R"]) is int and sample["R"] >= 0, "invalid scale")
    require(sample["cheb"] and all(type(a) is int for a in sample["cheb"]), "integer modes")
    mass = sample["mass"]
    first, second, third = map(arb, exact_moments(sample["cheb"]))
    width = ball(Rat(sample["h"]))
    coeff = ball(Rat(sample["c"]))
    scale = power(sample["R"], "-5/17") if sample["R"] else arb(0)
    layer = width * scale
    require(width > 0 and coeff > 0, "nonpositive scale")
    require(layer < arb(1)/(2 if mass == 12 else 1), "overlapping layers")
    cost = third * width**3 * coeff * coeff.root(4)/(3*arb(3).sqrt())
    heat = arb(1)/2
    if mass == 12:
        stationary = (3*cost/16).root(5)**4
        if stationary < heat:
            heat = stationary
        else:
            require(stationary > heat, "uncertain stationary point")
        left = 2*(arb(1)/2 - layer*first)**2 + 2*heat**2
    else:
        require(mass == 3, "bad mass")
        left = (1 - layer*first)**2
    right = coeff * second / width + cost*heat.root(4)**3
    require(left > right, f"failed mean inequality {sample} {left-right}")
    return coeff, left - right, scale


def test():
    require(exact_moments([1]) == (fmpq(1,2), fmpq(1), fmpq(2,15)), "constant profile")
    require(exact_moments([1,1])[0] == fmpq(3,4), "nonconstant profile")
    require(power(8, "-1/3").contains(fmpq(1,2)), "rational exponent")
    require(interval_optimal(arb(1)/2, arb(1)/4, 1, Rat(2)) < arb(1)/2, "interior")
    require(interval_optimal(arb(1)/2, arb(1)/16, 1, Rat(2)).contains(fmpq(7,16)), "clip")
    require(flux("free", arb(10**6), 12)[0] > arb("0.01"), "free comparison")
    sample = dict(R=10**6, mass=12, c="1/10", h="2", cheb=[1])
    check_mean(sample)
    try:
        check_mean(dict(sample, c="20"))
    except ArithmeticError:
        pass
    else:
        raise ArithmeticError("invalid mean bound passed")
    print("PASS exact profiles, clipping, powers, positive and negative controls")


def rotation():
    const = (arb(3)/4).sqrt() * arb(2).root(3)**2 / 3 * (36/(5*arb.pi())).sqrt()
    width = (5/(2*const)).root(4)**3
    leading = 4/(5*const*width.root(3))
    correction = width.root(3)**2/const
    print("rotation C, width multiplier, threshold, leading and correction")
    print(*(item.str(18) for item in (const, width, (2*width).root(3)**4, leading, correction)))
    require(leading > ball(Rat("0.83697")), "leading constant")
    require(correction < ball(Rat("2.73646")), "correction")
    require((2*width).root(3)**4 < ball(Rat("9.081")), "layer threshold")
    require(ball(Rat("0.17697"))*power(Rat("19.2"),"3/4") > ball(Rat("1.22646")),
            "rotating comparison at threshold")


def floors():
    for mass in (12, 3):
        cases = ("energy", "free", "rotated_rigid", "rigid")
        print("IH", 1 if mass == 12 else 3, "thin-layer lower bounds then SOS lower bounds")
        print("R", *cases, *cases)
        for exponent in range(5, 9):
            ray = arb(10**exponent)
            values = [flux(case, ray, mass) for case in cases]
            require(all(weak > 0 and strong > weak for strong, weak in values), "SOS and layer")
            print(10**exponent, *(floor_string(pair[idx]) for idx in range(2) for pair in values))
            if mass == 12:
                for rigid, index in ((False,1), (True,3)):
                    previous = legacy_zenodo_upper(ray, rigid, 4096)
                    old = arslan_envelope(ray, rigid)
                    require(values[index][0] > previous and values[index][0] > old, "IH1 comparison")
                    print(cases[index], "Zenodo upper, AR envelope", previous.str(13), old.str(13))
            else:
                require(values[3][0] > arb("0.011")/ray**4, "IH3 comparison")


def run_check(path):
    weights = json.loads(path.read_text())
    required = {(mass, ray) for mass in (3,12) for ray in (0,10**5,10**6,10**7,10**8)}
    require(len(weights) == len(required) and {(item['mass'],item['R']) for item in weights} == required,
            "missing or repeated mean result")
    print("mass R certified_mean_coeff slack lower_bound_or_limit_coeff")
    for sample in weights:
        coeff, slack, scale = check_mean(sample)
        bound = coeff * scale if sample["R"] else coeff
        print(sample["mass"], sample["R"], sample["c"], near(slack), floor_string(bound))
    floors()
    rotation()
    print("PASS IHC certificates")


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--test", action="store_true")
    mode.add_argument("--check", type=Path)
    options = parser.parse_args()
    ctx.prec = 192
    test()
    if options.check:
        run_check(options.check)


if __name__ == "__main__":
    main()
