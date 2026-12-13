#!/usr/bin/env python3
"""independent polynomial tests.
Version 1.00 · 2026-12-12 · rational moments and interval scaling checks.
"""
import argparse
from fractions import Fraction as Rat
from flint import arb, ctx, fmpq as Q, fmpq_poly as Poly
from check import power, velocity, flux, require, ball


def integrate(poly):
    return poly.integral()(1)


def clamped():
    pos = Poly([0,1])
    dist = pos*(1-pos)
    area = pos**2/2
    moment = pos**3/6
    residual = pos**3/3 - 4*area**2 + 12*area*moment - 12*moment**2
    require(residual == dist**3/3 and integrate(residual) == Q(1,420), "projection")
    profile = 4-6*pos
    require(integrate(profile) == 1 and integrate(pos*profile) == 0, "trace")
    kernel = -pos*(1-pos)**2
    require(kernel.derivative().derivative()==profile and kernel(1)==0 and
            kernel.derivative()(1)==0 and integrate(kernel**2)==Q(1,105), "remainder")
    trial = dist**2-dist**3/2
    first = trial.derivative().derivative()-16*trial
    source = (first.derivative().derivative()-16*first)/16
    require(source == -Q(1,4)+Q(75,4)*dist-14*dist**2-8*dist**3, "source")
    require(Q(75,4)-28*Q(1,4)-24*Q(1,16) > 0 and source(Q(1,2))==Q(55,16), "range")
    require(Q(7,8)/Q(55,16) > Q(1,4), "wall comparison")
    require(4*arb.pi()**2 < 40, "free comparison")


def dual_integrals():
    for twice_beta in (1,2,3,4):
        beta = Q(twice_beta,2)
        denom = (beta+1)*(beta+2)
        nominal = (1/(beta+2) - 1/(2*beta+3))/denom
        require(nominal == 1/((beta+2)**2*(2*beta+3)), "Dirichlet Green")
        mixed = (1/(beta+1) - 1/(2*beta+3))/denom
        require(mixed == 1/((beta+1)**2*(2*beta+3)), "mixed Green")


def split_constants():
    # log(t)^j t^p integrates to (-1)^j j!/(p+1)^(j+1)
    lognorm = 2 + 1 - 2 + Q(1,2) - 1 + Q(1,3)
    require(lognorm == Q(5,6), "Ding kernel")
    for dim in (2,3):
        tenth = 2**12 * (27*lognorm) * Q(dim+1,48)/8**6
        require(tenth == Q(15*(dim+1),2048), "Ding prefactor")


def all_scales():
    cases = [("energy", "1/2", "1/3"), ("free", "5/8", "5/16"),
             ("rotated_rigid", "3/4", "3/10"), ("rigid", "7/8", "7/24")]
    reported = {"energy": ("1.7306","2.3044"), "free": ("2.0316","3.9049"),
                "rotated_rigid": ("1.6518","2.8138"), "rigid": ("1.4197","2.1630")}
    for name, grow, decay in cases:
        for mass in (12,3):
            degree = 1 if mass == 12 else 2
            beta, speed = velocity(name, arb(1), mass)
            require(Rat(grow)/(1+beta)==Rat(decay), "slope")
            norm = ball(beta+3-degree)*ball(4*mass*(2*beta+3)).sqrt()
            size = power(degree*norm/(ball(2*(degree+beta+1))*speed),1/(1+beta))
            require(size*power(10**5,-Rat(decay)) < 1, "width")
            coeff = ball((beta+1)/(2*(beta+1+degree))) * size**degree
            require(coeff > ball(Rat(reported[name][degree-1])), "reported rounded coefficient")
            for exponent in range(5,9):
                ray = arb(10**exponent)
                computed, _ = flux(name,ray,mass)
                predicted = coeff*power(ray,-Rat(decay)*degree)
                require((computed-predicted).contains(0), "scaling mismatch")
            print(name, "IH1" if mass == 12 else "IH3", -Rat(decay)*degree,
                  coeff.str(16), "width at 1e5", (size*power(10**5,-Rat(decay))).str(9))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--test",action="store_true",required=True)
    parser.parse_args()
    ctx.prec=192
    clamped()
    dual_integrals()
    split_constants()
    all_scales()
    print("PASS rational algebra and scaling checks")


if __name__ == "__main__":
    main()
