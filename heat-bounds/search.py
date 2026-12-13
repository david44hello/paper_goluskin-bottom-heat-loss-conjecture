#!/usr/bin/env python3
"""Chebyshev trial search.
Version 1.00 · 2026-12-12 · floating-point candidates, checked separately by check.py.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from numpy.polynomial import chebyshev as cheb
from scipy.optimize import minimize, brentq


class Profiles:
    """Tabulate Gauss integration and indefinite integration in the Chebyshev basis."""
    def __init__(self, degree):
        self.degree = degree
        nodes, quad = np.polynomial.legendre.leggauss(2*degree+5)
        self.nodes, self.weights = (nodes+1)/2, quad/2
        self.basis = cheb.chebvander(nodes, degree)
        # y*f(y) has degree <= 2d+1. Integrate its interpolant exactly in real arithmetic.
        matrix = cheb.chebvander(nodes, 2*degree+1)
        prim = cheb.chebint(np.eye(2*degree+2), axis=0, lbnd=1, scl=-0.5)
        primitive = cheb.chebvander(nodes, 2*degree+2) @ prim
        self.tail = primitive @ np.linalg.pinv(matrix) * self.nodes

    def moments(self, coeff):
        values = (self.basis @ coeff)**2
        weight = values / (self.weights @ values)
        tail = self.tail @ weight
        return (self.weights @ (weight*self.nodes), self.weights @ weight**2,
                self.weights @ tail**2)


def residual(mass, scale, width, moments, coeff):
    first, second, third = moments
    cost = third * width**3 * coeff**1.25 / (3*np.sqrt(3))
    if mass == 12:
        heat = min(0.5, (3*cost/16)**0.8)
        available = 2*(0.5 - scale*width*first)**2 + 2*heat**2
    else:
        heat = 0.5
        available = (1 - scale*width*first)**2
    return available - coeff*second/width - cost*heat**0.75


def search(profiles, mass, rayleigh):
    scale = float(rayleigh)**(-5/17) if rayleigh else 0.0
    max_width = min(14, (0.499 if mass == 12 else 0.999)/scale) if rayleigh else 14

    def objective(vector):
        width = vector[0]
        moments = profiles.moments(np.r_[1.,vector[1:]])
        return -brentq(lambda coeff: residual(mass, scale, width, moments, coeff), 0, 100)

    initial = np.zeros(profiles.degree+1)
    initial[0] = min(max_width, 6.)
    initial[1] = -0.6
    result = minimize(objective, initial, method="L-BFGS-B",
                      bounds=[(0.1,max_width)] + [(-4.,4.)]*profiles.degree,
                      options={"ftol":1e-12,"gtol":1e-7,"maxiter":500,"maxls":50})
    if not result.success:
        raise ValueError(str(result))
    digits = 10**8
    numbers = [int(round(term*digits)) for term in np.r_[1.,result.x[1:]]]
    return dict(mass=mass, R=rayleigh, cheb=numbers, h=f"{result.x[0]:.9f}",
                c=f"{-result.fun-1e-6:.8f}")


def test(profiles):
    vector = np.zeros(profiles.degree+1)
    vector[0] = 1
    np.testing.assert_allclose(profiles.moments(vector), [1/2,1,2/15], rtol=1e-12)
    vector[1] = 1
    np.testing.assert_allclose(profiles.moments(vector), [3/4,9/5,2/5], rtol=1e-12)
    if residual(12, 0, 2, (1/2,1,2/15), 0.1) <= 0:
        raise ValueError("positive control failed")
    print("PASS Chebyshev integration controls")


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--test', action='store_true')
    mode.add_argument('--generate', type=Path)
    parser.add_argument('--degree', type=int, required=True)
    args = parser.parse_args()
    if args.degree < 1:
        parser.error("the degree must be positive")
    profiles = Profiles(args.degree)
    test(profiles)
    if args.generate:
        rows = []
        for mass in (12,3):
            for ray in (10**5,10**6,10**7,10**8,0):
                row = search(profiles,mass,ray)
                print(row)
                rows.append(row)
        with args.generate.open("x") as stream:
            json.dump(rows,stream,indent=2)
            stream.write("\n")


if __name__ == "__main__":
    main()
