# Scalar certificates for internally heated convection
Version 1.00 · 2026-12-12 · Reproducibility notes for the accompanying mathematical analysis.

## Verification

Use a clean Python environment with python-flint 0.9.0. The reference run used CPython 3.14.4. Install the single dependency with `python3 -m pip install -r requirements.txt` if needed. Then run

    python3 replay.py

The same command works with `--test`. Verification reads only this directory, requires no network or accelerator and makes no data files. The final line should be `PASS all scalar certificates and controls` with exit status zero. An exception or a nonzero exit code indicates failure. The `--integrity-only` mode checks the manifest using the Python standard library and does no mathematics. The SHA-256 file covers every distributed file except itself. The digest of the compressed archive in the paper protects the manifest.

## What is checked

1. The files `check.py` and `audit.py` evaluate the thin-layer and concave lower bounds at four heat Rayleigh numbers, recover all eight asymptotic powers and check the rounded coefficients and width conditions. They verify clamped trace polynomials, one-dimensional Green integrals, the wall comparison to the earlier kernel functional, and the constants in the rotation estimate.
2. For the mean temperature, `weights.json` supplies integers b_j for g(x) = sum b_j T_j(2x−1), with T_j the Chebyshev polynomials. The trial weight is g² divided by its integral on [0,1]. Polynomial arithmetic and integration use exact rational numbers. The fields h and c are exact decimal strings for layer width h R^(−5/17) and trial mean temperature c R^(−5/17). The mass field is 12 for two cold plates (IH1) or 3 for a thermally insulated floor (IH3). R equal to zero codes the limiting equation R^(−5/17) → 0. The program checks a positive residual uniformly over the allowed convective heat flux using 192-bit Arb enclosures.
3. The controls include reference moments, an inflated temperature coefficient, a zero polynomial and an excessive layer width. The deliberately inflated coefficients use the fixed seed 20261212. Each rejected variant must fail for the specified reason.
4. The lines labelled Zenodo upper bound the value of an earlier unconditional guarantee from above. They do not bound the physical flux from above. The AR envelope is a conservative evaluation of the earlier Arslan–Rojas formulas. The verification checks scalar inequalities. It does not solve the fluid equations, prove regularity or establish optimality.

## Optional search

The supplied certificates are sufficient for verification. To search for alternate witnesses, install NumPy and SciPy in addition to python-flint. The reference search used NumPy 2.5.5 and SciPy 1.18.1. Run on a fresh output path.

    python3 search.py --degree 7 --test
    python3 search.py --degree 7 --generate ../alternative.json
    python3 check.py --check ../alternative.json

Floating-point minimization can give different witnesses on other platforms. Only the exact and interval checks decide feasibility. No optimality of the selected polynomials is required.
