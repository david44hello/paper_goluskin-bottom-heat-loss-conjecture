# Goluskin's (2016) Bottom Heat-Loss Conjecture Is True: Algebraic Bounds in Internally Heated Convection at All Prandtl Numbers

**Author:** Dave Goel  
**Version:** v1.05 (December 12, 2026)

## Overview

This repository accompanies the preprint:

> **Goluskin's (2016) Bottom Heat-Loss Conjecture Is True: Algebraic Bounds in Internally Heated Convection at All Prandtl Numbers**  
> Dave Goel

We prove Goluskin's (2016) Conjecture 2 in full. Between equally cold plates heated uniformly throughout the fluid volume, the bottom heat-loss fraction is at least $1.7306\,R^{-1/3}$ for heat Rayleigh number $R \ge 10^5$, in two and three dimensions, for all positive or infinite Prandtl numbers, with no-slip or stress-free boundaries, uniformly in horizontal periods and rotation, replacing an exponentially small guarantee with a power law free of profile assumptions. For an insulated floor (IH3), its mean temperature is at least $2.3044\,R^{-2/3}$, the first arbitrary-Prandtl algebraic bound toward Goluskin's Conjecture 1 ($R^{-1/3}$). Sharper exponents hold for stress-free plates in 2D or at infinite Prandtl number ($-5/16$, $-5/8$) and at infinite Prandtl number for no-slip floors ($-3/10$, $-3/5$ with arbitrary rotation; $-7/24$, $-7/12$ without rotation on two no-slip plates). We also sharpen rotating and stress-free bulk mean-temperature bounds and extend all full-system estimates to energy solutions; rational and interval arithmetic certify the main prefactors.

## Contents

- `paper/goluskin_bottom_heat_loss_conjecture_v1.05.pdf` — the preprint (19 pages).
- `paper/goluskin_bottom_heat_loss_conjecture_v1.05.tex` — self-contained single-file LaTeX source of the PDF above.
- `replay/heat-bounds-replay-v1.tar.gz` — byte-identical frozen verification archive (`SHA-256: fa1ee167114b57ca51f1def414f4e8fb2e0bfd402e8c697c6fc85d8f9b945e29`).
- `heat-bounds/` — unpacked verification suite (`replay.py`, `check.py`, `audit.py`, `weights.json`, `SHA256SUMS`, `requirements.txt`, `search.py`, `README.md`).

## Computational Verification

To verify the file manifest using only the Python standard library:

```bash
python3 heat-bounds/replay.py --integrity-only
```

To execute the full rational polynomial and 192-bit Arb interval-arithmetic verification (`python-flint==0.9.0`, ~5 seconds on a single CPU core):

```bash
pip install -r heat-bounds/requirements.txt
python3 heat-bounds/replay.py
```

## License

All rights reserved.
