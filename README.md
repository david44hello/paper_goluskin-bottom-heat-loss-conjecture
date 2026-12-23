# Goluskin's (2016) Bottom Heat-Loss Conjecture Is True: Algebraic Bounds in Internally Heated Convection at All Prandtl Numbers

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

- **Master record & proofs (MathPreprints):** https://mathpreprints.org/DYHBM.KZJTJ
- **Current public version:** v4 (December 23, 2026; first public version: December 13, 2026, 06:19 UTC)
- **Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25144899
- **Zenodo v4 DOI:** https://doi.org/10.5281/zenodo.25548848
- **Hexagon:** https://hexagonmath.org/2612.01598
- **Cryptographic timestamp proofs:** https://github.com/david44hello/paper_goluskin-bottom-heat-loss-conjecture/tree/main/timestamps

[Read the `v4` paper](paper/goluskin_bottom_heat_loss_conjecture_v4.pdf) · [`v4` LaTeX source](paper/goluskin_bottom_heat_loss_conjecture_v4.tex)

## Abstract

We prove Goluskin's (2016) Conjecture 2 in full. Between equally cold plates heated uniformly throughout the fluid volume, the bottom heat-loss fraction is at least 1.7306 R^(-1/3) for heat Rayleigh number R ≥ 10^5, in two and three dimensions, for all positive or infinite Prandtl numbers, with no-slip or stress-free boundaries, uniformly in horizontal periods and rotation, replacing an exponentially small guarantee with a power law free of profile assumptions. For an insulated floor (IH3), its mean temperature is at least 2.3044 R^(-2/3), the first arbitrary-Prandtl algebraic bound toward Goluskin's Conjecture 1 (R^(-1/3)). Sharper exponents hold for stress-free plates in 2D or at infinite Prandtl number (-5/16, -5/8) and at infinite Prandtl number for no-slip floors (-3/10, -3/5 with arbitrary rotation; -7/24, -7/12 without rotation on two no-slip plates). We also sharpen rotating and stress-free bulk mean-temperature bounds and extend all full-system estimates to energy solutions; rational and interval arithmetic certify the main prefactors.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_goluskin-bottom-heat-loss-conjecture/tree/v2.01/lean (checked with lake comparator using nanoda 0.4.32). The one theorem checked combines one-dimensional and numerical steps of the main results. For Theorem 1, these are the two concave test-function inequalities, the Green-kernel Cauchy–Schwarz pairing with its exact double integrals, the optimization of the master thin-layer bound, and all eight prefactors of Table 3 for R ≥ 10^5, computed from the velocity coefficients of Table 2. They also include the trace inequality of Lemma 3.1 for finite sine sums and the clamped Poincaré and interpolation bounds of Section 3.4. For Theorem 2, they are the rotating mode elimination, the multiplier and series bounds, the optimized bottom and mean-temperature bounds from their scalar hypotheses, and the fact that the right-hand side of (22) exceeds the intermediate and the large-ρ lower bound of Zhang et al. (2026, Theorem 1), with the constants quoted in Section 5, for ρ ≥ 14.33 and ρ ≥ 19.18, respectively. For Theorem 3, they are the weighted wall inequality, the scalar reduction, and all ten prefactors of Table 4. The monotonicity and the Riemann upper enclosure of the functional (28) of Section 7 are proved as well. The reduction of the Boussinesq and NH-QG equations to these scalar inequalities (the global balances, the energy and enstrophy estimates, and the transfer to energy solutions in Section 4) is not formalized, so Theorems 1, 2, and 3 are not formalized as stated.

## Contents

- `paper/goluskin_bottom_heat_loss_conjecture_v4.pdf` — Preprint PDF (`v4`, 20 pages; MD5 `fa01ad72aa192835494bd7b3003c89dd`)
- `paper/goluskin_bottom_heat_loss_conjecture_v4.tex` — Standalone LaTeX source (`v4`; MD5 `2bc7fbf83d4df0a81106f526cc4f8774`)
- `paper/` also keeps the files of version 1 (`v1.05`) and version 3. Version 2 is at https://doi.org/10.5281/zenodo.25349615
- `replay/heat-bounds-replay-v1.tar.gz` — Verification archive for the numerical constants (SHA-256 `fa1ee167114b57ca51f1def414f4e8fb2e0bfd402e8c697c6fc85d8f9b945e29`)
- `heat-bounds/` — The same archive, unpacked
- `SHA256SUMS` — SHA-256 checksums (excluding `timestamps/`)

## Computational Verification

To check the file manifest with the Python standard library only:

```bash
python3 heat-bounds/replay.py --integrity-only
```

To run the full verification in rational and interval arithmetic (`python-flint==0.9.0`, about 5 seconds on one CPU core):

```bash
pip install -r heat-bounds/requirements.txt
python3 heat-bounds/replay.py
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-22 22:34:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981239** (`2026-12-22 22:53:33 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:38:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Rights

The manuscript (`paper/`) and the verification files (`replay/`, `heat-bounds/`) are All rights reserved. The Lean 4 formalization (tag `v2.01`) is licensed under the Apache License, Version 2.0 (see `LICENSE` at that tag).
