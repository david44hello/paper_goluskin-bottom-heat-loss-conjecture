<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Goluskin's (2016) Bottom Heat-Loss Conjecture Theorems (Lean 4.35.0)

Standalone, zero-custom-definition pure-Mathlib `v4.35.0` formalization of the five unconditional analytical pillars of *Goluskin's (2016) Bottom Heat-Loss Conjecture Is True: Algebraic Bounds in Internally Heated Convection at All Prandtl Numbers* ([Concept DOI `10.5281/zenodo.25144900`](https://doi.org/10.5281/zenodo.25144900)).

## Quick Verification

From this `lean/` directory (with Lean `v4.35.0` via `elan` and Mathlib `v4.35.0` fetched):

```bash
bash scripts/check.sh
```

This checks:
1. `sha256sum -c FROZEN_STATEMENTS_SHA256SUMS` (frozen statements, proof modules, claim map, axiom probe, and comparator config).
2. `python3 -B scripts/audit.py --scan` (zero forbidden constructs across all `.lean` files; sole intentional `sorry` in `RegistryChallenge.lean`).
3. `lake build GoluskinBottomHeatLoss RegistrySolution RegistryChallenge` (cold compilation in `module` mode).
4. `python3 -B scripts/audit.py` (`lake env lean PrintAxioms.lean` confirming all 10 mapped declarations depend strictly on `[propext, Classical.choice, Quot.sound]`).

## Independent Kernel Replay

To replay compiled `.olean` modules through native `leanchecker` and full-export checkers:

```bash
bash scripts/kernel_replay.sh
```

## Layout

- `RegistryChallenge.lean` — Zero-custom-definition pure-Mathlib target theorem `GoluskinBottomHeatLossTarget.goluskin_bottom_heat_loss_core_theorems` (sole intentional `sorry`).
- `RegistrySolution.lean` — Complete proof of `GoluskinBottomHeatLossTarget.goluskin_bottom_heat_loss_core_theorems` from `GoluskinBottomHeatLoss`.
- `comparator.json` — Comparator specification (`definition_names: []`, `enable_nanoda: true`, standard axioms only).
- `GoluskinBottomHeatLoss/` — Unconditional pure-Mathlib library (`Core.lean` plus 9 proof modules covering Sections 2–7 and Tables 2–4).
- `CLAIM_MAP.tsv`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS`, `formalization.yaml`, `WHAT_TO_READ.md`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
