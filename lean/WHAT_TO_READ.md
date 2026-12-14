<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Reading Guide

To audit the mathematical faithfulness and soundness of this formalization end-to-end, read the files in the following order:

1. **`RegistryChallenge.lean`** — The sole compared theorem `GoluskinBottomHeatLossTarget.goluskin_bottom_heat_loss_core_theorems`, stated purely in Mathlib `v4.35.0` with zero custom definitions, zero custom interface structures, and zero custom axioms (`definition_names: []` in `comparator.json`), containing one intentional comparison placeholder.
2. **`RegistrySolution.lean`** — Exact signature-matched proof of `GoluskinBottomHeatLossTarget.goluskin_bottom_heat_loss_core_theorems`, assembling all five pillars directly from the unconditional `GoluskinBottomHeatLoss` library with zero open proofs and zero custom axioms.
3. **`CLAIM_MAP.tsv` & `PrintAxioms.lean`** — Complete 10-row index mapping the unified target theorem and its 9 supporting unconditional declarations to Sections 2–7, Theorems 1–3, Lemma 3.1, and Tables 2–4 of *Goluskin's (2016) Bottom Heat-Loss Conjecture Is True: Algebraic Bounds in Internally Heated Convection at All Prandtl Numbers*, together with automated `#print axioms` verification.
4. **Unconditional Proof Library (`GoluskinBottomHeatLoss/`):**
   - `Core.lean` & `ConductiveAndBalances.lean` — Shared definitions for IH1/IH3 conductive profiles, concave test functions, thin-layer Green kernels, wall-velocity regimes, rotating Stokes/NH-QG multipliers, Chebyshev witnesses, and the prior fixed-period functional, plus conductive balances.
   - `ConcaveAndThinLayer.lean` & `Theorem1Prefactors.lean` — Exponential and clipped-quadratic concave test-function coercivity, IH1/IH3 Green-kernel Cauchy–Schwarz sublayer pairing, master thin-layer optimization, and in-kernel certification of all 8 Table 3 prefactors for `R ≥ 10⁵` (Theorem 1).
   - `WallVelocityBounds.lean` & `ClampedBiharmonicTrace.lean` — Quantitative stress-free trace inequality (Lemma 3.1) with sharp peak `1/(6√3 λ)`, sharp clamped Poincaré bound `1/420`, `L^∞` interpolation, and `k`-cancelling fourth-order clamped Stokes mode bounds (Section 3.4).
   - `RotatingBounds.lean` — Exact rotating Stokes mode elimination, sharp `2^{2/3}/3` Stokes and NH-QG multiplier bounds, `36/(5π) r^{5/3}` series bound, rotating bottom bounds, common mean-temperature bound (`ρ ≥ 9.081`), and strict superiority over Zhang et al. (2026) (Theorem 2).
   - `StressFreeMeanTheory.lean` & `StressFreeMeanCertificates.lean` — Weighted wall-measurement Fubini–Cauchy–Schwarz inequality, uniform scalar residual reduction, and in-kernel certification of all 10 degree-7 Chebyshev polynomial witnesses in Table 4 (Theorem 3).
   - `PriorComparisonAndWeakTransfer.lean` — Exact monotonicity and monotone-partition Riemann upper enclosure of `𝓑[μ₀]`, Stokes-kernel probes, and weak-solution transfer inequality (Sections 4 and 7).
5. **`formalization.yaml` & `scripts/`** — Metadata, scope disclosure (clearly separating 3D Boussinesq PDE existence/regularity and companion offline numerical verification scripts outside this comparison), `scripts/check.sh`, `scripts/audit.py`, and `scripts/kernel_replay.sh`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
