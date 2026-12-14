/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import GoluskinBottomHeatLoss.Core

/-!
# Weak-Solution Transfer, Prior Functional Monotonicity, and Stokes Probe Bounds (Sections 4 & 7)

Unconditional pure-Mathlib proofs of `sec4_and_sec7_weak_transfer_and_comparison`:
1. Weak-solution energy-difference transfer inequality (Section 4, Eq. (19));
2. Monotonicity of the prior fixed-period functional `𝓑[μ₀]` under pointwise increases of `μ₀`
   (Section 7, Eq. (25));
3. Stress-free (`p₀/20`) and no-slip (`p₀²/4`) Stokes-kernel probe lower bounds (Section 7);
4. Monotone-partition Riemann upper enclosure theorem for `𝓑[μ₀]` (Section 7);
5. Static conductive-state non-vacuity witness (`Q = E = H = 0`, `Θ = 1/m`, `Y = 1/2`).
-/

@[expose] public section

namespace GoluskinBottomHeatLoss

open scoped BigOperators
open MeasureTheory

/-! ### Part 1: Weak-Solution Energy-Difference Transfer (Section 4, Eq. (19)) -/

private lemma weak_transfer_ineq (τ Z_end Z_grad T_in U_diff : ℝ)
    (_hτ : 0 < τ) (hZg : 0 ≤ Z_grad) (hUd : 0 ≤ U_diff)
    (h : (1 / 2 : ℝ) * Z_end + Z_grad ≤
      (1 / 2 : ℝ) * T_in + τ * Real.sqrt U_diff * Real.sqrt Z_grad) :
    Z_end + Z_grad ≤ T_in + τ ^ 2 * U_diff := by
  have hsq : 0 ≤ (τ * Real.sqrt U_diff - Real.sqrt Z_grad) ^ 2 := sq_nonneg _
  have hU : (Real.sqrt U_diff) ^ 2 = U_diff := Real.sq_sqrt hUd
  have hZ : (Real.sqrt Z_grad) ^ 2 = Z_grad := Real.sq_sqrt hZg
  have hyoung : 2 * (τ * Real.sqrt U_diff * Real.sqrt Z_grad) ≤ τ ^ 2 * U_diff + Z_grad := by
    nlinarith
  linarith

/-! ### Part 2: Monotonicity of `priorBoundFunctional` (Section 7, Eq. (25)) -/

private lemma continuous_exp_neg_primitive {μ : ℝ → ℝ} (hμ : Continuous μ) :
    Continuous (fun z : ℝ => Real.exp (-(∫ y in (0 : ℝ)..z, μ y))) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable μ volume a b := fun a b =>
    hμ.intervalIntegrable a b
  have hprim : Continuous (fun z : ℝ => ∫ y in (0 : ℝ)..z, μ y) :=
    intervalIntegral.continuous_primitive (μ := volume) hint 0
  exact Real.continuous_exp.comp hprim.neg

private lemma antitoneOn_exp_neg_primitive_diff {μ1 μ2 : ℝ → ℝ}
    (h1 : Continuous μ1) (h2 : Continuous μ2)
    (hle : ∀ z ∈ Set.Icc (0 : ℝ) 1, μ1 z ≤ μ2 z) :
    AntitoneOn (fun z : ℝ => Real.exp (-(∫ y in (0 : ℝ)..z, (μ2 y - μ1 y)))) (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff]
  have hsub : Continuous (fun y => μ2 y - μ1 y) := h2.sub h1
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hsub.intervalIntegrable 0 a) (hsub.intervalIntegrable a b)
  have hnonneg : 0 ≤ ∫ y in a..b, (μ2 y - μ1 y) := by
    apply intervalIntegral.integral_nonneg hab
    intro y hy
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha.1 hy.1, le_trans hy.2 hb.2⟩
    linarith [hle y hy01]
  linarith

private lemma prior_functional_antitone (μ1 μ2 : ℝ → ℝ)
    (h1 : Continuous μ1) (h2 : Continuous μ2)
    (hle : ∀ z ∈ Set.Icc (0 : ℝ) 1, μ1 z ≤ μ2 z) :
    priorBoundFunctional μ2 ≤ priorBoundFunctional μ1 := by
  set w1 : ℝ → ℝ := fun z => Real.exp (-(∫ y in (0 : ℝ)..z, μ1 y))
  set w2 : ℝ → ℝ := fun z => Real.exp (-(∫ y in (0 : ℝ)..z, μ2 y))
  set q : ℝ → ℝ := fun z => Real.exp (-(∫ y in (0 : ℝ)..z, (μ2 y - μ1 y)))
  have hw1_cont : Continuous w1 := continuous_exp_neg_primitive h1
  have hw2_cont : Continuous w2 := continuous_exp_neg_primitive h2
  have hq_cont : Continuous q := continuous_exp_neg_primitive (h2.sub h1)
  have hq_anti : AntitoneOn q (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_exp_neg_primitive_diff h1 h2 hle
  have hw2_eq : ∀ z : ℝ, w2 z = q z * w1 z := by
    intro z
    dsimp only [w1, w2, q]
    rw [← Real.exp_add]
    congr 1
    rw [intervalIntegral.integral_sub (h2.intervalIntegrable 0 z) (h1.intervalIntegrable 0 z)]
    ring
  have hW1_pos : 0 < ∫ z in (0 : ℝ)..1, w1 z := by
    apply intervalIntegral.integral_pos (by norm_num) hw1_cont.continuousOn
    · intro x _; exact le_of_lt (Real.exp_pos _)
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, Real.exp_pos _⟩
  have hW2_pos : 0 < ∫ z in (0 : ℝ)..1, w2 z := by
    apply intervalIntegral.integral_pos (by norm_num) hw2_cont.continuousOn
    · intro x _; exact le_of_lt (Real.exp_pos _)
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, Real.exp_pos _⟩
  -- Define inner integral g(z) = ∫_0^1 (z - z') (q z - q z') w1 z w1 z' dz' ≤ 0
  set I1 : ℝ := ∫ z in (0 : ℝ)..1, w1 z
  set I2 : ℝ := ∫ z in (0 : ℝ)..1, w2 z
  set J1 : ℝ := ∫ z in (0 : ℝ)..1, z * w1 z
  set J2 : ℝ := ∫ z in (0 : ℝ)..1, z * w2 z
  have hzw1_int : IntervalIntegrable (fun z' => z' * w1 z') volume 0 1 :=
    (continuous_id.mul hw1_cont).intervalIntegrable 0 1
  have hzw2_int : IntervalIntegrable (fun z' => z' * w2 z') volume 0 1 :=
    (continuous_id.mul hw2_cont).intervalIntegrable 0 1
  have hw1_int : IntervalIntegrable w1 volume 0 1 := hw1_cont.intervalIntegrable 0 1
  have hw2_int : IntervalIntegrable w2 volume 0 1 := hw2_cont.intervalIntegrable 0 1
  have hinner_eq : ∀ z : ℝ,
      (∫ z' in (0 : ℝ)..1, (z - z') * (q z - q z') * w1 z * w1 z') =
        (z * w2 z) * I1 - (z * w1 z) * I2 - w2 z * J1 + w1 z * J2 := by
    intro z
    have hpt : ∀ z' : ℝ,
        (z - z') * (q z - q z') * w1 z * w1 z' =
          (z * w2 z) * w1 z' - (z * w1 z) * w2 z' - w2 z * (z' * w1 z') +
            w1 z * (z' * w2 z') := by
      intro z'
      rw [hw2_eq z, hw2_eq z']
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_sub]
    · simp only [intervalIntegral.integral_const_mul, I1, I2, J1, J2]
    · exact hw1_int.const_mul _
    · exact hw2_int.const_mul _
    · exact (hw1_int.const_mul _).sub (hw2_int.const_mul _)
    · exact hzw1_int.const_mul _
    · exact ((hw1_int.const_mul _).sub (hw2_int.const_mul _)).sub (hzw1_int.const_mul _)
    · exact hzw2_int.const_mul _
  have hinner_nonpos : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (∫ z' in (0 : ℝ)..1, (z - z') * (q z - q z') * w1 z * w1 z') ≤ 0 := by
    intro z hz
    have hle0 : (∫ z' in (0 : ℝ)..1, (z - z') * (q z - q z') * w1 z * w1 z') ≤
        ∫ _z' in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact (((continuous_const.sub continuous_id).mul (continuous_const.sub hq_cont)).mul
          continuous_const |>.mul hw1_cont).intervalIntegrable 0 1
      · exact continuous_const.intervalIntegrable 0 1
      · intro z' hz'
        have hprod : (z - z') * (q z - q z') ≤ 0 := by
          rcases le_total z z' with hle' | hle'
          · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle')
              (sub_nonneg.mpr (hq_anti hz hz' hle'))
          · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle')
              (sub_nonpos.mpr (hq_anti hz' hz hle'))
        have hw_pos : 0 ≤ w1 z * w1 z' :=
          mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
        have : (z - z') * (q z - q z') * (w1 z * w1 z') ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hprod hw_pos
        linarith
    simpa only [intervalIntegral.integral_zero] using hle0
  have houter_nonpos :
      (∫ z in (0 : ℝ)..1,
        ((z * w2 z) * I1 - (z * w1 z) * I2 - w2 z * J1 + w1 z * J2)) ≤ 0 := by
    have hle0 : (∫ z in (0 : ℝ)..1,
        ((z * w2 z) * I1 - (z * w1 z) * I2 - w2 z * J1 + w1 z * J2)) ≤
        ∫ _z in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact (((hzw2_int.mul_const I1).sub (hzw1_int.mul_const I2)).sub
          (hw2_int.mul_const J1)).add (hw1_int.mul_const J2)
      · exact continuous_const.intervalIntegrable 0 1
      · intro z hz
        rw [← hinner_eq z]
        exact hinner_nonpos z hz
    simpa only [intervalIntegral.integral_zero] using hle0
  have houter_eval :
      (∫ z in (0 : ℝ)..1,
        ((z * w2 z) * I1 - (z * w1 z) * I2 - w2 z * J1 + w1 z * J2)) =
        2 * (J2 * I1 - J1 * I2) := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_sub]
    · simp only [intervalIntegral.integral_mul_const, I1, I2, J1, J2]
      ring
    · exact hzw2_int.mul_const _
    · exact hzw1_int.mul_const _
    · exact (hzw2_int.mul_const _).sub (hzw1_int.mul_const _)
    · exact hw2_int.mul_const _
    · exact ((hzw2_int.mul_const _).sub (hzw1_int.mul_const _)).sub (hw2_int.mul_const _)
    · exact hw1_int.mul_const _
  rw [houter_eval] at houter_nonpos
  unfold priorBoundFunctional
  change J2 / I2 ≤ J1 / I1
  rw [div_le_div_iff₀ hW2_pos hW1_pos]
  linarith

/-! ### Part 3: Stress-Free Stokes-Kernel Probe Lower Bound (Section 7) -/

private lemma sf_probe_bounds (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    2 * (z * (1 - z)) ≤ Real.sin (Real.pi * z) ∧
    (1 / 20 : ℝ) < 2 / (4 * Real.pi ^ 2) ∧
    z * (1 - z) / 20 ≤ Real.sin (Real.pi * z) / (4 * Real.pi ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsin : 2 * (z * (1 - z)) ≤ Real.sin (Real.pi * z) := by
    rcases le_total z (1 / 2 : ℝ) with hle | hge
    · have hx0 : 0 ≤ Real.pi * z := mul_nonneg (le_of_lt hpi_pos) hz.1
      have hx1 : Real.pi * z ≤ Real.pi / 2 := by nlinarith
      have hlin : (2 / Real.pi) * (Real.pi * z) ≤ Real.sin (Real.pi * z) :=
        Real.mul_le_sin hx0 hx1
      have hsimp : (2 / Real.pi) * (Real.pi * z) = 2 * z := by field_simp
      rw [hsimp] at hlin
      nlinarith [hz.1, hz.2]
    · have h1 : 0 ≤ 1 - z := by linarith [hz.2]
      have h2 : 1 - z ≤ 1 / 2 := by linarith
      have hx0 : 0 ≤ Real.pi * (1 - z) := mul_nonneg (le_of_lt hpi_pos) h1
      have hx1 : Real.pi * (1 - z) ≤ Real.pi / 2 := by nlinarith
      have hlin : (2 / Real.pi) * (Real.pi * (1 - z)) ≤ Real.sin (Real.pi * (1 - z)) :=
        Real.mul_le_sin hx0 hx1
      have hsimp : (2 / Real.pi) * (Real.pi * (1 - z)) = 2 * (1 - z) := by field_simp
      rw [hsimp] at hlin
      have hsym : Real.sin (Real.pi * (1 - z)) = Real.sin (Real.pi * z) := by
        have : Real.pi * (1 - z) = Real.pi - Real.pi * z := by ring
        rw [this, Real.sin_pi_sub]
      rw [hsym] at hlin
      nlinarith [hz.1, hz.2]
  have hpi2_lt : Real.pi ^ 2 < 10 := by
    have hlt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [hpi_pos]
  have hpi2_pos : 0 < 4 * Real.pi ^ 2 := by positivity
  have hconst : (1 / 20 : ℝ) < 2 / (4 * Real.pi ^ 2) := by
    rw [div_lt_div_iff₀ (by norm_num) hpi2_pos]
    linarith
  have hcomb : z * (1 - z) / 20 ≤ Real.sin (Real.pi * z) / (4 * Real.pi ^ 2) := by
    have hp0 : 0 ≤ z * (1 - z) := mul_nonneg hz.1 (by linarith [hz.2])
    have h1 : z * (1 - z) * (1 / 20 : ℝ) ≤ z * (1 - z) * (2 / (4 * Real.pi ^ 2)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hconst) hp0
    have h2 : 2 * (z * (1 - z)) / (4 * Real.pi ^ 2) ≤ Real.sin (Real.pi * z) / (4 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_right hsin (le_of_lt hpi2_pos)
    linarith [show z * (1 - z) / 20 = z * (1 - z) * (1 / 20) by ring,
      show z * (1 - z) * (2 / (4 * Real.pi ^ 2)) = 2 * (z * (1 - z)) / (4 * Real.pi ^ 2) by ring]
  exact ⟨hsin, hconst, hcomb⟩

/-! ### Part 4: Clamped No-Slip Stokes-Kernel Probe Lower Bound (Section 7) -/

private lemma hasDerivAt_clampedProbeResponse (z : ℝ) :
    HasDerivAt clampedProbeResponse
      (2 * z - (15 / 2 : ℝ) * z ^ 2 + 10 * z ^ 3 - (15 / 2 : ℝ) * z ^ 4 + 3 * z ^ 5) z := by
  have heq : clampedProbeResponse = fun x : ℝ =>
      x ^ 2 - (5 / 2 : ℝ) * x ^ 3 + (5 / 2 : ℝ) * x ^ 4 -
        (3 / 2 : ℝ) * x ^ 5 + (1 / 2 : ℝ) * x ^ 6 := by
    ext x; unfold clampedProbeResponse; ring
  rw [heq]
  convert (((((hasDerivAt_pow 2 z).sub ((hasDerivAt_pow 3 z).const_mul (5 / 2 : ℝ))).add
    ((hasDerivAt_pow 4 z).const_mul (5 / 2 : ℝ))).sub
    ((hasDerivAt_pow 5 z).const_mul (3 / 2 : ℝ))).add
    ((hasDerivAt_pow 6 z).const_mul (1 / 2 : ℝ))) using 1
  ring

private lemma deriv_clampedProbeResponse_eq :
    deriv clampedProbeResponse = fun z : ℝ =>
      2 * z - (15 / 2 : ℝ) * z ^ 2 + 10 * z ^ 3 - (15 / 2 : ℝ) * z ^ 4 + 3 * z ^ 5 := by
  ext z
  exact (hasDerivAt_clampedProbeResponse z).deriv

private lemma hasDerivAt_clampedProbeResponse_d1 (z : ℝ) :
    HasDerivAt (deriv clampedProbeResponse)
      (2 - 15 * z + 30 * z ^ 2 - 30 * z ^ 3 + 15 * z ^ 4) z := by
  rw [deriv_clampedProbeResponse_eq]
  have h := (((((hasDerivAt_id z).const_mul 2).sub
    ((hasDerivAt_pow 2 z).const_mul (15 / 2 : ℝ))).add
    ((hasDerivAt_pow 3 z).const_mul 10)).sub
    ((hasDerivAt_pow 4 z).const_mul (15 / 2 : ℝ))).add
    ((hasDerivAt_pow 5 z).const_mul 3)
  convert h using 1
  · ext x; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
  · norm_num; ring

private lemma deriv2_clampedProbeResponse_eq :
    deriv (deriv clampedProbeResponse) = fun z : ℝ =>
      2 - 15 * z + 30 * z ^ 2 - 30 * z ^ 3 + 15 * z ^ 4 := by
  ext z
  exact (hasDerivAt_clampedProbeResponse_d1 z).deriv

private lemma hasDerivAt_clampedProbeResponse_d2 (z : ℝ) :
    HasDerivAt (deriv (deriv clampedProbeResponse))
      (-15 + 60 * z - 90 * z ^ 2 + 60 * z ^ 3) z := by
  rw [deriv2_clampedProbeResponse_eq]
  have h := (((((hasDerivAt_const z (2 : ℝ)).sub ((hasDerivAt_id z).const_mul 15)).add
    ((hasDerivAt_pow 2 z).const_mul 30)).sub
    ((hasDerivAt_pow 3 z).const_mul 30)).add
    ((hasDerivAt_pow 4 z).const_mul 15))
  convert h using 1
  · ext x; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
  · norm_num; ring

private lemma deriv3_clampedProbeResponse_eq :
    deriv (deriv (deriv clampedProbeResponse)) = fun z : ℝ =>
      -15 + 60 * z - 90 * z ^ 2 + 60 * z ^ 3 := by
  ext z
  exact (hasDerivAt_clampedProbeResponse_d2 z).deriv

private lemma hasDerivAt_clampedProbeResponse_d3 (z : ℝ) :
    HasDerivAt (deriv (deriv (deriv clampedProbeResponse)))
      (60 - 180 * z + 180 * z ^ 2) z := by
  rw [deriv3_clampedProbeResponse_eq]
  have h := ((((hasDerivAt_const z (-15 : ℝ)).add ((hasDerivAt_id z).const_mul 60)).sub
    ((hasDerivAt_pow 2 z).const_mul 90)).add
    ((hasDerivAt_pow 3 z).const_mul 60))
  convert h using 1
  · ext x; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
  · norm_num; ring

private lemma iteratedDeriv4_clampedProbeResponse (z : ℝ) :
    iteratedDeriv 4 clampedProbeResponse z = 60 - 180 * z + 180 * z ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_clampedProbeResponse_d3 z).deriv

private lemma noslip_probe_bounds :
    clampedProbeResponse 0 = 0 ∧ clampedProbeResponse 1 = 0 ∧
    deriv clampedProbeResponse 0 = 0 ∧ deriv clampedProbeResponse 1 = 0 ∧
    (∀ z : ℝ,
      (iteratedDeriv 4 clampedProbeResponse z -
        32 * deriv (deriv clampedProbeResponse) z +
        256 * clampedProbeResponse z) / 16 =
        -(1 / 4 : ℝ) + (75 / 4 : ℝ) * (z * (1 - z)) -
          14 * (z * (1 - z)) ^ 2 - 8 * (z * (1 - z)) ^ 3) ∧
    (∀ z ∈ Set.Icc (0 : ℝ) 1,
      |(iteratedDeriv 4 clampedProbeResponse z -
        32 * deriv (deriv clampedProbeResponse) z +
        256 * clampedProbeResponse z) / 16| ≤ 55 / 16 ∧
      (z * (1 - z)) ^ 2 / 4 ≤ clampedProbeResponse z / (55 / 16)) := by
  have h0 : clampedProbeResponse 0 = 0 := by unfold clampedProbeResponse; norm_num
  have h1 : clampedProbeResponse 1 = 0 := by unfold clampedProbeResponse; norm_num
  have hd0 : deriv clampedProbeResponse 0 = 0 := by
    rw [deriv_clampedProbeResponse_eq]; norm_num
  have hd1 : deriv clampedProbeResponse 1 = 0 := by
    rw [deriv_clampedProbeResponse_eq]; norm_num
  have hforce : ∀ z : ℝ,
      (iteratedDeriv 4 clampedProbeResponse z -
        32 * deriv (deriv clampedProbeResponse) z +
        256 * clampedProbeResponse z) / 16 =
        -(1 / 4 : ℝ) + (75 / 4 : ℝ) * (z * (1 - z)) -
          14 * (z * (1 - z)) ^ 2 - 8 * (z * (1 - z)) ^ 3 := by
    intro z
    rw [iteratedDeriv4_clampedProbeResponse, deriv2_clampedProbeResponse_eq]
    unfold clampedProbeResponse
    ring
  refine ⟨h0, h1, hd0, hd1, hforce, ?_⟩
  intro z hz
  set p0 : ℝ := z * (1 - z)
  have hp0_nonneg : 0 ≤ p0 := mul_nonneg hz.1 (by linarith [hz.2])
  have hp0_le : p0 ≤ 1 / 4 := by
    have : 0 ≤ (z - 1 / 2) ^ 2 := sq_nonneg _
    dsimp only [p0]
    nlinarith
  constructor
  · rw [hforce z, abs_le]
    constructor
    · -- -55/16 ≤ -1/4 + 75/4 p0 - 14 p0^2 - 8 p0^3
      have hpoly : 0 ≤ (75 / 4 : ℝ) - 14 * p0 - 8 * p0 ^ 2 := by nlinarith
      nlinarith
    · -- -1/4 + 75/4 p0 - 14 p0^2 - 8 p0^3 ≤ 55/16
      have hfac : (55 / 16 : ℝ) - (-(1 / 4 : ℝ) + (75 / 4 : ℝ) * p0 - 14 * p0 ^ 2 - 8 * p0 ^ 3) =
          (1 / 4 - p0) * (59 / 4 - 16 * p0 - 8 * p0 ^ 2) := by ring
      have hpos : 0 ≤ (59 / 4 : ℝ) - 16 * p0 - 8 * p0 ^ 2 := by nlinarith
      have hprod : 0 ≤ (1 / 4 - p0) * ((59 / 4 : ℝ) - 16 * p0 - 8 * p0 ^ 2) :=
        mul_nonneg (by linarith) hpos
      linarith
  · -- p0^2 / 4 ≤ (p0^2 - p0^3 / 2) / (55 / 16)
    change p0 ^ 2 / 4 ≤ (p0 ^ 2 - p0 ^ 3 / 2) / (55 / 16)
    have hp02 : 0 ≤ p0 ^ 2 := sq_nonneg p0
    have hlow : (7 / 8 : ℝ) * p0 ^ 2 ≤ p0 ^ 2 - p0 ^ 3 / 2 := by nlinarith
    nlinarith

/-! ### Part 5: Monotone-Partition Riemann Upper Enclosure Theorem (Section 7) -/

private lemma riemann_upper_enclosure (N : ℕ) (t : Fin (N + 1) → ℝ) (μ0 : ℝ → ℝ)
    (hN : 1 ≤ N) (ht_mono : StrictMono t) (ht0 : t 0 = 0) (htN : t (Fin.last N) = 1)
    (hμ : Continuous μ0) (hμ_nonneg : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ μ0 z) :
    let w : ℝ → ℝ := fun z => Real.exp (-(∫ y in (0 : ℝ)..z, μ0 y))
    priorBoundFunctional μ0 ≤
      (∑ j : Fin N, w (t j.castSucc) * ((t j.succ) ^ 2 - (t j.castSucc) ^ 2) / 2) /
        (∑ j : Fin N, w (t j.succ) * (t j.succ - t j.castSucc)) := by
  intro w
  have hw_cont : Continuous w := continuous_exp_neg_primitive hμ
  have hw_anti : AntitoneOn w (Set.Icc (0 : ℝ) 1) := by
    have h := antitoneOn_exp_neg_primitive_diff continuous_const hμ
      (fun z hz => by simpa using hμ_nonneg z hz)
    convert h using 2 with z
    simp [w]
  have ht_mem : ∀ i : Fin (N + 1), t i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [← ht0]; exact ht_mono.monotone (Fin.zero_le i)
    · rw [← htN]; exact ht_mono.monotone (Fin.le_last i)
  -- Numerator splitting
  have hnum_split :
      (∫ z in (0 : ℝ)..1, z * w z) =
        ∑ j : Fin N, ∫ z in (t j.castSucc)..(t j.succ), z * w z := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ => if hk : k ≤ N then t ⟨k, Nat.lt_succ_of_le hk⟩ else 1)
      (f := fun z => z * w z) (n := N)
      (fun k _ => (continuous_id.mul hw_cont).intervalIntegrable _ _)
    have h0 : (if hk : 0 ≤ N then t ⟨0, Nat.lt_succ_of_le hk⟩ else 1) = 0 := by
      simp [ht0]
    have h1 : (if hk : N ≤ N then t ⟨N, Nat.lt_succ_of_le hk⟩ else 1) = 1 := by
      simp only [le_refl, ↓reduceDIte]
      exact htN
    rw [h0, h1] at hsum
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj1 : (j : ℕ) ≤ N := Nat.le_of_lt j.isLt
    have hj2 : (j : ℕ) + 1 ≤ N := j.isLt
    simp only [hj1, hj2, ↓reduceDIte]
    rfl
  -- Denominator splitting
  have hden_split :
      (∫ z in (0 : ℝ)..1, w z) =
        ∑ j : Fin N, ∫ z in (t j.castSucc)..(t j.succ), w z := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ => if hk : k ≤ N then t ⟨k, Nat.lt_succ_of_le hk⟩ else 1)
      (f := w) (n := N)
      (fun k _ => hw_cont.intervalIntegrable _ _)
    have h0 : (if hk : 0 ≤ N then t ⟨0, Nat.lt_succ_of_le hk⟩ else 1) = 0 := by
      simp [ht0]
    have h1 : (if hk : N ≤ N then t ⟨N, Nat.lt_succ_of_le hk⟩ else 1) = 1 := by
      simp only [le_refl, ↓reduceDIte]
      exact htN
    rw [h0, h1] at hsum
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj1 : (j : ℕ) ≤ N := Nat.le_of_lt j.isLt
    have hj2 : (j : ℕ) + 1 ≤ N := j.isLt
    simp only [hj1, hj2, ↓reduceDIte]
    rfl
  -- Numerator upper bound
  have hnum_le :
      (∫ z in (0 : ℝ)..1, z * w z) ≤
        ∑ j : Fin N, w (t j.castSucc) * ((t j.succ) ^ 2 - (t j.castSucc) ^ 2) / 2 := by
    rw [hnum_split]
    apply Finset.sum_le_sum
    intro j _
    have hlt : t j.castSucc < t j.succ := ht_mono j.castSucc_lt_succ
    have hle : t j.castSucc ≤ t j.succ := le_of_lt hlt
    have hstep :
        (∫ z in (t j.castSucc)..(t j.succ), z * w z) ≤
          ∫ z in (t j.castSucc)..(t j.succ), z * w (t j.castSucc) := by
      apply intervalIntegral.integral_mono_on hle
        ((continuous_id.mul hw_cont).intervalIntegrable _ _)
        ((continuous_id.mul continuous_const).intervalIntegrable _ _)
      intro z hz
      have hz01 : z ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (ht_mem j.castSucc).1 hz.1, le_trans hz.2 (ht_mem j.succ).2⟩
      exact mul_le_mul_of_nonneg_left (hw_anti (ht_mem j.castSucc) hz01 hz.1) hz01.1
    have heval :
        (∫ z in (t j.castSucc)..(t j.succ), z * w (t j.castSucc)) =
          w (t j.castSucc) * ((t j.succ) ^ 2 - (t j.castSucc) ^ 2) / 2 := by
      rw [intervalIntegral.integral_mul_const]
      have hid : (∫ z in (t j.castSucc)..(t j.succ), z) =
          ((t j.succ) ^ 2 - (t j.castSucc) ^ 2) / 2 := by
        simp [pow_two]
      rw [hid]
      ring
    linarith
  -- Denominator lower bound and positivity
  have hden_ge :
      (∑ j : Fin N, w (t j.succ) * (t j.succ - t j.castSucc)) ≤
        ∫ z in (0 : ℝ)..1, w z := by
    rw [hden_split]
    apply Finset.sum_le_sum
    intro j _
    have hle : t j.castSucc ≤ t j.succ := le_of_lt (ht_mono j.castSucc_lt_succ)
    have hstep :
        (∫ z in (t j.castSucc)..(t j.succ), w (t j.succ)) ≤
          ∫ z in (t j.castSucc)..(t j.succ), w z := by
      apply intervalIntegral.integral_mono_on hle
        (continuous_const.intervalIntegrable _ _)
        (hw_cont.intervalIntegrable _ _)
      intro z hz
      have hz01 : z ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (ht_mem j.castSucc).1 hz.1, le_trans hz.2 (ht_mem j.succ).2⟩
      exact hw_anti hz01 (ht_mem j.succ) hz.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
    linarith
  have hden_lower_pos : 0 < ∑ j : Fin N, w (t j.succ) * (t j.succ - t j.castSucc) := by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    apply Finset.sum_pos
    · intro j _
      exact mul_pos (Real.exp_pos _) (sub_pos.mpr (ht_mono j.castSucc_lt_succ))
    · exact hne
  have hnum_nonneg : 0 ≤ ∫ z in (0 : ℝ)..1, z * w z := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro z hz
    exact mul_nonneg hz.1 (le_of_lt (Real.exp_pos _))
  have hnum_upper_nonneg :
      0 ≤ ∑ j : Fin N, w (t j.castSucc) * ((t j.succ) ^ 2 - (t j.castSucc) ^ 2) / 2 :=
    le_trans hnum_nonneg hnum_le
  unfold priorBoundFunctional
  exact div_le_div₀ hnum_upper_nonneg hnum_le hden_lower_pos hden_ge

/-! ### Main Theorem -/

/-- Section 4 & Section 7 (Weak-Solution Energy-Difference Transfer, Monotonicity and Probe
Enclosures of the Prior Fixed-Period Functional, and Conductive Non-Vacuity Witness,
Eqs. (19) and (25)). -/
theorem sec4_and_sec7_weak_transfer_and_comparison :
    (∀ (τ Z_end Z_grad T_in U_diff : ℝ),
      0 < τ → 0 ≤ Z_grad → 0 ≤ U_diff →
      (1 / 2 : ℝ) * Z_end + Z_grad ≤
        (1 / 2 : ℝ) * T_in + τ * Real.sqrt U_diff * Real.sqrt Z_grad →
      Z_end + Z_grad ≤ T_in + τ ^ 2 * U_diff) ∧
    (∀ (μ1 μ2 : ℝ → ℝ),
      Continuous μ1 → Continuous μ2 →
      (∀ z ∈ Set.Icc (0 : ℝ) 1, μ1 z ≤ μ2 z) →
      priorBoundFunctional μ2 ≤ priorBoundFunctional μ1) ∧
    (∀ z ∈ Set.Icc (0 : ℝ) 1,
      2 * (z * (1 - z)) ≤ Real.sin (Real.pi * z) ∧
      (1 / 20 : ℝ) < 2 / (4 * Real.pi ^ 2) ∧
      z * (1 - z) / 20 ≤ Real.sin (Real.pi * z) / (4 * Real.pi ^ 2)) ∧
    (clampedProbeResponse 0 = 0 ∧ clampedProbeResponse 1 = 0 ∧
      deriv clampedProbeResponse 0 = 0 ∧ deriv clampedProbeResponse 1 = 0 ∧
      (∀ z : ℝ,
        (iteratedDeriv 4 clampedProbeResponse z -
          32 * deriv (deriv clampedProbeResponse) z +
          256 * clampedProbeResponse z) / 16 =
          -(1 / 4 : ℝ) + (75 / 4 : ℝ) * (z * (1 - z)) -
            14 * (z * (1 - z)) ^ 2 - 8 * (z * (1 - z)) ^ 3) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1,
        |(iteratedDeriv 4 clampedProbeResponse z -
          32 * deriv (deriv clampedProbeResponse) z +
          256 * clampedProbeResponse z) / 16| ≤ 55 / 16 ∧
        (z * (1 - z)) ^ 2 / 4 ≤ clampedProbeResponse z / (55 / 16))) ∧
    (∀ (N : ℕ) (t : Fin (N + 1) → ℝ) (μ0 : ℝ → ℝ),
      1 ≤ N → StrictMono t → t 0 = 0 → t (Fin.last N) = 1 →
      Continuous μ0 → (∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ μ0 z) →
      let w : ℝ → ℝ := fun z => Real.exp (-(∫ y in (0 : ℝ)..z, μ0 y))
      priorBoundFunctional μ0 ≤
        (∑ j : Fin N, w (t j.castSucc) * ((t j.succ) ^ 2 - (t j.castSucc) ^ 2) / 2) /
          (∑ j : Fin N, w (t j.succ) * (t j.succ - t j.castSucc))) ∧
    (∀ (ih : IHConfig) (R : ℝ), 0 < R →
      let Q : ℝ := 0
      let E : ℝ := 0
      let H : ℝ := 0
      let Θ : ℝ := (ihMass ih : ℝ)⁻¹
      let Y : ℝ := 1 / 2
      0 ≤ Q ∧ Q ≤ 1 / 2 ∧ 0 ≤ E ∧ E ≤ R * Q ∧ 0 ≤ Θ ∧ 0 ≤ H ∧
      H + (ihMass ih : ℝ) * Θ ^ 2 ≤ Θ ∧
      ∀ (β : ℝ) (δ : ℝ), 0 ≤ β → δ ∈ Set.Ioc (0 : ℝ) 1 → masterLayerBound ih β 0 δ ≤ Y) := by
  refine ⟨weak_transfer_ineq, prior_functional_antitone, sf_probe_bounds, noslip_probe_bounds,
    riemann_upper_enclosure, ?_⟩
  intro ih R _hR
  have hm_pos : (0 : ℝ) < (ihMass ih : ℝ) := by cases ih <;> simp [ihMass]
  refine ⟨le_rfl, by norm_num, le_rfl, by simp, by positivity, le_rfl, ?_, ?_⟩
  · have hm_ne : (ihMass ih : ℝ) ≠ 0 := ne_of_gt hm_pos
    field_simp
    linarith
  · intro β δ _hβ hδ
    unfold masterLayerBound
    simp only [mul_zero, zero_mul, sub_zero]
    have hpow : δ ^ ihSigma ih ≤ 1 := pow_le_one₀ (le_of_lt hδ.1) hδ.2
    linarith

end GoluskinBottomHeatLoss
