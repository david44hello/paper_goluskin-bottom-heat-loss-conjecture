/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import GoluskinBottomHeatLoss.Core

/-!
# Sections 2.2--2.4: Concave Test-Function Proof, Thin-Layer Green-Kernel Bound, and Master Optimization

Proves `thm1_concave_and_thin_layer_master` (Theorem 1 Eqs. (8)--(13)):
1. Pointwise coercivity and exact cutoff integrals for both bounded concave test functions
   `expConcaveTest` and `quadConcaveTest` (Section 2.3, Eq. (10));
2. Nonnegativity of `greenKernel ih δ`, exact Cauchy--Schwarz Green pairing bound for all `C²`
   functions with homogeneous boundary conditions, and exact double power integral
   `∫_0^δ ∫_0^δ K_δ(z, y) z^β y^β = δ^{2β+3} / ((β + 3 - σ)² (2β + 3))` (Section 2.4);
3. Global maximality of `masterLayerOptDelta ih β L ∈ (0, 1]` for `masterLayerBound ih β L`
   on `(0, 1]` and exact interior optimum value (Eqs. (8)--(9)).
-/

@[expose] public section

namespace GoluskinBottomHeatLoss

open MeasureTheory

/-! ## 1. Concave Test Functions and Cutoff Integrals (Section 2.3) -/

private lemma concave_test_properties (δ : ℝ) (hδ : 0 < δ) :
    let lam0 : ℝ := δ ^ 2 / 2
    (∀ τ ≥ 0,
      0 ≤ expConcaveTest lam0 τ ∧ expConcaveTest lam0 τ ≤ τ ∧
      |expConcaveTest lam0 τ - lam0 / 2| ≤ lam0 / 2 ∧
      deriv (expConcaveTest lam0) τ = Real.exp (-τ / lam0) ∧
      deriv (deriv (expConcaveTest lam0)) τ ≤ 0 ∧
      ∀ z ∈ Set.Icc (0 : ℝ) δ,
        cutoffChi δ z ≤
          cutoffChi δ z * deriv (expConcaveTest lam0) τ + (2 / δ ^ 2) * expConcaveTest lam0 τ) ∧
    (∀ τ ≥ 0,
      let ξ0 : ℝ := max 0 (1 - τ / (2 * lam0))
      0 ≤ quadConcaveTest lam0 τ ∧ quadConcaveTest lam0 τ ≤ τ ∧
      |quadConcaveTest lam0 τ - lam0 / 2| ≤ lam0 / 2 ∧
      ∀ z ∈ Set.Icc (0 : ℝ) δ,
        cutoffChi δ z ≤ cutoffChi δ z * ξ0 + (2 / δ ^ 2) * quadConcaveTest lam0 τ) ∧
    (∫ z in (0 : ℝ)..δ, cutoffChi δ z) = δ / 3 ∧
    (∀ β ≥ 0,
      (∫ z in (0 : ℝ)..δ, (2 / δ) * (1 - z / δ) * z ^ β) =
        2 * δ ^ β / ((β + 1) * (β + 2))) := by
  intro lam0
  have hlam0_pos : 0 < lam0 := by dsimp only [lam0]; positivity
  have hchi_bd : ∀ z ∈ Set.Icc (0 : ℝ) δ, 0 ≤ cutoffChi δ z ∧ cutoffChi δ z ≤ 1 := by
    intro z hz
    unfold cutoffChi
    have h1 : 0 ≤ 1 - z / δ := by
      rw [sub_nonneg, div_le_one hδ]; exact hz.2
    have h2 : 1 - z / δ ≤ 1 := by
      have : 0 ≤ z / δ := div_nonneg hz.1 hδ.le
      linarith
    rw [max_eq_right h1]
    exact ⟨sq_nonneg _, by nlinarith⟩
  have h2lam : (2 / δ ^ 2) * lam0 = 1 := by
    dsimp only [lam0]; field_simp [ne_of_gt hδ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Exponential concave test function
    intro τ hτ
    have hexp_pos : 0 < Real.exp (-τ / lam0) := Real.exp_pos _
    have hexp_le1 : Real.exp (-τ / lam0) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hlam0_pos.le)
    have hphi_nn : 0 ≤ expConcaveTest lam0 τ := by
      unfold expConcaveTest; exact mul_nonneg hlam0_pos.le (sub_nonneg.mpr hexp_le1)
    have hphi_le_lam0 : expConcaveTest lam0 τ ≤ lam0 := by
      unfold expConcaveTest; nlinarith
    have hphi_le_τ : expConcaveTest lam0 τ ≤ τ := by
      unfold expConcaveTest
      have h1 : 1 - τ / lam0 ≤ Real.exp (-τ / lam0) := by
        have := Real.add_one_le_exp (-τ / lam0)
        linarith [show -τ / lam0 = -(τ / lam0) by ring]
      have h2 : 1 - Real.exp (-τ / lam0) ≤ τ / lam0 := by linarith
      calc lam0 * (1 - Real.exp (-τ / lam0)) ≤ lam0 * (τ / lam0) :=
            mul_le_mul_of_nonneg_left h2 hlam0_pos.le
        _ = τ := mul_div_cancel₀ τ (ne_of_gt hlam0_pos)
    have hphi_abs : |expConcaveTest lam0 τ - lam0 / 2| ≤ lam0 / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hderiv1 : ∀ t : ℝ, HasDerivAt (expConcaveTest lam0) (Real.exp (-t / lam0)) t := by
      intro t
      unfold expConcaveTest
      have h1 : HasDerivAt (fun x : ℝ => -x / lam0) (-1 / lam0) t :=
        ((hasDerivAt_id t).neg).div_const lam0
      have h2 : HasDerivAt (fun x : ℝ => lam0 * (1 - Real.exp (-x / lam0)))
          (lam0 * (0 - Real.exp (-t / lam0) * (-1 / lam0))) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (h1.exp)).const_mul lam0
      convert h2 using 1
      have hne : lam0 ≠ 0 := ne_of_gt hlam0_pos
      field_simp [hne]; ring
    have hderiv_eq : deriv (expConcaveTest lam0) = fun t => Real.exp (-t / lam0) := by
      ext t; exact (hderiv1 t).deriv
    have hderiv2 : deriv (deriv (expConcaveTest lam0)) τ ≤ 0 := by
      rw [hderiv_eq]
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x / lam0))
          (Real.exp (-τ / lam0) * (-1 / lam0)) τ :=
        (((hasDerivAt_id τ).neg).div_const lam0).exp
      rw [h1.deriv]
      have : -1 / lam0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hlam0_pos.le
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le this
    refine ⟨hphi_nn, hphi_le_τ, hphi_abs, congrFun hderiv_eq τ, hderiv2, ?_⟩
    intro z hz
    rw [congrFun hderiv_eq τ]
    unfold expConcaveTest
    have hrew : (2 / δ ^ 2) * (lam0 * (1 - Real.exp (-τ / lam0))) = 1 - Real.exp (-τ / lam0) := by
      rw [← mul_assoc, h2lam, one_mul]
    rw [hrew]
    have hcb := hchi_bd z hz
    nlinarith
  · -- Clipped quadratic concave test function
    intro τ hτ ξ0
    have hξ_nn : 0 ≤ ξ0 := le_max_left _ _
    have hξ_le1 : ξ0 ≤ 1 := by
      refine max_le zero_le_one ?_
      have : 0 ≤ τ / (2 * lam0) := div_nonneg hτ (by positivity)
      linarith
    have hphi_nn : 0 ≤ quadConcaveTest lam0 τ := by
      unfold quadConcaveTest
      have : ξ0 ^ 2 ≤ 1 := by nlinarith
      exact mul_nonneg hlam0_pos.le (sub_nonneg.mpr this)
    have hphi_le_lam0 : quadConcaveTest lam0 τ ≤ lam0 := by
      unfold quadConcaveTest
      have : 0 ≤ ξ0 ^ 2 := sq_nonneg _
      nlinarith
    have hphi_le_τ : quadConcaveTest lam0 τ ≤ τ := by
      unfold quadConcaveTest
      have h1 : 1 - τ / (2 * lam0) ≤ ξ0 := le_max_right _ _
      by_cases hcase : τ ≤ 2 * lam0
      · have hξ_eq : ξ0 = 1 - τ / (2 * lam0) :=
          max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hcase))
        rw [show max 0 (1 - τ / (2 * lam0)) = ξ0 from rfl, hξ_eq]
        have hne : lam0 ≠ 0 := ne_of_gt hlam0_pos
        have hexp : lam0 * (1 - (1 - τ / (2 * lam0)) ^ 2) = τ - τ ^ 2 / (4 * lam0) := by
          field_simp [hne]; ring
        rw [hexp]
        have : 0 ≤ τ ^ 2 / (4 * lam0) := div_nonneg (sq_nonneg _) (by positivity)
        linarith
      · push Not at hcase
        have : lam0 * (1 - ξ0 ^ 2) ≤ lam0 := by nlinarith
        linarith
    have hphi_abs : |quadConcaveTest lam0 τ - lam0 / 2| ≤ lam0 / 2 := by
      rw [abs_le]; constructor <;> linarith
    refine ⟨hphi_nn, hphi_le_τ, hphi_abs, ?_⟩
    intro z hz
    unfold quadConcaveTest
    have hrew : (2 / δ ^ 2) * (lam0 * (1 - (max 0 (1 - τ / (2 * lam0))) ^ 2)) = 1 - ξ0 ^ 2 := by
      rw [← mul_assoc, h2lam, one_mul]
    rw [hrew]
    have hcb := hchi_bd z hz
    have hident : cutoffChi δ z * ξ0 + (1 - ξ0 ^ 2) - cutoffChi δ z =
        (1 - cutoffChi δ z) * (1 - ξ0 ^ 2) + cutoffChi δ z * ξ0 * (1 - ξ0) := by ring
    have h1 : 0 ≤ (1 - cutoffChi δ z) * (1 - ξ0 ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    have h2 : 0 ≤ cutoffChi δ z * ξ0 * (1 - ξ0) :=
      mul_nonneg (mul_nonneg hcb.1 hξ_nn) (by linarith)
    linarith
  · -- ∫_0^δ cutoffChi δ z = δ / 3
    have hcongr : Set.EqOn (cutoffChi δ) (fun z => (1 - z / δ) ^ 2) (Set.uIcc 0 δ) := by
      intro z hz
      rw [Set.uIcc_of_le hδ.le] at hz
      unfold cutoffChi
      rw [max_eq_right (sub_nonneg.mpr ((div_le_one hδ).mpr hz.2))]
    rw [intervalIntegral.integral_congr hcongr]
    have hF : ∀ z ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun x : ℝ => -(δ / 3) * (1 - x / δ) ^ 3) ((1 - z / δ) ^ 2) z := by
      intro z _
      have h0 := (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).div_const δ)
      have h1 := (h0.pow 3).const_mul (-(δ / 3))
      exact h1.congr_deriv (by
        have hδne : δ ≠ 0 := ne_of_gt hδ
        simp; field_simp [hδne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 δ)]
    have hδne : δ ≠ 0 := ne_of_gt hδ
    field_simp [hδne]; ring
  · -- ∫_0^δ (2 / δ) * (1 - z / δ) * z ^ β = 2 * δ ^ β / ((β + 1) * (β + 2))
    intro β hβ
    have hsplit : (fun z : ℝ => (2 / δ) * (1 - z / δ) * z ^ β) =
        fun z => (2 / δ) * z ^ β - (2 / δ ^ 2) * z ^ (β + 1) := by
      ext z
      by_cases hz : z = 0
      · subst hz
        have hβ1 : β + 1 ≠ 0 := by linarith
        rw [Real.zero_rpow hβ1]; ring
      · rw [Real.rpow_add_one hz]; ring
    have hcongr : Set.EqOn (fun z : ℝ => (2 / δ) * (1 - z / δ) * z ^ β)
        (fun z => (2 / δ) * z ^ β - (2 / δ ^ 2) * z ^ (β + 1)) (Set.uIcc 0 δ) := by
      intro z _; exact congrFun hsplit z
    rw [intervalIntegral.integral_congr hcongr]
    have hi1 : IntervalIntegrable (fun z : ℝ => z ^ β) volume 0 δ :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hi2 : IntervalIntegrable (fun z : ℝ => z ^ (β + 1)) volume 0 δ :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero]
    have hδne : δ ≠ 0 := ne_of_gt hδ
    have hb1 : β + 1 ≠ 0 := by linarith
    have hb2 : β + 2 ≠ 0 := by linarith
    have hp1 : δ ^ (β + 1) = δ ^ β * δ := Real.rpow_add_one hδne β
    have hp2 : δ ^ (β + 1 + 1) = δ ^ β * δ ^ 2 := by
      rw [Real.rpow_add_one hδne, hp1]; ring
    rw [hp1, hp2]
    field_simp [hδne, hb1, hb2]; ring

/-! ## 2. Thin-Layer Green Kernels, Pairing Inequality, and Power Double Integral (Section 2.4) -/

private lemma greenKernel_nonneg (ih : IHConfig) (δ : ℝ) (hδ : 0 < δ) :
    ∀ z ∈ Set.Icc (0 : ℝ) δ, ∀ y ∈ Set.Icc (0 : ℝ) δ, 0 ≤ greenKernel ih δ z y := by
  intro z hz y hy
  cases ih with
  | IH1 =>
    unfold greenKernel
    rw [sub_nonneg, div_le_iff₀ hδ]
    rcases le_total z y with hzy | hyz
    · rw [min_eq_left hzy]; nlinarith [hz.1, hy.2]
    · rw [min_eq_right hyz]; nlinarith [hy.1, hz.2]
  | IH3 =>
    unfold greenKernel
    rw [sub_nonneg, max_le_iff]
    exact ⟨hz.2, hy.2⟩

private lemma greenKernel_pairing (ih : IHConfig) (δ : ℝ) (hδ : 0 < δ)
    (g w : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hw : Continuous w)
    (hgδ : g δ = 0) (hg0 : ih = .IH1 → g 0 = 0) (hdg0 : ih = .IH3 → deriv g 0 = 0) :
    (∫ z in (0 : ℝ)..δ, w z * g z) ^ 2 ≤
      (∫ z in (0 : ℝ)..δ, (deriv g z) ^ 2) *
        (∫ z in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, greenKernel ih δ z y * w z * w y) := by
  -- Define v(z) = ∫_0^δ K_δ(z, y) w(y) dy and its explicit derivative v'(z)
  let I1 : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, y * w y
  let I0 : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, w y
  have hI1_deriv : ∀ z : ℝ, HasDerivAt I1 (z * w z) z := fun z =>
    intervalIntegral.integral_hasDerivAt_right
      (Continuous.intervalIntegrable (by fun_prop) 0 z)
      (Continuous.stronglyMeasurableAtFilter (by fun_prop) volume (nhds z))
      (Continuous.continuousAt (by fun_prop))
  have hI0_deriv : ∀ z : ℝ, HasDerivAt I0 (w z) z := fun z =>
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 z)
      (hw.stronglyMeasurableAtFilter volume (nhds z)) hw.continuousAt
  -- Construct v and vp with HasDerivAt v (vp z) z, HasDerivAt vp (-w z) z, and v(z) = ∫ K w
  have hv_exists : ∃ (v vp : ℝ → ℝ),
      (∀ z, HasDerivAt v (vp z) z) ∧
      (∀ z, HasDerivAt vp (-w z) z) ∧
      v δ = 0 ∧
      (ih = .IH1 → v 0 = 0) ∧
      (ih = .IH3 → vp 0 = 0) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) δ, v z = ∫ y in (0 : ℝ)..δ, greenKernel ih δ z y * w y) := by
    cases ih with
    | IH1 =>
      let v : ℝ → ℝ := fun z => I1 z + z * (I0 δ - I0 z) - (z / δ) * I1 δ
      let vp : ℝ → ℝ := fun z => (I0 δ - I0 z) - I1 δ / δ
      refine ⟨v, vp, ?_, ?_, ?_, ?_, fun h => absurd h (by decide), ?_⟩
      · intro z
        have h1 := hI1_deriv z
        have h2 : HasDerivAt (fun x => x * (I0 δ - I0 x))
            (1 * (I0 δ - I0 z) + z * (0 - w z)) z :=
          (hasDerivAt_id z).mul ((hasDerivAt_const z (I0 δ)).sub (hI0_deriv z))
        have h3 : HasDerivAt (fun x => (x / δ) * I1 δ) ((1 / δ) * I1 δ) z :=
          ((hasDerivAt_id z).div_const δ).mul_const (I1 δ)
        convert (h1.add h2).sub h3 using 1; dsimp only [vp]; ring
      · intro z
        have h1 : HasDerivAt (fun x => I0 δ - I0 x - I1 δ / δ) ((0 - w z) - 0) z :=
          ((hasDerivAt_const z (I0 δ)).sub (hI0_deriv z)).sub (hasDerivAt_const z _)
        convert h1 using 1; ring
      · dsimp only [v]; rw [div_self (ne_of_gt hδ)]; ring
      · intro _; dsimp only [v, I1]; simp
      · intro z hz
        have hsplit : (∫ y in (0 : ℝ)..δ, greenKernel .IH1 δ z y * w y) =
            (∫ y in (0 : ℝ)..z, greenKernel .IH1 δ z y * w y) +
            (∫ y in z..δ, greenKernel .IH1 δ z y * w y) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (((continuous_const.min continuous_id).sub
              ((continuous_const.mul continuous_id).div_const δ)).mul hw |>.intervalIntegrable 0 z)
            (((continuous_const.min continuous_id).sub
              ((continuous_const.mul continuous_id).div_const δ)).mul hw |>.intervalIntegrable z δ)).symm
        rw [hsplit]
        have hL : (∫ y in (0 : ℝ)..z, greenKernel .IH1 δ z y * w y) =
            I1 z - (z / δ) * I1 z := by
          have hc : Set.EqOn (fun y => greenKernel .IH1 δ z y * w y)
              (fun y => y * w y - (z / δ) * (y * w y)) (Set.uIcc 0 z) := by
            intro y hy
            rw [Set.uIcc_of_le hz.1] at hy
            dsimp only [greenKernel]; rw [min_eq_right hy.2]; ring
          rw [intervalIntegral.integral_congr hc,
            intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 z)
              (Continuous.intervalIntegrable (by fun_prop) 0 z),
            intervalIntegral.integral_const_mul]
        have hR : (∫ y in z..δ, greenKernel .IH1 δ z y * w y) =
            z * (I0 δ - I0 z) - (z / δ) * (I1 δ - I1 z) := by
          have hc : Set.EqOn (fun y => greenKernel .IH1 δ z y * w y)
              (fun y => z * w y - (z / δ) * (y * w y)) (Set.uIcc z δ) := by
            intro y hy
            rw [Set.uIcc_of_le hz.2] at hy
            dsimp only [greenKernel]; rw [min_eq_left hy.1]; ring
          rw [intervalIntegral.integral_congr hc,
            intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) z δ)
              (Continuous.intervalIntegrable (by fun_prop) z δ),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          have hI0_sub : (∫ y in z..δ, w y) = I0 δ - I0 z := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (hw.intervalIntegrable (μ := volume) 0 z) (hw.intervalIntegrable (μ := volume) z δ)
            dsimp only [I0]; linarith
          have hI1_sub : (∫ y in z..δ, y * w y) = I1 δ - I1 z := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (Continuous.intervalIntegrable (u := fun y => y * w y) (by fun_prop) (μ := volume) 0 z)
              (Continuous.intervalIntegrable (u := fun y => y * w y) (by fun_prop) (μ := volume) z δ)
            dsimp only [I1]; linarith
          rw [hI0_sub, hI1_sub]
        rw [hL, hR]; dsimp only [v]; ring
    | IH3 =>
      let v : ℝ → ℝ := fun z => (δ - z) * I0 z + δ * (I0 δ - I0 z) - (I1 δ - I1 z)
      let vp : ℝ → ℝ := fun z => -I0 z
      refine ⟨v, vp, ?_, ?_, ?_, fun h => absurd h (by decide), ?_, ?_⟩
      · intro z
        have h1 : HasDerivAt (fun x => (δ - x) * I0 x)
            ((0 - 1) * I0 z + (δ - z) * w z) z :=
          ((hasDerivAt_const z δ).sub (hasDerivAt_id z)).mul (hI0_deriv z)
        have h2 : HasDerivAt (fun x => δ * (I0 δ - I0 x)) (δ * (0 - w z)) z :=
          ((hasDerivAt_const z (I0 δ)).sub (hI0_deriv z)).const_mul δ
        have h3 : HasDerivAt (fun x => I1 δ - I1 x) (0 - z * w z) z :=
          (hasDerivAt_const z (I1 δ)).sub (hI1_deriv z)
        convert (h1.add h2).sub h3 using 1; dsimp only [vp]; ring
      · intro z; exact (hI0_deriv z).neg
      · dsimp only [v]; ring
      · intro _; dsimp only [vp, I0]; simp
      · intro z hz
        have hsplit : (∫ y in (0 : ℝ)..δ, greenKernel .IH3 δ z y * w y) =
            (∫ y in (0 : ℝ)..z, greenKernel .IH3 δ z y * w y) +
            (∫ y in z..δ, greenKernel .IH3 δ z y * w y) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((continuous_const.sub (continuous_const.max continuous_id)).mul hw |>.intervalIntegrable 0 z)
            ((continuous_const.sub (continuous_const.max continuous_id)).mul hw |>.intervalIntegrable z δ)).symm
        rw [hsplit]
        have hL : (∫ y in (0 : ℝ)..z, greenKernel .IH3 δ z y * w y) = (δ - z) * I0 z := by
          have hc : Set.EqOn (fun y => greenKernel .IH3 δ z y * w y)
              (fun y => (δ - z) * w y) (Set.uIcc 0 z) := by
            intro y hy
            rw [Set.uIcc_of_le hz.1] at hy
            dsimp only [greenKernel]; rw [max_eq_left hy.2]
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul]
        have hR : (∫ y in z..δ, greenKernel .IH3 δ z y * w y) =
            δ * (I0 δ - I0 z) - (I1 δ - I1 z) := by
          have hc : Set.EqOn (fun y => greenKernel .IH3 δ z y * w y)
              (fun y => δ * w y - y * w y) (Set.uIcc z δ) := by
            intro y hy
            rw [Set.uIcc_of_le hz.2] at hy
            dsimp only [greenKernel]; rw [max_eq_right hy.1]; ring
          rw [intervalIntegral.integral_congr hc,
            intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) z δ)
              (Continuous.intervalIntegrable (by fun_prop) z δ),
            intervalIntegral.integral_const_mul]
          have hI0_sub : (∫ y in z..δ, w y) = I0 δ - I0 z := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (hw.intervalIntegrable (μ := volume) 0 z) (hw.intervalIntegrable (μ := volume) z δ)
            dsimp only [I0]; linarith
          have hI1_sub : (∫ y in z..δ, y * w y) = I1 δ - I1 z := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (Continuous.intervalIntegrable (u := fun y => y * w y) (by fun_prop) (μ := volume) 0 z)
              (Continuous.intervalIntegrable (u := fun y => y * w y) (by fun_prop) (μ := volume) z δ)
            dsimp only [I1]; linarith
          rw [hI0_sub, hI1_sub]
        rw [hL, hR]; dsimp only [v]; ring
  obtain ⟨v, vp, hv_d, hvp_d, hvδ, hv0, hvp0, hv_eq⟩ := hv_exists
  have hvp_cont : Continuous vp := fun_prop_of_hasDerivAt hvp_d
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  -- Integration by parts: ∫ w g = ∫ vp g' and ∫ vp^2 = ∫ w v
  have hibp_g : (∫ z in (0 : ℝ)..δ, w z * g z) = ∫ z in (0 : ℝ)..δ, vp z * deriv g z := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun z _ => hvp_d z) (fun z _ => (hg.differentiable (by norm_num) z).hasDerivAt)
      (hw.neg.intervalIntegrable 0 δ) (hdg_cont.intervalIntegrable 0 δ)
    have hbdy : vp δ * g δ - vp 0 * g 0 = 0 := by
      rw [hgδ, mul_zero, zero_sub]
      cases ih with
      | IH1 => rw [hg0 rfl, mul_zero, neg_zero]
      | IH3 => rw [hvp0 rfl, zero_mul, neg_zero]
    rw [hbdy, zero_sub] at h1
    have hneg : (∫ z in (0 : ℝ)..δ, -w z * g z) = -(∫ z in (0 : ℝ)..δ, w z * g z) := by
      have : (fun z => -w z * g z) = fun z => -(w z * g z) := by ext z; ring
      rw [this, intervalIntegral.integral_neg]
    rw [hneg, neg_neg] at h1
    exact h1.symm
  have hibp_v : (∫ z in (0 : ℝ)..δ, (vp z) ^ 2) =
      ∫ z in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, greenKernel ih δ z y * w z * w y := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun z _ => hvp_d z) (fun z _ => hv_d z)
      (hw.neg.intervalIntegrable 0 δ) (hvp_cont.intervalIntegrable 0 δ)
    have hbdy : vp δ * v δ - vp 0 * v 0 = 0 := by
      rw [hvδ, mul_zero, zero_sub]
      cases ih with
      | IH1 => rw [hv0 rfl, mul_zero, neg_zero]
      | IH3 => rw [hvp0 rfl, zero_mul, neg_zero]
    rw [hbdy, zero_sub] at h1
    have hneg : (∫ z in (0 : ℝ)..δ, -w z * v z) = -(∫ z in (0 : ℝ)..δ, w z * v z) := by
      have : (fun z => -w z * v z) = fun z => -(w z * v z) := by ext z; ring
      rw [this, intervalIntegral.integral_neg]
    rw [hneg, neg_neg] at h1
    have hsq : (∫ z in (0 : ℝ)..δ, (vp z) ^ 2) = ∫ z in (0 : ℝ)..δ, vp z * vp z := by
      congr 1; ext z; ring
    rw [hsq, h1]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hδ.le] at hz
    rw [hv_eq z hz, ← intervalIntegral.integral_const_mul]
    congr 1; ext y; ring
  -- Cauchy-Schwarz: (∫ vp * g')^2 ≤ (∫ g'^2) * (∫ vp^2)
  rw [hibp_g, ← hibp_v]
  set A := ∫ z in (0 : ℝ)..δ, (deriv g z) ^ 2
  set B := ∫ z in (0 : ℝ)..δ, (vp z) ^ 2
  set C := ∫ z in (0 : ℝ)..δ, vp z * deriv g z
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * C * t + B := by
    intro t
    have hnn : 0 ≤ ∫ z in (0 : ℝ)..δ, (t * deriv g z + vp z) ^ 2 :=
      intervalIntegral.integral_nonneg hδ.le fun z _ => sq_nonneg _
    have hexp : (fun z => (t * deriv g z + vp z) ^ 2) =
        fun z => t ^ 2 * (deriv g z) ^ 2 + 2 * t * (vp z * deriv g z) + (vp z) ^ 2 := by
      ext z; ring
    rw [hexp] at hnn
    have hi1 : IntervalIntegrable (fun z => t ^ 2 * (deriv g z) ^ 2) volume 0 δ :=
      ((hdg_cont.pow 2).const_mul _).intervalIntegrable 0 δ
    have hi2 : IntervalIntegrable (fun z => 2 * t * (vp z * deriv g z)) volume 0 δ :=
      ((hvp_cont.mul hdg_cont).const_mul _).intervalIntegrable 0 δ
    have hi3 : IntervalIntegrable (fun z => (vp z) ^ 2) volume 0 δ :=
      (hvp_cont.pow 2).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnn
    linarith
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hδ.le fun z _ => sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hC0 : C = 0 := by
      by_contra hCne
      have h := hquad (-(B + 1) / (2 * C))
      rw [← hA0] at h
      have h2C : 2 * C ≠ 0 := by positivity
      have : 2 * C * (-(B + 1) / (2 * C)) = -(B + 1) := mul_div_cancel₀ _ (by intro h0; exact hCne (by linarith))
      linarith
    rw [hC0, ← hA0]; norm_num
  · have h := hquad (-C / A)
    have hAne : A ≠ 0 := ne_of_gt hA_pos
    have hsimp : A * (-C / A) ^ 2 + 2 * C * (-C / A) + B = (A * B - C ^ 2) / A := by
      field_simp [hAne]; ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
where
  fun_prop_of_hasDerivAt {f fp : ℝ → ℝ} (h : ∀ z, HasDerivAt f (fp z) z) : Continuous f :=
    continuous_iff_continuousAt.mpr fun z => (h z).continuousAt

private lemma greenKernel_power_double_integral (ih : IHConfig) (δ β : ℝ)
    (hδ : 0 < δ) (hβ : 0 ≤ β) :
    (∫ z in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, greenKernel ih δ z y * z ^ β * y ^ β) =
      δ ^ (2 * β + 3) / ((β + 3 - (ihSigma ih : ℝ)) ^ 2 * (2 * β + 3)) := by
  have hδne : δ ≠ 0 := ne_of_gt hδ
  have hb1 : β + 1 ≠ 0 := by linarith
  have hb2 : β + 2 ≠ 0 := by linarith
  have h2b3 : 2 * β + 3 ≠ 0 := by linarith
  have hi_b : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => y ^ β) volume a b := fun a b =>
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi_b1 : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => y ^ (β + 1)) volume a b := fun a b =>
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpow_mul : ∀ y : ℝ, 0 ≤ y → y * y ^ β = y ^ (β + 1) := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [zero_mul, Real.zero_rpow hb1]
    · rw [Real.rpow_add_one (ne_of_gt hy_pos), mul_comm]
  -- Evaluate the inner integral ∫_0^δ K_δ(z, y) y^β dy for z ∈ [0, δ]
  cases ih with
  | IH1 =>
    simp only [ihSigma, Nat.cast_one]
    have hinner : ∀ z ∈ Set.uIcc (0 : ℝ) δ,
        (∫ y in (0 : ℝ)..δ, greenKernel .IH1 δ z y * z ^ β * y ^ β) =
          (δ ^ (β + 1) * z ^ (β + 1) - z ^ (2 * β + 2)) / ((β + 1) * (β + 2)) := by
      intro z hz
      rw [Set.uIcc_of_le hδ.le] at hz
      have hpull : (∫ y in (0 : ℝ)..δ, greenKernel .IH1 δ z y * z ^ β * y ^ β) =
          z ^ β * ∫ y in (0 : ℝ)..δ, greenKernel .IH1 δ z y * y ^ β := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext y; ring
      rw [hpull]
      have hK_int : ∀ a b : ℝ, IntervalIntegrable (fun y => greenKernel .IH1 δ z y * y ^ β) volume a b := by
        intro a b
        have hc : Continuous (fun y => greenKernel .IH1 δ z y) := by
          unfold greenKernel; fun_prop
        exact (hi_b a b).continuousOn_mul hc.continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals (hK_int 0 z) (hK_int z δ)]
      have hL : (∫ y in (0 : ℝ)..z, greenKernel .IH1 δ z y * y ^ β) =
          (1 - z / δ) * (z ^ (β + 2) / (β + 2)) := by
        have hc : Set.EqOn (fun y => greenKernel .IH1 δ z y * y ^ β)
            (fun y => (1 - z / δ) * y ^ (β + 1)) (Set.uIcc 0 z) := by
          intro y hy
          rw [Set.uIcc_of_le hz.1] at hy
          dsimp only [greenKernel]
          rw [min_eq_right hy.2, show (y - z * y / δ) * y ^ β = (1 - z / δ) * (y * y ^ β) by ring,
            hpow_mul y hy.1]
        rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
          show β + 1 + 1 = β + 2 by ring]
      have hR : (∫ y in z..δ, greenKernel .IH1 δ z y * y ^ β) =
          z * ((δ ^ (β + 1) - z ^ (β + 1)) / (β + 1)) -
          (z / δ) * ((δ ^ (β + 2) - z ^ (β + 2)) / (β + 2)) := by
        have hc : Set.EqOn (fun y => greenKernel .IH1 δ z y * y ^ β)
            (fun y => z * y ^ β - (z / δ) * y ^ (β + 1)) (Set.uIcc z δ) := by
          intro y hy
          rw [Set.uIcc_of_le hz.2] at hy
          dsimp only [greenKernel]
          rw [min_eq_left hy.1, show (z - z * y / δ) * y ^ β = z * y ^ β - (z / δ) * (y * y ^ β) by ring,
            hpow_mul y (le_trans hz.1 hy.1)]
        rw [intervalIntegral.integral_congr hc,
          intervalIntegral.integral_sub ((hi_b z δ).const_mul z) ((hi_b1 z δ).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
          show β + 1 + 1 = β + 2 by ring]
      rw [hL, hR]
      have hδp : δ ^ (β + 2) / δ = δ ^ (β + 1) := by
        rw [show β + 2 = (β + 1) + 1 by ring, Real.rpow_add_one hδne, mul_div_cancel_right₀ _ hδne]
      have hz_sum : z ^ β * ((1 - z / δ) * (z ^ (β + 2) / (β + 2)) +
          (z * ((δ ^ (β + 1) - z ^ (β + 1)) / (β + 1)) -
            (z / δ) * ((δ ^ (β + 2) - z ^ (β + 2)) / (β + 2)))) =
          z ^ β * ((δ ^ (β + 1) * z - z ^ (β + 2)) / ((β + 1) * (β + 2))) := by
        congr 1
        have h1 : (z / δ) * (δ ^ (β + 2) / (β + 2)) = z * δ ^ (β + 1) / (β + 2) := by
          rw [show (z / δ) * (δ ^ (β + 2) / (β + 2)) = z * (δ ^ (β + 2) / δ) / (β + 2) by ring, hδp]
        have h2 : z * z ^ (β + 1) = z ^ (β + 2) := by
          rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
          · rw [zero_mul, Real.zero_rpow hb2]
          · rw [show β + 2 = (β + 1) + 1 by ring, Real.rpow_add_one (ne_of_gt hz_pos) (β + 1), mul_comm]
        have h3 : (1 - z / δ) * (z ^ (β + 2) / (β + 2)) +
            (z * ((δ ^ (β + 1) - z ^ (β + 1)) / (β + 1)) -
              (z / δ) * ((δ ^ (β + 2) - z ^ (β + 2)) / (β + 2))) =
            z ^ (β + 2) / (β + 2) + z * δ ^ (β + 1) / (β + 1) - z * z ^ (β + 1) / (β + 1) -
              (z / δ) * (δ ^ (β + 2) / (β + 2)) := by ring
        rw [h3, h1, h2]
        field_simp [hb1, hb2]; ring
      rw [hz_sum]
      have hz_mul1 : z ^ β * z = z ^ (β + 1) := by
        rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
        · rw [mul_zero, Real.zero_rpow hb1]
        · exact (Real.rpow_add_one (ne_of_gt hz_pos) β).symm
      have hz_mul2 : z ^ β * z ^ (β + 2) = z ^ (2 * β + 2) := by
        rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
        · rw [Real.zero_rpow hb2, mul_zero, Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_add hz_pos]; congr 1; ring
      rw [show z ^ β * ((δ ^ (β + 1) * z - z ^ (β + 2)) / ((β + 1) * (β + 2))) =
          (δ ^ (β + 1) * (z ^ β * z) - z ^ β * z ^ (β + 2)) / ((β + 1) * (β + 2)) by ring,
        hz_mul1, hz_mul2]
    rw [intervalIntegral.integral_congr hinner]
    have hi_a : IntervalIntegrable (fun z : ℝ => (δ ^ (β + 1) / ((β + 1) * (β + 2))) * z ^ (β + 1)) volume 0 δ :=
      (hi_b1 0 δ).const_mul _
    have hi_c : IntervalIntegrable (fun z : ℝ => ((β + 1) * (β + 2))⁻¹ * z ^ (2 * β + 2)) volume 0 δ :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have hfun : (fun z : ℝ => (δ ^ (β + 1) * z ^ (β + 1) - z ^ (2 * β + 2)) / ((β + 1) * (β + 2))) =
        fun z => (δ ^ (β + 1) / ((β + 1) * (β + 2))) * z ^ (β + 1) -
          ((β + 1) * (β + 2))⁻¹ * z ^ (2 * β + 2) := by ext z; ring
    rw [hfun, intervalIntegral.integral_sub hi_a hi_c,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero]
    have hp1 : δ ^ (β + 1) * δ ^ (β + 1 + 1) = δ ^ (2 * β + 3) := by
      rw [← Real.rpow_add hδ]; congr 1; ring
    have hp2 : δ ^ (2 * β + 2 + 1) = δ ^ (2 * β + 3) := by congr 1; ring
    rw [show δ ^ (β + 1) / ((β + 1) * (β + 2)) * (δ ^ (β + 1 + 1) / (β + 1 + 1)) -
        ((β + 1) * (β + 2))⁻¹ * (δ ^ (2 * β + 2 + 1) / (2 * β + 2 + 1)) =
        (δ ^ (β + 1) * δ ^ (β + 1 + 1)) / ((β + 1) * (β + 2) ^ 2) -
        δ ^ (2 * β + 2 + 1) / ((β + 1) * (β + 2) * (2 * β + 3)) by
          have hb12 : β + 1 + 1 = β + 2 := by ring
          have h2b21 : 2 * β + 2 + 1 = 2 * β + 3 := by ring
          rw [hb12, h2b21]; field_simp [hb1, hb2, h2b3], hp1, hp2]
    have h31 : β + 3 - 1 = β + 2 := by ring
    rw [h31]
    field_simp [hb1, hb2, h2b3]; ring
  | IH3 =>
    simp only [ihSigma, Nat.cast_ofNat]
    have hinner : ∀ z ∈ Set.uIcc (0 : ℝ) δ,
        (∫ y in (0 : ℝ)..δ, greenKernel .IH3 δ z y * z ^ β * y ^ β) =
          (δ ^ (β + 2) * z ^ β - z ^ (2 * β + 2)) / ((β + 1) * (β + 2)) := by
      intro z hz
      rw [Set.uIcc_of_le hδ.le] at hz
      have hpull : (∫ y in (0 : ℝ)..δ, greenKernel .IH3 δ z y * z ^ β * y ^ β) =
          z ^ β * ∫ y in (0 : ℝ)..δ, greenKernel .IH3 δ z y * y ^ β := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext y; ring
      rw [hpull]
      have hK_int : ∀ a b : ℝ, IntervalIntegrable (fun y => greenKernel .IH3 δ z y * y ^ β) volume a b := by
        intro a b
        have hc : Continuous (fun y => greenKernel .IH3 δ z y) := by
          unfold greenKernel; fun_prop
        exact (hi_b a b).continuousOn_mul hc.continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals (hK_int 0 z) (hK_int z δ)]
      have hL : (∫ y in (0 : ℝ)..z, greenKernel .IH3 δ z y * y ^ β) =
          (δ - z) * (z ^ (β + 1) / (β + 1)) := by
        have hc : Set.EqOn (fun y => greenKernel .IH3 δ z y * y ^ β)
            (fun y => (δ - z) * y ^ β) (Set.uIcc 0 z) := by
          intro y hy
          rw [Set.uIcc_of_le hz.1] at hy
          dsimp only [greenKernel]; rw [max_eq_left hy.2]
        rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
      have hR : (∫ y in z..δ, greenKernel .IH3 δ z y * y ^ β) =
          δ * ((δ ^ (β + 1) - z ^ (β + 1)) / (β + 1)) -
          ((δ ^ (β + 2) - z ^ (β + 2)) / (β + 2)) := by
        have hc : Set.EqOn (fun y => greenKernel .IH3 δ z y * y ^ β)
            (fun y => δ * y ^ β - y ^ (β + 1)) (Set.uIcc z δ) := by
          intro y hy
          rw [Set.uIcc_of_le hz.2] at hy
          dsimp only [greenKernel]
          rw [max_eq_right hy.1, show (δ - y) * y ^ β = δ * y ^ β - y * y ^ β by ring,
            hpow_mul y (le_trans hz.1 hy.1)]
        rw [intervalIntegral.integral_congr hc,
          intervalIntegral.integral_sub ((hi_b z δ).const_mul δ) (hi_b1 z δ),
          intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
          show β + 1 + 1 = β + 2 by ring]
      rw [hL, hR]
      have hδp : δ * δ ^ (β + 1) = δ ^ (β + 2) := by
        rw [show β + 2 = (β + 1) + 1 by ring, Real.rpow_add_one hδne (β + 1), mul_comm]
      have hzp : z * z ^ (β + 1) = z ^ (β + 2) := by
        rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
        · rw [zero_mul, Real.zero_rpow hb2]
        · rw [show β + 2 = (β + 1) + 1 by ring, Real.rpow_add_one (ne_of_gt hz_pos) (β + 1), mul_comm]
      have hsum : (δ - z) * (z ^ (β + 1) / (β + 1)) +
          (δ * ((δ ^ (β + 1) - z ^ (β + 1)) / (β + 1)) - (δ ^ (β + 2) - z ^ (β + 2)) / (β + 2)) =
          (δ ^ (β + 2) - z ^ (β + 2)) / ((β + 1) * (β + 2)) := by
        have h1 : (δ - z) * (z ^ (β + 1) / (β + 1)) +
            (δ * ((δ ^ (β + 1) - z ^ (β + 1)) / (β + 1)) - (δ ^ (β + 2) - z ^ (β + 2)) / (β + 2)) =
            (δ * δ ^ (β + 1) - z * z ^ (β + 1)) / (β + 1) - (δ ^ (β + 2) - z ^ (β + 2)) / (β + 2) := by ring
        rw [h1, hδp, hzp]
        field_simp [hb1, hb2]; ring
      rw [hsum]
      have hz_mul2 : z ^ β * z ^ (β + 2) = z ^ (2 * β + 2) := by
        rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
        · rw [Real.zero_rpow hb2, mul_zero, Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_add hz_pos]; congr 1; ring
      rw [show z ^ β * ((δ ^ (β + 2) - z ^ (β + 2)) / ((β + 1) * (β + 2))) =
          (δ ^ (β + 2) * z ^ β - z ^ β * z ^ (β + 2)) / ((β + 1) * (β + 2)) by ring, hz_mul2]
    rw [intervalIntegral.integral_congr hinner]
    have hi_a : IntervalIntegrable (fun z : ℝ => (δ ^ (β + 2) / ((β + 1) * (β + 2))) * z ^ β) volume 0 δ :=
      (hi_b 0 δ).const_mul _
    have hi_c : IntervalIntegrable (fun z : ℝ => ((β + 1) * (β + 2))⁻¹ * z ^ (2 * β + 2)) volume 0 δ :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have hfun : (fun z : ℝ => (δ ^ (β + 2) * z ^ β - z ^ (2 * β + 2)) / ((β + 1) * (β + 2))) =
        fun z => (δ ^ (β + 2) / ((β + 1) * (β + 2))) * z ^ β -
          ((β + 1) * (β + 2))⁻¹ * z ^ (2 * β + 2) := by ext z; ring
    rw [hfun, intervalIntegral.integral_sub hi_a hi_c,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero]
    have hp1 : δ ^ (β + 2) * δ ^ (β + 1) = δ ^ (2 * β + 3) := by
      rw [← Real.rpow_add hδ]; congr 1; ring
    have hp2 : δ ^ (2 * β + 2 + 1) = δ ^ (2 * β + 3) := by congr 1; ring
    rw [show δ ^ (β + 2) / ((β + 1) * (β + 2)) * (δ ^ (β + 1) / (β + 1)) -
        ((β + 1) * (β + 2))⁻¹ * (δ ^ (2 * β + 2 + 1) / (2 * β + 2 + 1)) =
        (δ ^ (β + 2) * δ ^ (β + 1)) / ((β + 1) ^ 2 * (β + 2)) -
        δ ^ (2 * β + 2 + 1) / ((β + 1) * (β + 2) * (2 * β + 3)) by
          have h2b21 : 2 * β + 2 + 1 = 2 * β + 3 := by ring
          rw [h2b21]; field_simp [hb1, hb2, h2b3], hp1, hp2]
    have h32 : β + 3 - 2 = β + 1 := by ring
    rw [h32]
    field_simp [hb1, hb2, h2b3]; ring

/-! ## 3. Unique Global Optimization of Master Thin-Layer Bound (Eqs. (8)--(9)) -/

private lemma masterLayerCoeff_pos (ih : IHConfig) {β : ℝ} (hβ : 0 ≤ β) :
    0 < masterLayerCoeff ih β := by
  unfold masterLayerCoeff
  have hm_pos : (0 : ℝ) < (ihMass ih : ℝ) := by cases ih <;> simp [ihMass]
  have h1 : 0 < β + 3 - (ihSigma ih : ℝ) := by cases ih <;> simp [ihSigma] <;> linarith
  have h2 : 0 < 2 * β + 3 := by linarith
  positivity

private lemma masterLayer_optimization (ih : IHConfig) (β L : ℝ) (hβ : 0 ≤ β) (hL : 0 ≤ L) :
    0 < masterLayerOptDelta ih β L ∧
    masterLayerOptDelta ih β L ≤ 1 ∧
    (∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      masterLayerBound ih β L δ ≤ masterLayerBound ih β L (masterLayerOptDelta ih β L)) ∧
    (0 < L → masterLayerOptDelta ih β L < 1 →
      masterLayerBound ih β L (masterLayerOptDelta ih β L) =
        ((β + 1) / (2 * ((ihSigma ih : ℝ) + β + 1))) *
          (masterLayerOptDelta ih β L) ^ (ihSigma ih)) := by
  set σ : ℕ := ihSigma ih
  set cσ : ℝ := masterLayerCoeff ih β
  have hcσ_pos : 0 < cσ := masterLayerCoeff_pos ih hβ
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by cases ih <;> simp [σ, ihSigma]
  by_cases hL0 : L ≤ 0
  · have hLeq : L = 0 := le_antisymm hL0 hL
    have hopt : masterLayerOptDelta ih β L = 1 := by
      unfold masterLayerOptDelta; exact ite_eq_left hL0
    rw [hopt]
    refine ⟨zero_lt_one, le_rfl, ?_, fun hLp _ => absurd hLp (not_lt.mpr hL0)⟩
    intro δ hδ
    unfold masterLayerBound
    rw [hLeq]; simp only [mul_zero, zero_mul, sub_zero, one_pow]
    have hpow : δ ^ σ ≤ 1 := pow_le_one₀ hδ.1.le hδ.2
    linarith
  · push Not at hL0
    set A : ℝ := (σ : ℝ) / (2 * ((σ : ℝ) + β + 1) * cσ * L)
    have hA_pos : 0 < A := by positivity
    set δc : ℝ := A ^ ((β + 1)⁻¹)
    have hδc_pos : 0 < δc := Real.rpow_pos_of_pos hA_pos _
    have hopt_eq : masterLayerOptDelta ih β L = min 1 δc := by
      unfold masterLayerOptDelta; exact ite_eq_right (not_le.mpr hL0)
    rw [hopt_eq]
    have hmin_pos : 0 < min 1 δc := lt_min zero_lt_one hδc_pos
    have hmin_le1 : min 1 δc ≤ 1 := min_le_left _ _
    have hδc_pow : δc ^ (β + 1) = A := by
      dsimp only [δc]
      rw [← Real.rpow_mul hA_pos.le, inv_mul_cancel₀ (by linarith : β + 1 ≠ 0), Real.rpow_one]
    have hderiv : ∀ x : ℝ, 0 < x →
        HasDerivAt (masterLayerBound ih β L)
          (x ^ (σ - 1) * ((σ : ℝ) / 2 - ((σ : ℝ) + β + 1) * cσ * L * x ^ (β + 1))) x := by
      intro x hx
      have heq : masterLayerBound ih β L =ᶠ[nhds x]
          fun t => (1 / 2 : ℝ) * t ^ σ - (cσ * L) * t ^ ((σ : ℝ) + β + 1) := by
        filter_upwards [Ioi_mem_nhds hx] with t ht
        unfold masterLayerBound
        have h1 : t ^ σ * t ^ (β + 1) = t ^ ((σ : ℝ) + β + 1) := by
          rw [← Real.rpow_natCast t σ, ← Real.rpow_add ht]; congr 1; ring
        dsimp only [σ, cσ]
        calc t ^ σ * (1 / 2 - cσ * L * t ^ (β + 1))
            = (1 / 2) * t ^ σ - (cσ * L) * (t ^ σ * t ^ (β + 1)) := by ring
          _ = (1 / 2) * t ^ σ - (cσ * L) * t ^ ((σ : ℝ) + β + 1) := by rw [h1]
      have hd1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ σ) ((1 / 2 : ℝ) * ((σ : ℝ) * x ^ (σ - 1))) x :=
        ((hasDerivAt_pow σ x).const_mul _)
      have hd2 : HasDerivAt (fun t : ℝ => (cσ * L) * t ^ ((σ : ℝ) + β + 1))
          ((cσ * L) * (((σ : ℝ) + β + 1) * x ^ ((σ : ℝ) + β + 1 - 1))) x :=
        ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul _)
      refine (hd1.sub hd2).congr_of_eventuallyEq heq |>.congr_deriv ?_
      have hxp : x ^ ((σ : ℝ) + β + 1 - 1) = x ^ (σ - 1) * x ^ (β + 1) := by
        have hσge : 1 ≤ σ := by cases ih <;> simp [σ, ihSigma]
        rw [← Real.rpow_natCast x (σ - 1), ← Real.rpow_add hx, Nat.cast_sub hσge, Nat.cast_one]
        congr 1; ring
      rw [hxp]; ring
    have hmono : MonotoneOn (masterLayerBound ih β L) (Set.Ioc 0 (min 1 δc)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (min 1 δc)) ?_ ?_ ?_
      · refine ContinuousOn.mul (continuous_pow σ).continuousOn ?_
        refine continuousOn_const.sub (continuousOn_const.mul ?_)
        intro x hx
        exact (Real.continuousAt_rpow_const x (β + 1) (Or.inl (ne_of_gt hx.1))).continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hderiv x hx.1).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hderiv x hx.1).deriv]
        have hx_le : x ≤ δc := le_trans hx.2.le (min_le_right _ _)
        have hpow_le : x ^ (β + 1) ≤ A := by
          rw [← hδc_pow]
          exact Real.rpow_le_rpow hx.1.le hx_le (by linarith)
        have hterm : ((σ : ℝ) + β + 1) * cσ * L * x ^ (β + 1) ≤ (σ : ℝ) / 2 := by
          calc ((σ : ℝ) + β + 1) * cσ * L * x ^ (β + 1)
              ≤ ((σ : ℝ) + β + 1) * cσ * L * A :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = (σ : ℝ) / 2 := by
                dsimp only [A]
                have hne : ((σ : ℝ) + β + 1) * cσ * L ≠ 0 := by positivity
                field_simp [hne]
        exact mul_nonneg (pow_nonneg hx.1.le _) (sub_nonneg.mpr hterm)
    have hanti : AntitoneOn (masterLayerBound ih β L) (Set.Icc (min 1 δc) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (min 1 δc) 1) ?_ ?_ ?_
      · refine ContinuousOn.mul (continuous_pow σ).continuousOn ?_
        refine continuousOn_const.sub (continuousOn_const.mul ?_)
        intro x hx
        exact (Real.continuousAt_rpow_const x (β + 1)
          (Or.inl (ne_of_gt (lt_of_lt_of_le hmin_pos hx.1)))).continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x (lt_trans hmin_pos hx.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx_pos : 0 < x := lt_trans hmin_pos hx.1
        rw [(hderiv x hx_pos).deriv]
        have hδc_lt1 : δc < 1 := by
          by_contra hge; push Not at hge
          rw [min_eq_left hge] at hx
          linarith [hx.1, hx.2]
        have hx_ge : δc ≤ x := by
          rw [min_eq_right hδc_lt1.le] at hx; exact hx.1.le
        have hpow_ge : A ≤ x ^ (β + 1) := by
          rw [← hδc_pow]
          exact Real.rpow_le_rpow hδc_pos.le hx_ge (by linarith)
        have hterm : (σ : ℝ) / 2 ≤ ((σ : ℝ) + β + 1) * cσ * L * x ^ (β + 1) := by
          calc (σ : ℝ) / 2 = ((σ : ℝ) + β + 1) * cσ * L * A := by
                dsimp only [A]
                have hne : ((σ : ℝ) + β + 1) * cσ * L ≠ 0 := by positivity
                field_simp [hne]
            _ ≤ ((σ : ℝ) + β + 1) * cσ * L * x ^ (β + 1) :=
                mul_le_mul_of_nonneg_left hpow_ge (by positivity)
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx_pos.le _) (sub_nonpos.mpr hterm)
    refine ⟨hmin_pos, hmin_le1, ?_, ?_⟩
    · intro δ hδ
      rcases le_total δ (min 1 δc) with hle | hge
      · exact hmono ⟨hδ.1, hle⟩ ⟨hmin_pos, le_rfl⟩ hle
      · exact hanti ⟨le_rfl, hmin_le1⟩ ⟨hge, hδ.2⟩ hge
    · intro _ hlt1
      have hmin_eq : min 1 δc = δc := by
        rcases min_cases 1 δc with ⟨h1, _⟩ | ⟨h2, _⟩
        · linarith
        · exact h2
      rw [hmin_eq]
      unfold masterLayerBound
      dsimp only [σ, cσ] at hδc_pow ⊢
      rw [hδc_pow]
      dsimp only [A]
      have hcL : cσ * L ≠ 0 := by positivity
      have hden : (σ : ℝ) + β + 1 ≠ 0 := by positivity
      have hsimpl : 1 / 2 - cσ * L * ((σ : ℝ) / (2 * ((σ : ℝ) + β + 1) * cσ * L)) =
          (β + 1) / (2 * ((σ : ℝ) + β + 1)) := by
        field_simp [hcL, hden]; ring
      rw [hsimpl, mul_comm]

/-- Theorem 1 Core Engine (Concave Test-Function Proof, Thin-Layer Green-Kernel Bound, and
Master Layer Optimization, Sections 2.2--2.4, Eqs. (8)--(13)). -/
theorem thm1_concave_and_thin_layer_master :
    (∀ (δ : ℝ), 0 < δ →
      let lam0 : ℝ := δ ^ 2 / 2
      (∀ τ ≥ 0,
        0 ≤ expConcaveTest lam0 τ ∧ expConcaveTest lam0 τ ≤ τ ∧
        |expConcaveTest lam0 τ - lam0 / 2| ≤ lam0 / 2 ∧
        deriv (expConcaveTest lam0) τ = Real.exp (-τ / lam0) ∧
        deriv (deriv (expConcaveTest lam0)) τ ≤ 0 ∧
        ∀ z ∈ Set.Icc (0 : ℝ) δ,
          cutoffChi δ z ≤
            cutoffChi δ z * deriv (expConcaveTest lam0) τ + (2 / δ ^ 2) * expConcaveTest lam0 τ) ∧
      (∀ τ ≥ 0,
        let ξ0 : ℝ := max 0 (1 - τ / (2 * lam0))
        0 ≤ quadConcaveTest lam0 τ ∧ quadConcaveTest lam0 τ ≤ τ ∧
        |quadConcaveTest lam0 τ - lam0 / 2| ≤ lam0 / 2 ∧
        ∀ z ∈ Set.Icc (0 : ℝ) δ,
          cutoffChi δ z ≤ cutoffChi δ z * ξ0 + (2 / δ ^ 2) * quadConcaveTest lam0 τ) ∧
      (∫ z in (0 : ℝ)..δ, cutoffChi δ z) = δ / 3 ∧
      (∀ β ≥ 0,
        (∫ z in (0 : ℝ)..δ, (2 / δ) * (1 - z / δ) * z ^ β) =
          2 * δ ^ β / ((β + 1) * (β + 2)))) ∧
    (∀ (ih : IHConfig) (δ : ℝ), 0 < δ →
      (∀ z ∈ Set.Icc (0 : ℝ) δ, ∀ y ∈ Set.Icc (0 : ℝ) δ, 0 ≤ greenKernel ih δ z y) ∧
      (∀ (g w : ℝ → ℝ),
        ContDiff ℝ 2 g → Continuous w → g δ = 0 →
        (ih = .IH1 → g 0 = 0) → (ih = .IH3 → deriv g 0 = 0) →
        (∫ z in (0 : ℝ)..δ, w z * g z) ^ 2 ≤
          (∫ z in (0 : ℝ)..δ, (deriv g z) ^ 2) *
            (∫ z in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, greenKernel ih δ z y * w z * w y)) ∧
      (∀ β ≥ 0,
        (∫ z in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, greenKernel ih δ z y * z ^ β * y ^ β) =
          δ ^ (2 * β + 3) / ((β + 3 - (ihSigma ih : ℝ)) ^ 2 * (2 * β + 3)))) ∧
    (∀ (ih : IHConfig) (β L : ℝ), 0 ≤ β → 0 ≤ L →
      0 < masterLayerOptDelta ih β L ∧
      masterLayerOptDelta ih β L ≤ 1 ∧
      (∀ δ ∈ Set.Ioc (0 : ℝ) 1,
        masterLayerBound ih β L δ ≤ masterLayerBound ih β L (masterLayerOptDelta ih β L)) ∧
      (0 < L → masterLayerOptDelta ih β L < 1 →
        masterLayerBound ih β L (masterLayerOptDelta ih β L) =
          ((β + 1) / (2 * ((ihSigma ih : ℝ) + β + 1))) *
            (masterLayerOptDelta ih β L) ^ (ihSigma ih))) :=
  ⟨concave_test_properties,
   fun ih δ hδ =>
     ⟨greenKernel_nonneg ih δ hδ,
      greenKernel_pairing ih δ hδ,
      fun β hβ => greenKernel_power_double_integral ih δ β hδ hβ⟩,
   masterLayer_optimization⟩

end GoluskinBottomHeatLoss
