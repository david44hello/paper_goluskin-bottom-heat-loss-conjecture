/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import GoluskinBottomHeatLoss.Core

/-!
# Sections 6.1--6.2: Weighted Wall Measurements and Uniform Scalar Reduction (Theorem 3)

Proves `thm3_weighted_wall_and_scalar_reduction` (Theorem 3 Eqs. (23)--(24)):
1. Exact weighted wall Fubini--Cauchy--Schwarz inequality via integration by parts and scaling,
   controlled by `weightMoment3 f`;
2. Exact minimization of `2 Q² - K Q^{3/4}` on `[0, 1/2]` at `Q₀ = min(1/2, (3 K / 16)^{4/5})`
   and exact `R`-power cancellation showing `0 < sfMeanResidual` implies `Θ ≥ c R^{-5/17}`;
3. Monotonicity of `sfMeanResidual` in `δ` (hence all `R ≥ R₀`) and the `δ = 0` asymptotic
   threshold criterion.
-/

@[expose] public section

namespace GoluskinBottomHeatLoss

open MeasureTheory

/-! ## 1. Weighted Wall Convective Moment Inequality -/

private lemma weighted_wall_convective_bound (δ : ℝ) (f D : ℝ → ℝ)
    (hδ : 0 < δ) (hf : Continuous f) (hD : Continuous D)
    (_hf_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x)
    (_hD_nn : ∀ y ∈ Set.Icc (0 : ℝ) δ, 0 ≤ D y) :
    ((1 / δ) * ∫ r in (0 : ℝ)..δ, r * f (r / δ) * (∫ y in (0 : ℝ)..r, D y)) ^ 2 ≤
      δ ^ 3 * weightMoment3 f * ∫ y in (0 : ℝ)..δ, (D y) ^ 2 := by
  let F : ℝ → ℝ := fun x => ∫ t in x..1, t * f t
  let G : ℝ → ℝ := fun r => F (r / δ)
  let J : ℝ → ℝ := fun r => ∫ y in (0 : ℝ)..r, D y
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (-(x * f x)) x := fun x =>
    intervalIntegral.integral_hasDerivAt_left
      (Continuous.intervalIntegrable (by fun_prop) x 1)
      (Continuous.stronglyMeasurableAtFilter (by fun_prop) volume (nhds x))
      (Continuous.continuousAt (by fun_prop))
  have hG_deriv : ∀ r : ℝ, HasDerivAt G (-((r / δ ^ 2) * f (r / δ))) r := by
    intro r
    have h1 : HasDerivAt (fun x : ℝ => x / δ) (1 / δ) r := (hasDerivAt_id r).div_const δ
    have h2 := (hF_deriv (r / δ)).comp r h1
    exact h2.congr_deriv (by field_simp [ne_of_gt hδ])
  have hJ_deriv : ∀ r : ℝ, HasDerivAt J (D r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 r)
      (hD.stronglyMeasurableAtFilter volume (nhds r)) hD.continuousAt
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr fun r => (hG_deriv r).continuousAt
  -- Integration by parts on [0, δ]: ∫ G D = (1/δ²) ∫ r f(r/δ) J(r)
  have hibp : (∫ r in (0 : ℝ)..δ, G r * D r) =
      (1 / δ ^ 2) * ∫ r in (0 : ℝ)..δ, r * f (r / δ) * J r := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun r _ => hG_deriv r) (fun r _ => hJ_deriv r)
      (((continuous_id.div_const (δ ^ 2)).mul (hf.comp (continuous_id.div_const δ))).neg.intervalIntegrable 0 δ)
      (hD.intervalIntegrable 0 δ)
    have hbdy : G δ * J δ - G 0 * J 0 = 0 := by
      have hGδ : G δ = 0 := by
        dsimp only [G, F]; rw [div_self (ne_of_gt hδ), intervalIntegral.integral_same]
      have hJ0 : J 0 = 0 := by dsimp only [J]; rw [intervalIntegral.integral_same]
      rw [hGδ, hJ0, zero_mul, mul_zero, sub_zero]
    rw [hbdy, zero_sub] at h1
    have hneg : -(∫ r in (0 : ℝ)..δ, -((r / δ ^ 2) * f (r / δ)) * J r) =
        (1 / δ ^ 2) * ∫ r in (0 : ℝ)..δ, r * f (r / δ) * J r := by
      have hfun : (fun r => -((r / δ ^ 2) * f (r / δ)) * J r) =
          fun r => -((1 / δ ^ 2) * (r * f (r / δ) * J r)) := by ext r; ring
      rw [hfun, intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_const_mul]
    rw [hneg] at h1
    exact h1
  -- Rewrite LHS as δ * ∫ G D
  have hlhs : (1 / δ) * ∫ r in (0 : ℝ)..δ, r * f (r / δ) * J r =
      δ * ∫ r in (0 : ℝ)..δ, G r * D r := by
    rw [hibp]
    have hδne : δ ≠ 0 := ne_of_gt hδ
    field_simp [hδne]
  -- Change of variables: ∫_0^δ G(r)^2 dr = δ * weightMoment3 f
  have hG_sq : (∫ r in (0 : ℝ)..δ, (G r) ^ 2) = δ * weightMoment3 f := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun x : ℝ => (F x) ^ 2)
      (a := (0 : ℝ)) (b := δ) (c := δ⁻¹) (inv_ne_zero (ne_of_gt hδ))
    have h0 : δ⁻¹ * (0 : ℝ) = 0 := mul_zero _
    have h1 : δ⁻¹ * δ = 1 := inv_mul_cancel₀ (ne_of_gt hδ)
    rw [h0, h1, smul_eq_mul, inv_inv] at hcomp
    have heq : (fun r : ℝ => (G r) ^ 2) = fun r => (F (δ⁻¹ * r)) ^ 2 := by
      ext r; dsimp only [G]; rw [div_eq_inv_mul]
    rw [heq, hcomp]
    rfl
  -- Cauchy-Schwarz: (∫ G D)^2 ≤ (∫ G^2) * (∫ D^2)
  have hcs : (∫ r in (0 : ℝ)..δ, G r * D r) ^ 2 ≤
      (∫ r in (0 : ℝ)..δ, (G r) ^ 2) * ∫ r in (0 : ℝ)..δ, (D r) ^ 2 := by
    set A := ∫ r in (0 : ℝ)..δ, (D r) ^ 2
    set B := ∫ r in (0 : ℝ)..δ, (G r) ^ 2
    set C := ∫ r in (0 : ℝ)..δ, G r * D r
    have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * C * t + B := by
      intro t
      have hnn : 0 ≤ ∫ r in (0 : ℝ)..δ, (t * D r + G r) ^ 2 :=
        intervalIntegral.integral_nonneg hδ.le fun r _ => sq_nonneg _
      have hexp : (fun r => (t * D r + G r) ^ 2) =
          fun r => t ^ 2 * (D r) ^ 2 + 2 * t * (G r * D r) + (G r) ^ 2 := by ext r; ring
      rw [hexp] at hnn
      have hi1 : IntervalIntegrable (fun r => t ^ 2 * (D r) ^ 2) volume 0 δ :=
        ((hD.pow 2).const_mul _).intervalIntegrable 0 δ
      have hi2 : IntervalIntegrable (fun r => 2 * t * (G r * D r)) volume 0 δ :=
        ((hG_cont.mul hD).const_mul _).intervalIntegrable 0 δ
      have hi3 : IntervalIntegrable (fun r => (G r) ^ 2) volume 0 δ :=
        (hG_cont.pow 2).intervalIntegrable 0 δ
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hnn
      linarith
    have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hδ.le fun r _ => sq_nonneg _
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · have hC0 : C = 0 := by
        by_contra hCne
        have h := hquad (-(B + 1) / (2 * C))
        rw [← hA0] at h
        have hmul : 2 * C * (-(B + 1) / (2 * C)) = -(B + 1) :=
          mul_div_cancel₀ _ (fun h0 => hCne (by linarith))
        linarith
      rw [hC0, ← hA0]; norm_num
    · have h := hquad (-C / A)
      have hAne : A ≠ 0 := ne_of_gt hA_pos
      have hsimp : A * (-C / A) ^ 2 + 2 * C * (-C / A) + B = (A * B - C ^ 2) / A := by
        field_simp [hAne]; ring
      rw [hsimp, div_nonneg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  rw [hlhs, mul_pow]
  calc δ ^ 2 * (∫ r in (0 : ℝ)..δ, G r * D r) ^ 2
      ≤ δ ^ 2 * ((∫ r in (0 : ℝ)..δ, (G r) ^ 2) * ∫ r in (0 : ℝ)..δ, (D r) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = δ ^ 3 * weightMoment3 f * ∫ y in (0 : ℝ)..δ, (D y) ^ 2 := by rw [hG_sq]; ring

/-! ## 2. Exact `Q`-Minimization and Uniform Scalar Reduction (Eqs. (23)--(24)) -/

private lemma min_two_sq_sub_rpow {K Q : ℝ} (hK : 0 ≤ K) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1 / 2) :
    let Q0 : ℝ := min (1 / 2 : ℝ) ((3 * K / 16) ^ (4 / 5 : ℝ))
    2 * Q0 ^ 2 - K * Q0 ^ (3 / 4 : ℝ) ≤ 2 * Q ^ 2 - K * Q ^ (3 / 4 : ℝ) := by
  intro Q0
  by_cases hK0 : K = 0
  · subst hK0
    have hQ0_eq : Q0 = 0 := by
      dsimp only [Q0]
      rw [mul_zero, zero_div, Real.zero_rpow (by norm_num), min_eq_right (by norm_num)]
    rw [hQ0_eq]; simp; positivity
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    set Qc : ℝ := (3 * K / 16) ^ (4 / 5 : ℝ)
    have hQc_pos : 0 < Qc := Real.rpow_pos_of_pos (by positivity) _
    have hQ0_pos : 0 < Q0 := lt_min (by norm_num) hQc_pos
    have hQ0_le : Q0 ≤ 1 / 2 := min_le_left _ _
    have hQc_pow : Qc ^ (5 / 4 : ℝ) = 3 * K / 16 := by
      dsimp only [Qc]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    let g : ℝ → ℝ := fun q => 2 * q ^ 2 - K * q ^ (3 / 4 : ℝ)
    have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) := by
      refine ContinuousOn.sub (continuous_const.mul (continuous_pow 2)).continuousOn ?_
      refine continuousOn_const.mul ?_
      intro x hx
      exact (Real.continuousAt_rpow_const x (3 / 4 : ℝ) (Or.inr (by norm_num))).continuousWithinAt
    have hg_deriv : ∀ q : ℝ, 0 < q →
        HasDerivAt g ((1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)) * (16 * q ^ (5 / 4 : ℝ) - 3 * K)) q := by
      intro q hq
      have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * q ^ (2 - 1))) q :=
        ((hasDerivAt_pow 2 q).const_mul 2)
      have h2 : HasDerivAt (fun x : ℝ => K * x ^ (3 / 4 : ℝ))
          (K * ((3 / 4 : ℝ) * q ^ ((3 / 4 : ℝ) - 1))) q :=
        ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hq))).const_mul K)
      refine (h1.sub h2).congr_deriv ?_
      have hq1 : q ^ (-(1 / 4 : ℝ)) * q ^ (5 / 4 : ℝ) = q := by
        rw [← Real.rpow_add hq]; norm_num
      have hq2 : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
      rw [hq2]
      calc 2 * (2 * q ^ (2 - 1)) - K * ((3 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)))
          = 4 * q - (3 / 4 : ℝ) * K * q ^ (-(1 / 4 : ℝ)) := by norm_num; ring
        _ = 4 * (q ^ (-(1 / 4 : ℝ)) * q ^ (5 / 4 : ℝ)) - (3 / 4 : ℝ) * K * q ^ (-(1 / 4 : ℝ)) := by rw [hq1]
        _ = (1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)) * (16 * q ^ (5 / 4 : ℝ) - 3 * K) := by ring
    have hanti : AntitoneOn g (Set.Icc 0 Q0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Q0) (hg_cont.mono (Set.Icc_subset_Icc_right hQ0_le)) ?_ ?_
      · intro q hq; rw [interior_Icc] at hq
        exact (hg_deriv q hq.1).differentiableAt.differentiableWithinAt
      · intro q hq; rw [interior_Icc] at hq
        rw [(hg_deriv q hq.1).deriv]
        have hq_le : q ≤ Qc := le_trans hq.2.le (min_le_right _ _)
        have hpow : q ^ (5 / 4 : ℝ) ≤ 3 * K / 16 := by
          rw [← hQc_pow]; exact Real.rpow_le_rpow hq.1.le hq_le (by norm_num)
        have hfac : 16 * q ^ (5 / 4 : ℝ) - 3 * K ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (Real.rpow_nonneg hq.1.le _)) hfac
    have hmono : MonotoneOn g (Set.Icc Q0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc Q0 (1 / 2))
        (hg_cont.mono (Set.Icc_subset_Icc_left hQ0_pos.le)) ?_ ?_
      · intro q hq; rw [interior_Icc] at hq
        exact (hg_deriv q (lt_trans hQ0_pos hq.1)).differentiableAt.differentiableWithinAt
      · intro q hq; rw [interior_Icc] at hq
        have hq_pos : 0 < q := lt_trans hQ0_pos hq.1
        rw [(hg_deriv q hq_pos).deriv]
        have hQc_lt : Qc < 1 / 2 := by
          by_contra hge; push Not at hge
          have hQ0_eq : Q0 = 1 / 2 := min_eq_left hge
          linarith [hq.1, hq.2]
        have hq_ge : Qc ≤ q := by
          have hQ0_eq : Q0 = Qc := min_eq_right hQc_lt.le
          linarith [hq.1]
        have hpow : 3 * K / 16 ≤ q ^ (5 / 4 : ℝ) := by
          rw [← hQc_pow]; exact Real.rpow_le_rpow hQc_pos.le hq_ge (by norm_num)
        have hfac : 0 ≤ 16 * q ^ (5 / 4 : ℝ) - 3 * K := by linarith
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)) hfac
    rcases le_total Q Q0 with hle | hge
    · exact hanti ⟨hQ0, hle⟩ ⟨hQ0_pos.le, le_rfl⟩ hle
    · exact hmono ⟨le_rfl, hQ0_le⟩ ⟨hge, hQ1⟩ hge

private lemma scalar_reduction (ih : IHConfig) (R a1 a2 a3 h c Θ Q : ℝ)
    (hR : 0 < R) (_ha1_0 : 0 ≤ a1) (_ha1_1 : a1 ≤ 1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hh : 0 < h) (hc : 0 < c) (hΘ : 0 ≤ Θ) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1 / 2) :
    let δ : ℝ := h * R ^ (-(5 / 17 : ℝ))
    let L2 : ℝ := R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * Θ ^ (1 / 4 : ℝ) / (3 * Real.sqrt 3)
    (ih = .IH1 → δ ≤ 1 / 2 →
      2 * (1 / 2 - δ * a1) ^ 2 + 2 * Q ^ 2 ≤ Θ * (a2 / δ + a3 * L2 * δ ^ 3) →
      0 < sfMeanResidual .IH1 a1 a2 a3 h c δ →
      c * R ^ (-(5 / 17 : ℝ)) ≤ Θ) ∧
    (ih = .IH3 → δ ≤ 1 →
      (1 - δ * a1) ^ 2 ≤ Θ * (a2 / δ + a3 * L2 * δ ^ 3) →
      0 < sfMeanResidual .IH3 a1 a2 a3 h c δ →
      c * R ^ (-(5 / 17 : ℝ)) ≤ Θ) := by
  intro δ L2
  set X : ℝ := c * R ^ (-(5 / 17 : ℝ))
  set K : ℝ := a3 * h ^ 3 * c ^ (5 / 4 : ℝ) / (3 * Real.sqrt 3)
  have hRp_pos : 0 < R ^ (-(5 / 17 : ℝ)) := Real.rpow_pos_of_pos hR _
  have hδ_pos : 0 < δ := mul_pos hh hRp_pos
  have hX_pos : 0 < X := mul_pos hc hRp_pos
  have hK_nn : 0 ≤ K := by positivity
  -- Evaluate X * (a2 / δ + a3 * L2(X) * δ^3) = c * a2 / h + K * Q^(3/4)
  have hrhs_at_X : X * (a2 / δ + a3 * (R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) /
      (3 * Real.sqrt 3)) * δ ^ 3) = c * a2 / h + K * Q ^ (3 / 4 : ℝ) := by
    have h1 : X * (a2 / δ) = c * a2 / h := by
      dsimp only [X, δ]
      have hne1 : h ≠ 0 := ne_of_gt hh
      have hne2 : R ^ (-(5 / 17 : ℝ)) ≠ 0 := ne_of_gt hRp_pos
      field_simp [hne1, hne2]
    have h2 : X * (a3 * (R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) /
        (3 * Real.sqrt 3)) * δ ^ 3) = K * Q ^ (3 / 4 : ℝ) := by
      have hX_pow : X * X ^ (1 / 4 : ℝ) = c ^ (5 / 4 : ℝ) * R ^ (-(25 / 68 : ℝ)) := by
        dsimp only [X]
        rw [Real.mul_rpow hc.le hRp_pos.le, ← Real.rpow_mul hR.le]
        have hc54 : c * c ^ (1 / 4 : ℝ) = c ^ (5 / 4 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one c]
          rw [← Real.rpow_add hc]; norm_num
        have hR25 : R ^ (-(5 / 17 : ℝ)) * R ^ (-(5 / 17 : ℝ) * (1 / 4 : ℝ)) = R ^ (-(25 / 68 : ℝ)) := by
          rw [← Real.rpow_add hR]; congr 1; norm_num
        calc c * R ^ (-(5 / 17 : ℝ)) * (c ^ (1 / 4 : ℝ) * R ^ (-(5 / 17 : ℝ) * (1 / 4 : ℝ)))
            = (c * c ^ (1 / 4 : ℝ)) * (R ^ (-(5 / 17 : ℝ)) * R ^ (-(5 / 17 : ℝ) * (1 / 4 : ℝ))) := by ring
          _ = c ^ (5 / 4 : ℝ) * R ^ (-(25 / 68 : ℝ)) := by rw [hc54, hR25]
      have hδ3 : δ ^ 3 = h ^ 3 * R ^ (-(15 / 17 : ℝ)) := by
        dsimp only [δ]
        rw [mul_pow, ← Real.rpow_natCast (R ^ (-(5 / 17 : ℝ))) 3, ← Real.rpow_mul hR.le]
        congr 2; norm_num
      have hR_cancel : R ^ (-(25 / 68 : ℝ)) * R ^ (5 / 4 : ℝ) * R ^ (-(15 / 17 : ℝ)) = 1 := by
        rw [← Real.rpow_add hR, ← Real.rpow_add hR]
        have hexp : -(25 / 68 : ℝ) + 5 / 4 + -(15 / 17 : ℝ) = 0 := by norm_num
        rw [hexp, Real.rpow_zero]
      calc X * (a3 * (R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) /
              (3 * Real.sqrt 3)) * δ ^ 3)
          = (X * X ^ (1 / 4 : ℝ)) * a3 * R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * δ ^ 3 /
              (3 * Real.sqrt 3) := by ring
        _ = (c ^ (5 / 4 : ℝ) * R ^ (-(25 / 68 : ℝ))) * a3 * R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) *
              (h ^ 3 * R ^ (-(15 / 17 : ℝ))) / (3 * Real.sqrt 3) := by rw [hX_pow, hδ3]
        _ = (a3 * h ^ 3 * c ^ (5 / 4 : ℝ) / (3 * Real.sqrt 3)) * Q ^ (3 / 4 : ℝ) *
              (R ^ (-(25 / 68 : ℝ)) * R ^ (5 / 4 : ℝ) * R ^ (-(15 / 17 : ℝ))) := by ring
        _ = K * Q ^ (3 / 4 : ℝ) := by rw [hR_cancel, mul_one]
    rw [mul_add, h1, h2]
  have hrhs_mono : Θ ≤ X → Θ * (a2 / δ + a3 * L2 * δ ^ 3) ≤ c * a2 / h + K * Q ^ (3 / 4 : ℝ) := by
    intro hle
    have hL_le : L2 ≤ R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) / (3 * Real.sqrt 3) := by
      dsimp only [L2]
      have hpow : Θ ^ (1 / 4 : ℝ) ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hΘ hle (by norm_num)
      have hnum : R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * Θ ^ (1 / 4 : ℝ) ≤
          R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hQ0 _))
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hL2_nn : 0 ≤ L2 := by
      dsimp only [L2]
      exact div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hQ0 _))
        (Real.rpow_nonneg hΘ _)) (by positivity)
    have hbr_le : a2 / δ + a3 * L2 * δ ^ 3 ≤
        a2 / δ + a3 * (R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) / (3 * Real.sqrt 3)) * δ ^ 3 := by
      gcongr
    calc Θ * (a2 / δ + a3 * L2 * δ ^ 3)
        ≤ X * (a2 / δ + a3 * (R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) /
            (3 * Real.sqrt 3)) * δ ^ 3) :=
          mul_le_mul hle hbr_le (add_nonneg (div_nonneg ha2 hδ_pos.le) (by positivity)) hX_pos.le
      _ = c * a2 / h + K * Q ^ (3 / 4 : ℝ) := hrhs_at_X
  constructor
  · intro _ _ hmaster hres
    by_contra hlt
    push Not at hlt
    have hbound := le_trans hmaster (hrhs_mono hlt.le)
    have hminQ := min_two_sq_sub_rpow hK_nn hQ0 hQ1
    dsimp only [sfMeanResidual] at hres
    linarith
  · intro _ _ hmaster hres
    by_contra hlt
    push Not at hlt
    have hbound := le_trans hmaster (hrhs_mono hlt.le)
    have hQpow : Q ^ (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hQ0 hQ1 (by norm_num)
    have hKQ : K * Q ^ (3 / 4 : ℝ) ≤ K * (1 / 2 : ℝ) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hQpow hK_nn
    dsimp only [sfMeanResidual] at hres
    linarith

/-! ## 3. Monotonicity in `δ` and Limiting Criterion -/

private lemma sfMeanResidual_antitone_delta (ih : IHConfig) (a1 a2 a3 h c δ1 δ2 : ℝ)
    (ha1_0 : 0 ≤ a1) (ha1_1 : a1 ≤ 1) (_hδ1 : 0 ≤ δ1) (hδ12 : δ1 ≤ δ2)
    (h1 : ih = .IH1 → δ2 ≤ 1 / 2) (h3 : ih = .IH3 → δ2 ≤ 1) :
    sfMeanResidual ih a1 a2 a3 h c δ2 ≤ sfMeanResidual ih a1 a2 a3 h c δ1 := by
  cases ih with
  | IH1 =>
    unfold sfMeanResidual
    dsimp only
    have hle : δ2 ≤ 1 / 2 := h1 rfl
    have hnn : 0 ≤ 1 / 2 - δ2 * a1 := by nlinarith
    have hsub : 1 / 2 - δ2 * a1 ≤ 1 / 2 - δ1 * a1 := by nlinarith
    have hsq : (1 / 2 - δ2 * a1) ^ 2 ≤ (1 / 2 - δ1 * a1) ^ 2 := by nlinarith
    linarith
  | IH3 =>
    unfold sfMeanResidual
    dsimp only
    have hle : δ2 ≤ 1 := h3 rfl
    have hnn : 0 ≤ 1 - δ2 * a1 := by nlinarith
    have hsub : 1 - δ2 * a1 ≤ 1 - δ1 * a1 := by nlinarith
    have hsq : (1 - δ2 * a1) ^ 2 ≤ (1 - δ1 * a1) ^ 2 := by nlinarith
    linarith

private lemma sfMeanResidual_asymptotic (ih : IHConfig) (a1 a2 a3 h c : ℝ)
    (ha1_0 : 0 ≤ a1) (ha1_1 : a1 ≤ 1) (hh : 0 < h)
    (hres0 : 0 < sfMeanResidual ih a1 a2 a3 h c 0) :
    ∃ R_star : ℝ, 0 < R_star ∧
      ∀ R ≥ R_star,
        let δ : ℝ := h * R ^ (-(5 / 17 : ℝ))
        (ih = .IH1 → δ ≤ 1 / 2) ∧ (ih = .IH3 → δ ≤ 1) ∧
        0 < sfMeanResidual ih a1 a2 a3 h c δ := by
  have hcont : Continuous (fun δ : ℝ => sfMeanResidual ih a1 a2 a3 h c δ) := by
    cases ih <;> unfold sfMeanResidual <;> dsimp only <;> fun_prop
  have hev : ∀ᶠ δ : ℝ in nhds 0, 0 < sfMeanResidual ih a1 a2 a3 h c δ :=
    hcont.continuousAt.eventually (Ioi_mem_nhds hres0)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  set δ0 : ℝ := min (r / 2) (1 / 2)
  have hδ0_pos : 0 < δ0 := lt_min (by positivity) (by norm_num)
  have hδ0_lt_r : δ0 < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ0_le_half : δ0 ≤ 1 / 2 := min_le_right _ _
  have hres_δ0 : 0 < sfMeanResidual ih a1 a2 a3 h c δ0 := by
    refine hr ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0_pos]
    exact hδ0_lt_r
  set R_star : ℝ := (h / δ0) ^ (17 / 5 : ℝ)
  have hRstar_pos : 0 < R_star := Real.rpow_pos_of_pos (div_pos hh hδ0_pos) _
  refine ⟨R_star, hRstar_pos, ?_⟩
  intro R hR δ
  have hR_pos : 0 < R := lt_of_lt_of_le hRstar_pos hR
  have hδ_le_δ0 : δ ≤ δ0 := by
    have hpow : R ^ (-(5 / 17 : ℝ)) ≤ R_star ^ (-(5 / 17 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hRstar_pos hR (by norm_num)
    have hRstar_pow : R_star ^ (-(5 / 17 : ℝ)) = δ0 / h := by
      dsimp only [R_star]
      rw [← Real.rpow_mul (div_nonneg hh.le hδ0_pos.le)]
      have hexp : (17 / 5 : ℝ) * -(5 / 17 : ℝ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one, inv_div]
    calc δ = h * R ^ (-(5 / 17 : ℝ)) := rfl
      _ ≤ h * R_star ^ (-(5 / 17 : ℝ)) := mul_le_mul_of_nonneg_left hpow hh.le
      _ = h * (δ0 / h) := by rw [hRstar_pow]
      _ = δ0 := mul_div_cancel₀ δ0 (ne_of_gt hh)
  have hδ_nn : 0 ≤ δ := mul_nonneg hh.le (Real.rpow_nonneg hR_pos.le _)
  refine ⟨fun _ => le_trans hδ_le_δ0 hδ0_le_half, fun _ => le_trans hδ_le_δ0 (by linarith), ?_⟩
  exact lt_of_lt_of_le hres_δ0
    (sfMeanResidual_antitone_delta ih a1 a2 a3 h c δ δ0 ha1_0 ha1_1 hδ_nn hδ_le_δ0
      (fun _ => hδ0_le_half) (fun _ => by linarith))

/-- Theorem 3 Analytical Engine (Weighted Wall Measurements and Uniform Scalar Reduction,
Sections 6.1--6.2, Eqs. (23)--(24)). -/
theorem thm3_weighted_wall_and_scalar_reduction :
    (∀ (δ : ℝ) (f D : ℝ → ℝ),
      0 < δ → Continuous f → Continuous D →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) →
      (∀ y ∈ Set.Icc (0 : ℝ) δ, 0 ≤ D y) →
      ((1 / δ) * ∫ r in (0 : ℝ)..δ, r * f (r / δ) * (∫ y in (0 : ℝ)..r, D y)) ^ 2 ≤
        δ ^ 3 * weightMoment3 f * ∫ y in (0 : ℝ)..δ, (D y) ^ 2) ∧
    (∀ (ih : IHConfig) (R a1 a2 a3 h c Θ Q : ℝ),
      0 < R → 0 ≤ a1 → a1 ≤ 1 → 0 ≤ a2 → 0 ≤ a3 → 0 < h → 0 < c →
      0 ≤ Θ → 0 ≤ Q → Q ≤ 1 / 2 →
      let δ : ℝ := h * R ^ (-(5 / 17 : ℝ))
      let L2 : ℝ := R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * Θ ^ (1 / 4 : ℝ) / (3 * Real.sqrt 3)
      (ih = .IH1 → δ ≤ 1 / 2 →
        2 * (1 / 2 - δ * a1) ^ 2 + 2 * Q ^ 2 ≤ Θ * (a2 / δ + a3 * L2 * δ ^ 3) →
        0 < sfMeanResidual .IH1 a1 a2 a3 h c δ →
        c * R ^ (-(5 / 17 : ℝ)) ≤ Θ) ∧
      (ih = .IH3 → δ ≤ 1 →
        (1 - δ * a1) ^ 2 ≤ Θ * (a2 / δ + a3 * L2 * δ ^ 3) →
        0 < sfMeanResidual .IH3 a1 a2 a3 h c δ →
        c * R ^ (-(5 / 17 : ℝ)) ≤ Θ)) ∧
    (∀ (ih : IHConfig) (a1 a2 a3 h c δ1 δ2 : ℝ),
      0 ≤ a1 → a1 ≤ 1 → 0 ≤ δ1 → δ1 ≤ δ2 →
      (ih = .IH1 → δ2 ≤ 1 / 2) → (ih = .IH3 → δ2 ≤ 1) →
      sfMeanResidual ih a1 a2 a3 h c δ2 ≤ sfMeanResidual ih a1 a2 a3 h c δ1) ∧
    (∀ (ih : IHConfig) (a1 a2 a3 h c : ℝ),
      0 ≤ a1 → a1 ≤ 1 → 0 < h →
      0 < sfMeanResidual ih a1 a2 a3 h c 0 →
      ∃ R_star : ℝ, 0 < R_star ∧
        ∀ R ≥ R_star,
          let δ : ℝ := h * R ^ (-(5 / 17 : ℝ))
          (ih = .IH1 → δ ≤ 1 / 2) ∧ (ih = .IH3 → δ ≤ 1) ∧
          0 < sfMeanResidual ih a1 a2 a3 h c δ) :=
  ⟨weighted_wall_convective_bound, scalar_reduction,
   sfMeanResidual_antitone_delta, sfMeanResidual_asymptotic⟩

end GoluskinBottomHeatLoss
