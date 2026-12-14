/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import GoluskinBottomHeatLoss.Core

/-!
# Section 2.1: Static Conductive Profile, Vertical Poincaré Bound, and Global Balances

Proves `sec2_conductive_and_global_balances` (Eqs. (3)--(6)):
1. Exact smoothness, derivatives, boundary conditions, and `L¹`/`H¹` normalizations of the
   static conductive profile `C(z)` for both `IH1` (`m = 12`) and `IH3` (`m = 3`);
2. Exact integration-by-parts identity `∫_0^1 f = ∫_0^1 C' f'` and vertical Cauchy--Schwarz
   Poincaré bound `m (∫_0^1 f)² ≤ ∫_0^1 (f')²` for all `C¹` profiles satisfying the cold-plate
   boundary conditions;
3. Global *a priori* scalar bounds `E ≤ R / 2`, `Θ ≤ 1 / m`, and `H ≤ 1 / (4 m)` (Eq. (6)).
-/

@[expose] public section

namespace GoluskinBottomHeatLoss

open MeasureTheory

private lemma conductiveProfile_hasDerivAt (ih : IHConfig) (z : ℝ) :
    HasDerivAt (conductiveProfile ih) (conductiveProfileDeriv ih z) z := by
  cases ih with
  | IH1 =>
    unfold conductiveProfile conductiveProfileDeriv
    have h1 : HasDerivAt (fun x : ℝ => x * (1 - x) / 2) ((1 * (1 - z) + z * (0 - 1)) / 2) z :=
      ((hasDerivAt_id z).mul ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z))).div_const 2
    convert h1 using 1; ring
  | IH3 =>
    unfold conductiveProfile conductiveProfileDeriv
    have h1 := ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).pow 2)).div_const 2
    exact h1.congr_deriv (by simp; ring)

private lemma conductiveProfileDeriv_hasDerivAt (ih : IHConfig) (z : ℝ) :
    HasDerivAt (conductiveProfileDeriv ih) (-1) z := by
  cases ih with
  | IH1 =>
    unfold conductiveProfileDeriv
    have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) - x) (0 - 1) z :=
      (hasDerivAt_const z (1 / 2 : ℝ)).sub (hasDerivAt_id z)
    convert h1 using 1; ring
  | IH3 =>
    unfold conductiveProfileDeriv
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) z := (hasDerivAt_id z).neg
    exact h1

private lemma conductiveProfile_props (ih : IHConfig) :
    ContDiff ℝ (⊤ : ℕ∞) (conductiveProfile ih) ∧
    (∀ z, deriv (conductiveProfile ih) z = conductiveProfileDeriv ih z) ∧
    (∀ z, deriv (conductiveProfileDeriv ih) z = -1) ∧
    (ih = .IH1 → conductiveProfile ih 0 = 0) ∧
    (ih = .IH3 → conductiveProfileDeriv ih 0 = 0) ∧
    conductiveProfile ih 1 = 0 ∧
    (∫ z in (0 : ℝ)..1, conductiveProfile ih z) = (ihMass ih : ℝ)⁻¹ ∧
    (∫ z in (0 : ℝ)..1, (conductiveProfileDeriv ih z) ^ 2) = (ihMass ih : ℝ)⁻¹ := by
  refine ⟨?_, fun z => (conductiveProfile_hasDerivAt ih z).deriv,
    fun z => (conductiveProfileDeriv_hasDerivAt ih z).deriv, ?_, ?_, ?_, ?_, ?_⟩
  · cases ih <;> unfold conductiveProfile <;> fun_prop
  · intro h; subst h; simp [conductiveProfile]
  · intro h; subst h; simp [conductiveProfileDeriv]
  · cases ih <;> simp [conductiveProfile]
  · cases ih with
    | IH1 =>
      simp only [conductiveProfile, ihMass, Nat.cast_ofNat]
      have hF : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => x ^ 2 / 4 - x ^ 3 / 6) (z * (1 - z) / 2) z := by
        intro z _
        have h1 := (((hasDerivAt_id z).pow 2).div_const 4).sub (((hasDerivAt_id z).pow 3).div_const 6)
        exact h1.congr_deriv (by simp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num
    | IH3 =>
      simp only [conductiveProfile, ihMass, Nat.cast_ofNat]
      have hF : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => x / 2 - x ^ 3 / 6) ((1 - z ^ 2) / 2) z := by
        intro z _
        have h1 := ((hasDerivAt_id z).div_const 2).sub (((hasDerivAt_id z).pow 3).div_const 6)
        exact h1.congr_deriv (by simp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num
  · cases ih with
    | IH1 =>
      simp only [conductiveProfileDeriv, ihMass, Nat.cast_ofNat]
      have hF : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => -(1 / 2 - x) ^ 3 / 3) ((1 / 2 - z) ^ 2) z := by
        intro z _
        have h0 := (hasDerivAt_const z (1 / 2 : ℝ)).sub (hasDerivAt_id z)
        have h1 := ((h0.pow 3).neg).div_const 3
        exact h1.congr_deriv (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num
    | IH3 =>
      simp only [conductiveProfileDeriv, ihMass, Nat.cast_ofNat]
      have hF : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => x ^ 3 / 3) ((-z) ^ 2) z := by
        intro z _
        have h1 := ((hasDerivAt_id z).pow 3).div_const 3
        exact h1.congr_deriv (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num

private lemma vertical_poincare (ih : IHConfig) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hf0 : ih = .IH1 → f 0 = 0) (hf1 : f 1 = 0) :
    (∫ z in (0 : ℝ)..1, f z) = ∫ z in (0 : ℝ)..1, conductiveProfileDeriv ih z * deriv f z ∧
    (ihMass ih : ℝ) * (∫ z in (0 : ℝ)..1, f z) ^ 2 ≤
      ∫ z in (0 : ℝ)..1, (deriv f z) ^ 2 := by
  have hC'_cont : Continuous (conductiveProfileDeriv ih) := by
    cases ih <;> unfold conductiveProfileDeriv <;> fun_prop
  have hf_cont : Continuous f := hf.continuous
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hibp : ∫ z in (0 : ℝ)..1, conductiveProfileDeriv ih z * deriv f z =
      conductiveProfileDeriv ih 1 * f 1 - conductiveProfileDeriv ih 0 * f 0 -
        ∫ z in (0 : ℝ)..1, (-1 : ℝ) * f z := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun z _ => conductiveProfileDeriv_hasDerivAt ih z)
      (fun z _ => (hf.differentiable (by norm_num) z).hasDerivAt)
      (continuous_const.intervalIntegrable 0 1)
      (hdf_cont.intervalIntegrable 0 1)
  have hbdy : conductiveProfileDeriv ih 1 * f 1 - conductiveProfileDeriv ih 0 * f 0 = 0 := by
    rw [hf1, mul_zero, zero_sub]
    cases ih with
    | IH1 => rw [hf0 rfl, mul_zero, neg_zero]
    | IH3 => simp [conductiveProfileDeriv]
  have hid : (∫ z in (0 : ℝ)..1, f z) = ∫ z in (0 : ℝ)..1, conductiveProfileDeriv ih z * deriv f z := by
    rw [hibp, hbdy, zero_sub]
    simp only [neg_one_mul, intervalIntegral.integral_neg, neg_neg]
  refine ⟨hid, ?_⟩
  set m : ℝ := (ihMass ih : ℝ)
  set I : ℝ := ∫ z in (0 : ℝ)..1, f z
  have hm_pos : 0 < m := by cases ih <;> simp [m, ihMass]
  have hC'_sq : ∫ z in (0 : ℝ)..1, (conductiveProfileDeriv ih z) ^ 2 = m⁻¹ :=
    (conductiveProfile_props ih).2.2.2.2.2.2.2
  have hsq_nn : 0 ≤ ∫ z in (0 : ℝ)..1, (deriv f z - (m * I) * conductiveProfileDeriv ih z) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun z _ => sq_nonneg _
  have h_expand :
      (∫ z in (0 : ℝ)..1, (deriv f z - (m * I) * conductiveProfileDeriv ih z) ^ 2) =
      (∫ z in (0 : ℝ)..1, (deriv f z) ^ 2) -
        2 * (m * I) * (∫ z in (0 : ℝ)..1, conductiveProfileDeriv ih z * deriv f z) +
        (m * I) ^ 2 * (∫ z in (0 : ℝ)..1, (conductiveProfileDeriv ih z) ^ 2) := by
    have hfun : (fun z => (deriv f z - (m * I) * conductiveProfileDeriv ih z) ^ 2) =
        fun z => (deriv f z) ^ 2 - 2 * (m * I) * (conductiveProfileDeriv ih z * deriv f z) +
          (m * I) ^ 2 * (conductiveProfileDeriv ih z) ^ 2 := by
      ext z; ring
    rw [hfun]
    have hi1 : IntervalIntegrable (fun z => (deriv f z) ^ 2) volume 0 1 :=
      (hdf_cont.pow 2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun z => 2 * (m * I) * (conductiveProfileDeriv ih z * deriv f z)) volume 0 1 :=
      (continuous_const.mul (hC'_cont.mul hdf_cont)).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun z => (m * I) ^ 2 * (conductiveProfileDeriv ih z) ^ 2) volume 0 1 :=
      (continuous_const.mul (hC'_cont.pow 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [h_expand, ← hid, hC'_sq] at hsq_nn
  have hsimp : 2 * (m * I) * I - (m * I) ^ 2 * m⁻¹ = m * I ^ 2 := by
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    field_simp [hm_ne]; ring
  linarith

private lemma global_scalar_bounds (ih : IHConfig) (R Q Θ E H : ℝ)
    (hR : 0 < R) (_hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1 / 2) (_hE0 : 0 ≤ E) (hERQ : E ≤ R * Q)
    (hΘ0 : 0 ≤ Θ) (hH0 : 0 ≤ H) (hHΘ : H + (ihMass ih : ℝ) * Θ ^ 2 ≤ Θ) :
    E ≤ globalE0 R ∧ Θ ≤ (ihMass ih : ℝ)⁻¹ ∧
      H ≤ Θ - (ihMass ih : ℝ) * Θ ^ 2 ∧ H ≤ globalH0 ih := by
  set m : ℝ := (ihMass ih : ℝ)
  have hm_pos : 0 < m := by cases ih <;> simp [m, ihMass]
  have hE_le : E ≤ globalE0 R := by
    unfold globalE0
    nlinarith
  have hΘ_le : Θ ≤ m⁻¹ := by
    have hmΘ2 : m * Θ ^ 2 ≤ Θ := by linarith
    rcases eq_or_lt_of_le hΘ0 with rfl | hΘ_pos
    · positivity
    · have h1 : m * Θ ≤ 1 := by nlinarith
      rw [inv_eq_one_div, le_div_iff₀ hm_pos]
      linarith
  have hH_sub : H ≤ Θ - m * Θ ^ 2 := by linarith
  have hH_le : H ≤ globalH0 ih := by
    unfold globalH0
    have hsq : 0 ≤ m * (Θ - (2 * m)⁻¹) ^ 2 := mul_nonneg hm_pos.le (sq_nonneg _)
    have hid : Θ - m * Θ ^ 2 = (4 * m)⁻¹ - m * (Θ - (2 * m)⁻¹) ^ 2 := by
      have hm_ne : m ≠ 0 := ne_of_gt hm_pos
      field_simp [hm_ne]; ring
    linarith
  exact ⟨hE_le, hΘ_le, hH_sub, hH_le⟩

/-- Section 2.1 (Conductive Profile, Vertical Poincaré Bound, and Global A Priori Balances,
Eqs. (3)--(6)). -/
theorem sec2_conductive_and_global_balances :
    (∀ ih : IHConfig,
      ContDiff ℝ (⊤ : ℕ∞) (conductiveProfile ih) ∧
      (∀ z, deriv (conductiveProfile ih) z = conductiveProfileDeriv ih z) ∧
      (∀ z, deriv (conductiveProfileDeriv ih) z = -1) ∧
      (ih = .IH1 → conductiveProfile ih 0 = 0) ∧
      (ih = .IH3 → conductiveProfileDeriv ih 0 = 0) ∧
      conductiveProfile ih 1 = 0 ∧
      (∫ z in (0 : ℝ)..1, conductiveProfile ih z) = (ihMass ih : ℝ)⁻¹ ∧
      (∫ z in (0 : ℝ)..1, (conductiveProfileDeriv ih z) ^ 2) = (ihMass ih : ℝ)⁻¹) ∧
    (∀ (ih : IHConfig) (f : ℝ → ℝ),
      ContDiff ℝ 1 f →
      (ih = .IH1 → f 0 = 0) →
      f 1 = 0 →
      (∫ z in (0 : ℝ)..1, f z) = ∫ z in (0 : ℝ)..1, conductiveProfileDeriv ih z * deriv f z ∧
      (ihMass ih : ℝ) * (∫ z in (0 : ℝ)..1, f z) ^ 2 ≤
        ∫ z in (0 : ℝ)..1, (deriv f z) ^ 2) ∧
    (∀ (ih : IHConfig) (R Q Θ E H : ℝ),
      0 < R → 0 ≤ Q → Q ≤ 1 / 2 → 0 ≤ E → E ≤ R * Q → 0 ≤ Θ → 0 ≤ H →
      H + (ihMass ih : ℝ) * Θ ^ 2 ≤ Θ →
      E ≤ globalE0 R ∧ Θ ≤ (ihMass ih : ℝ)⁻¹ ∧
        H ≤ Θ - (ihMass ih : ℝ) * Θ ^ 2 ∧ H ≤ globalH0 ih) :=
  ⟨conductiveProfile_props, vertical_poincare, global_scalar_bounds⟩

end GoluskinBottomHeatLoss
