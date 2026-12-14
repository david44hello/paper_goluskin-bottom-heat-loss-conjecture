/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import GoluskinBottomHeatLoss.Core

/-!
# Sections 3.1--3.3 & Lemma 3.1: Wall-Velocity Bounds and Quantitative Stress-Free Trace Inequality

Proves `sec3_wall_velocity_bounds_and_sf_trace` (Table 1 Rows 1--3, Lemma 3.1 Eqs. (14)--(15)):
1. Universal all-`Pr` wall-velocity inequality `w(z)² ≤ z ∫_0^1 (w')²` (`β = 1/2`);
2. Lemma 3.1 (Quantitative stress-free trace inequality, Eq. (14)): exact half-line Green
   function `φ₁`, exact comparison `ψ ≤ φ₁` on `[0, 1]` via the 1D maximum principle, sharp
   spectral sine-series bound, exact peak `sfTraceFactor k λ ≤ 1 / (6 √3 λ)` attained at
   `k = λ / √3`, and optimal `λ`-infimum Eq. (15) yielding `velCoeff .stressFree` (`β = 1`);
3. Rotating rigid-bottom infinite-`Pr` inequality `w(z)² ≤ (z³/3) ∫_0^1 (w'')²` yielding
   `velCoeff .rigidBottom` (`β = 3/2`).
-/

@[expose] public section

namespace GoluskinBottomHeatLoss

open scoped BigOperators
open MeasureTheory

/-! ## 1. Universal (`β = 1/2`) and Rigid-Bottom (`β = 3/2`) 1D Wall Inequalities -/

private lemma universal_wall_ineq (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (hw0 : w 0 = 0) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1, (w z) ^ 2 ≤ z * ∫ y in (0 : ℝ)..1, (deriv w y) ^ 2 := by
  intro z hz
  have hdw_cont : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hftc : w z = ∫ y in (0 : ℝ)..z, deriv w y := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => (hw.differentiable (by norm_num) y).hasDerivAt) (hdw_cont.intervalIntegrable 0 z)
    rw [hw0, sub_zero] at h
    exact h.symm
  have hcs : (∫ y in (0 : ℝ)..z, deriv w y) ^ 2 ≤ z * ∫ y in (0 : ℝ)..z, (deriv w y) ^ 2 := by
    rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
    · simp
    · set A := ∫ y in (0 : ℝ)..z, (deriv w y) ^ 2
      set C := ∫ y in (0 : ℝ)..z, deriv w y
      have hquad : 0 ≤ ∫ y in (0 : ℝ)..z, (deriv w y - C / z) ^ 2 :=
        intervalIntegral.integral_nonneg hz.1 fun _ _ => sq_nonneg _
      have hexp : (fun y => (deriv w y - C / z) ^ 2) =
          fun y => (deriv w y) ^ 2 - (2 * C / z) * deriv w y + (C / z) ^ 2 := by ext y; ring
      rw [hexp] at hquad
      have hi1 : IntervalIntegrable (fun y => (deriv w y) ^ 2) volume 0 z :=
        (hdw_cont.pow 2).intervalIntegrable 0 z
      have hi2 : IntervalIntegrable (fun y => (2 * C / z) * deriv w y) volume 0 z :=
        (hdw_cont.const_mul _).intervalIntegrable 0 z
      have hi3 : IntervalIntegrable (fun _ : ℝ => (C / z) ^ 2) volume 0 z :=
        continuous_const.intervalIntegrable 0 z
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hquad
      have hzne : z ≠ 0 := ne_of_gt hz_pos
      have hsimpl : A - 2 * C / z * C + z * (C / z) ^ 2 = (z * A - C ^ 2) / z := by
        field_simp [hzne]; ring
      rw [hsimpl, div_nonneg_iff] at hquad
      rcases hquad with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hmono : (∫ y in (0 : ℝ)..z, (deriv w y) ^ 2) ≤ ∫ y in (0 : ℝ)..1, (deriv w y) ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (u := fun y => (deriv w y) ^ 2) (by fun_prop) (μ := volume) 0 z)
      (Continuous.intervalIntegrable (u := fun y => (deriv w y) ^ 2) (by fun_prop) (μ := volume) z 1)
    have htail : 0 ≤ ∫ y in z..1, (deriv w y) ^ 2 :=
      intervalIntegral.integral_nonneg hz.2 fun _ _ => sq_nonneg _
    linarith
  rw [hftc]
  exact le_trans hcs (mul_le_mul_of_nonneg_left hmono hz.1)

private lemma rigidBottom_wall_ineq (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w)
    (hw0 : w 0 = 0) (hdw0 : deriv w 0 = 0) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (w z) ^ 2 ≤ (z ^ 3 / 3) * ∫ y in (0 : ℝ)..1, (deriv (deriv w) y) ^ 2 := by
  intro z hz
  have hdw_cd : ContDiff ℝ 1 (deriv w) :=
    (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hw |>.2.2
  have hdw_cont : Continuous (deriv w) := hdw_cd.continuous
  have hd2w_cont : Continuous (deriv (deriv w)) := hdw_cd.continuous_deriv le_rfl
  have hdw_diff : ∀ y, HasDerivAt (deriv w) (deriv (deriv w) y) y := fun y =>
    (hdw_cd.differentiable (by norm_num) y).hasDerivAt
  have hrep : w z = ∫ y in (0 : ℝ)..z, (z - y) * deriv (deriv w) y := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := z)
      (u := fun y => z - y) (u' := fun _ => (-1 : ℝ))
      (v := deriv w) (v' := deriv (deriv w))
      (fun y _ => ((hasDerivAt_const y z).sub (hasDerivAt_id y)).congr_deriv (by ring))
      (fun y _ => hdw_diff y)
      (continuous_const.intervalIntegrable 0 z)
      (hd2w_cont.intervalIntegrable 0 z)
    rw [sub_self, zero_mul, hdw0, mul_zero, sub_zero, zero_sub] at hibp
    have hneg : -(∫ y in (0 : ℝ)..z, (-1 : ℝ) * deriv w y) = ∫ y in (0 : ℝ)..z, deriv w y := by
      simp only [neg_one_mul, intervalIntegral.integral_neg, neg_neg]
    rw [hneg] at hibp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => (hw.differentiable (by norm_num) y).hasDerivAt) (hdw_cont.intervalIntegrable 0 z)
    rw [hw0, sub_zero] at hftc
    rw [hibp, hftc]
  have hker_sq : (∫ y in (0 : ℝ)..z, (z - y) ^ 2) = z ^ 3 / 3 := by
    have hF : ∀ y ∈ Set.uIcc (0 : ℝ) z, HasDerivAt (fun x : ℝ => -(z - x) ^ 3 / 3) ((z - y) ^ 2) y := by
      intro y _
      have h0 := (hasDerivAt_const y z).sub (hasDerivAt_id y)
      have h1 := ((h0.pow 3).neg).div_const 3
      exact h1.congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 z)]
    ring
  have hcs : (∫ y in (0 : ℝ)..z, (z - y) * deriv (deriv w) y) ^ 2 ≤
      (z ^ 3 / 3) * ∫ y in (0 : ℝ)..z, (deriv (deriv w) y) ^ 2 := by
    rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
    · simp
    · set A := ∫ y in (0 : ℝ)..z, (deriv (deriv w) y) ^ 2
      set B := z ^ 3 / 3
      set C := ∫ y in (0 : ℝ)..z, (z - y) * deriv (deriv w) y
      have hB_pos : 0 < B := by dsimp only [B]; positivity
      have hquad : 0 ≤ ∫ y in (0 : ℝ)..z, (deriv (deriv w) y - (C / B) * (z - y)) ^ 2 :=
        intervalIntegral.integral_nonneg hz.1 fun _ _ => sq_nonneg _
      have hexp : (fun y => (deriv (deriv w) y - (C / B) * (z - y)) ^ 2) =
          fun y => (deriv (deriv w) y) ^ 2 - (2 * C / B) * ((z - y) * deriv (deriv w) y) +
            (C / B) ^ 2 * (z - y) ^ 2 := by ext y; ring
      rw [hexp] at hquad
      have hi1 : IntervalIntegrable (fun y => (deriv (deriv w) y) ^ 2) volume 0 z :=
        (hd2w_cont.pow 2).intervalIntegrable 0 z
      have hi2 : IntervalIntegrable (fun y => (2 * C / B) * ((z - y) * deriv (deriv w) y)) volume 0 z :=
        (((continuous_const.sub continuous_id).mul hd2w_cont).const_mul _).intervalIntegrable 0 z
      have hi3 : IntervalIntegrable (fun y => (C / B) ^ 2 * (z - y) ^ 2) volume 0 z :=
        (((continuous_const.sub continuous_id).pow 2).const_mul _).intervalIntegrable 0 z
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hker_sq] at hquad
      have hBne : B ≠ 0 := ne_of_gt hB_pos
      have hsimpl : A - 2 * C / B * C + (C / B) ^ 2 * B = (B * A - C ^ 2) / B := by
        field_simp [hBne]; ring
      rw [hsimpl, div_nonneg_iff] at hquad
      rcases hquad with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hmono : (∫ y in (0 : ℝ)..z, (deriv (deriv w) y) ^ 2) ≤
      ∫ y in (0 : ℝ)..1, (deriv (deriv w) y) ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (u := fun y => (deriv (deriv w) y) ^ 2) (by fun_prop) (μ := volume) 0 z)
      (Continuous.intervalIntegrable (u := fun y => (deriv (deriv w) y) ^ 2) (by fun_prop) (μ := volume) z 1)
    have htail : 0 ≤ ∫ y in z..1, (deriv (deriv w) y) ^ 2 :=
      intervalIntegral.integral_nonneg hz.2 fun _ _ => sq_nonneg _
    linarith
  rw [hrep]
  exact le_trans hcs (mul_le_mul_of_nonneg_left hmono (div_nonneg (pow_nonneg hz.1 3) (by norm_num)))

private lemma rigidBottom_coeff_le (ih : IHConfig) (R E H : ℝ)
    (hR : 0 < R) (_hE0 : 0 ≤ E) (hE : E ≤ globalE0 R) (hH0 : 0 ≤ H) (hH : H ≤ globalH0 ih) :
    Real.sqrt (R * Real.sqrt (E * H) / 3) ≤ velCoeff .rigidBottom ih R := by
  unfold velCoeff
  have hE0_nn : 0 ≤ globalE0 R := by unfold globalE0; positivity
  have hH0_nn : 0 ≤ globalH0 ih := by
    unfold globalH0
    have : (0 : ℝ) < (ihMass ih : ℝ) := by cases ih <;> simp [ihMass]
    positivity
  have hEH : E * H ≤ globalE0 R * globalH0 ih := mul_le_mul hE hH hH0 hE0_nn
  have hsqrt_le : Real.sqrt (E * H) ≤ Real.sqrt (globalE0 R * globalH0 ih) :=
    Real.sqrt_le_sqrt hEH
  have h1 : Real.sqrt (R * Real.sqrt (E * H) / 3) ≤
      Real.sqrt (R * Real.sqrt (globalE0 R * globalH0 ih) / 3) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hR.le) (by norm_num))
  refine le_trans h1 ?_
  have hprod_nn : 0 ≤ R * Real.sqrt (globalE0 R * globalH0 ih) :=
    mul_nonneg hR.le (Real.sqrt_nonneg _)
  rw [Real.sqrt_div hprod_nn, Real.sqrt_mul hR.le, Real.sqrt_eq_rpow R,
    Real.sqrt_eq_rpow (Real.sqrt _), Real.sqrt_eq_rpow (globalE0 R * globalH0 ih),
    ← Real.rpow_mul (mul_nonneg hE0_nn hH0_nn)]
  norm_num

/-! ## 2. Lemma 3.1: Half-Line Green Function, Peak, and Orthogonality Helpers -/

private lemma sfHalfLineGreen_props (k lam : ℝ) (hk : 0 < k) (hlam : 0 < lam) :
    let ω : ℝ := Real.sqrt (k ^ 2 + lam ^ 2)
    sfHalfLineGreen k lam 0 = 0 ∧
    (∀ y, -deriv (deriv (sfHalfLineGreen k lam)) y + ω ^ 2 * sfHalfLineGreen k lam y =
      Real.exp (-k * y)) ∧
    (∫ y in Set.Ioi (0 : ℝ), Real.exp (-k * y) * sfHalfLineGreen k lam y) =
      1 / (2 * k * (k + ω) ^ 2) := by
  intro ω
  have hω_sq : ω ^ 2 = k ^ 2 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hd1 : ∀ y, HasDerivAt (sfHalfLineGreen k lam)
      ((-k * Real.exp (-k * y) - (-ω * Real.exp (-ω * y))) / lam ^ 2) y := by
    intro y
    unfold sfHalfLineGreen
    have he1 := ((hasDerivAt_id y).const_mul (-k)).exp
    have he2 := ((hasDerivAt_id y).const_mul (-ω)).exp
    exact ((he1.sub he2).div_const (lam ^ 2)).congr_deriv (by simp; ring)
  have hd1_eq : deriv (sfHalfLineGreen k lam) =
      fun y => (-k * Real.exp (-k * y) + ω * Real.exp (-ω * y)) / lam ^ 2 := by
    ext y; rw [(hd1 y).deriv]; ring
  have hd2 : ∀ y, HasDerivAt (deriv (sfHalfLineGreen k lam))
      ((k ^ 2 * Real.exp (-k * y) - ω ^ 2 * Real.exp (-ω * y)) / lam ^ 2) y := by
    intro y
    rw [hd1_eq]
    have he1 := (((hasDerivAt_id y).const_mul (-k)).exp).const_mul (-k)
    have he2 := (((hasDerivAt_id y).const_mul (-ω)).exp).const_mul ω
    exact ((he1.add he2).div_const (lam ^ 2)).congr_deriv (by simp; ring)
  refine ⟨by simp [sfHalfLineGreen], ?_, ?_⟩
  · intro y
    rw [(hd2 y).deriv]
    unfold sfHalfLineGreen
    have hdiff : ω ^ 2 - k ^ 2 = lam ^ 2 := by linarith
    calc -((k ^ 2 * Real.exp (-k * y) - ω ^ 2 * Real.exp (-ω * y)) / lam ^ 2) +
            ω ^ 2 * ((Real.exp (-k * y) - Real.exp (-ω * y)) / lam ^ 2)
        = ((ω ^ 2 - k ^ 2) * Real.exp (-k * y)) / lam ^ 2 := by ring
      _ = (lam ^ 2 * Real.exp (-k * y)) / lam ^ 2 := by rw [hdiff]
      _ = Real.exp (-k * y) := mul_div_cancel_left₀ _ (pow_ne_zero 2 hlam_ne)
  · have hrew : (fun y : ℝ => Real.exp (-k * y) * sfHalfLineGreen k lam y) =
        fun y => (lam ^ 2)⁻¹ * (Real.exp (-(2 * k) * y) - Real.exp (-(k + ω) * y)) := by
      ext y; unfold sfHalfLineGreen
      have h1 : Real.exp (-k * y) * Real.exp (-k * y) = Real.exp (-(2 * k) * y) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-k * y) * Real.exp (-ω * y) = Real.exp (-(k + ω) * y) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-k * y) * ((Real.exp (-k * y) - Real.exp (-ω * y)) / lam ^ 2)
          = (lam ^ 2)⁻¹ * (Real.exp (-k * y) * Real.exp (-k * y) -
              Real.exp (-k * y) * Real.exp (-ω * y)) := by ring
        _ = (lam ^ 2)⁻¹ * (Real.exp (-(2 * k) * y) - Real.exp (-(k + ω) * y)) := by rw [h1, h2]
    rw [hrew, integral_const_mul]
    have hi1 : IntegrableOn (fun y : ℝ => Real.exp (-(2 * k) * y)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hi2 : IntegrableOn (fun y : ℝ => Real.exp (-(k + ω) * y)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    rw [integral_sub hi1 hi2, integral_exp_mul_Ioi (by linarith) 0,
      integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    have hne1 : 2 * k ≠ 0 := by positivity
    have hne2 : k + ω ≠ 0 := by positivity
    have hsub : -1 / -(2 * k) - -1 / -(k + ω) = (ω - k) / (2 * k * (k + ω)) := by
      field_simp [hne1, hne2]; ring
    rw [hsub]
    have hmul : (ω - k) * (k + ω) = lam ^ 2 := by nlinarith
    calc (lam ^ 2)⁻¹ * ((ω - k) / (2 * k * (k + ω)))
        = ((ω - k) * (k + ω)) / (lam ^ 2 * (2 * k * (k + ω) ^ 2)) := by
          field_simp [hlam_ne, hne1, hne2]
      _ = lam ^ 2 / (lam ^ 2 * (2 * k * (k + ω) ^ 2)) := by rw [hmul]
      _ = 1 / (2 * k * (k + ω) ^ 2) := by
          have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_ne
          field_simp [hl2]

private lemma sfTraceFactor_peak (k lam : ℝ) (hk : 0 < k) (hlam : 0 < lam) :
    sfTraceFactor k lam ≤ 1 / (6 * Real.sqrt 3 * lam) ∧
    sfTraceFactor (lam / Real.sqrt 3) lam = 1 / (6 * Real.sqrt 3 * lam) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · unfold sfTraceFactor
    set ω := Real.sqrt (k ^ 2 + lam ^ 2)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
    have hω_sq : ω ^ 2 = k ^ 2 + lam ^ 2 := Real.sq_sqrt (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hgoal : 3 * Real.sqrt 3 * lam * k ≤ (k + ω) ^ 2 := by
      have h1 : (k + ω) ^ 2 = 2 * k ^ 2 + lam ^ 2 + 2 * k * ω := by nlinarith [hω_sq]
      rw [h1]
      by_cases hneg : 3 * Real.sqrt 3 * lam * k ≤ 2 * k ^ 2 + lam ^ 2
      · linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hk) hω_pos]
      · push Not at hneg
        have h4 : 0 ≤ 4 * Real.sqrt 3 * k - lam := by
          nlinarith [sq_nonneg k, hs3_sq]
        have hfact : (2 * k * ω) ^ 2 - (3 * Real.sqrt 3 * lam * k - (2 * k ^ 2 + lam ^ 2)) ^ 2 =
            (Real.sqrt 3 * k - lam) ^ 2 * (4 * Real.sqrt 3 * k - lam) * lam := by
          have h2 : (2 * k * ω) ^ 2 = 4 * k ^ 2 * (k ^ 2 + lam ^ 2) := by
            calc (2 * k * ω) ^ 2 = 4 * k ^ 2 * ω ^ 2 := by ring
              _ = 4 * k ^ 2 * (k ^ 2 + lam ^ 2) := by rw [hω_sq]
          have hs3_cube : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
            rw [pow_succ, hs3_sq]
          rw [h2]
          ring_nf
          rw [hs3_cube, hs3_sq]
          ring
        have hsq_ge : (3 * Real.sqrt 3 * lam * k - (2 * k ^ 2 + lam ^ 2)) ^ 2 ≤ (2 * k * ω) ^ 2 := by
          have : 0 ≤ (Real.sqrt 3 * k - lam) ^ 2 * (4 * Real.sqrt 3 * k - lam) * lam :=
            mul_nonneg (mul_nonneg (sq_nonneg _) h4) hlam.le
          linarith
        have hlin : 3 * Real.sqrt 3 * lam * k - (2 * k ^ 2 + lam ^ 2) ≤ 2 * k * ω := by
          nlinarith [mul_pos hk hω_pos]
        linarith
    linarith
  · unfold sfTraceFactor
    have hω_eq : Real.sqrt ((lam / Real.sqrt 3) ^ 2 + lam ^ 2) = 2 * lam / Real.sqrt 3 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
      field_simp [hs3_ne]
      nlinarith [hs3_sq]
    rw [hω_eq]
    have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    field_simp [hs3_ne, hlam_ne]
    nlinarith [hs3_sq]

private lemma integral_cos_int_mul_pi (m : ℤ) (hm : m ≠ 0) :
    (∫ y in (0 : ℝ)..1, Real.cos (((m : ℝ) * Real.pi) * y)) = 0 := by
  set γ : ℝ := (m : ℝ) * Real.pi
  have hγ_ne : γ ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) (ne_of_gt Real.pi_pos)
  have hF : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => Real.sin (γ * x) / γ) (Real.cos (γ * y)) y := by
    intro y _
    have h := ((Real.hasDerivAt_sin (γ * y)).comp y ((hasDerivAt_id y).const_mul γ)).div_const γ
    exact h.congr_deriv (by simp; field_simp [hγ_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hsin1 : Real.sin (γ * 1) = 0 := by
    rw [mul_one]; exact Real.sin_int_mul_pi m
  rw [hsin1, mul_zero, Real.sin_zero]; ring

private lemma sin_basis_orth (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (∫ y in (0 : ℝ)..1, (Real.sqrt 2 * Real.sin ((i : ℝ) * Real.pi * y)) *
      (Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * y))) = if i = j then 1 else 0 := by
  have hrew : (fun y : ℝ => (Real.sqrt 2 * Real.sin ((i : ℝ) * Real.pi * y)) *
      (Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * y))) =
      fun y => Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * y) -
        Real.cos ((((i : ℤ) + (j : ℤ) : ℤ) : ℝ) * Real.pi * y) := by
    ext y
    have h1 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2 := Real.cos_sub ((i : ℝ) * Real.pi * y) ((j : ℝ) * Real.pi * y)
    have h3 := Real.cos_add ((i : ℝ) * Real.pi * y) ((j : ℝ) * Real.pi * y)
    have ha : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * y = (i : ℝ) * Real.pi * y - (j : ℝ) * Real.pi * y := by
      push_cast; ring
    have hb : (((i : ℤ) + (j : ℤ) : ℤ) : ℝ) * Real.pi * y = (i : ℝ) * Real.pi * y + (j : ℝ) * Real.pi * y := by
      push_cast; ring
    rw [ha, hb, h2, h3]
    calc Real.sqrt 2 * Real.sin (↑i * Real.pi * y) * (Real.sqrt 2 * Real.sin (↑j * Real.pi * y))
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (↑i * Real.pi * y) * Real.sin (↑j * Real.pi * y)) := by ring
      _ = 2 * (Real.sin (↑i * Real.pi * y) * Real.sin (↑j * Real.pi * y)) := by rw [h1]
      _ = _ := by ring
  rw [hrew, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_cos_int_mul_pi ((i : ℤ) + (j : ℤ)) (by omega), sub_zero]
  split_ifs with hij
  · subst hij; simp
  · exact integral_cos_int_mul_pi ((i : ℤ) - (j : ℤ)) (by omega)

private lemma cos_basis_orth (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (∫ y in (0 : ℝ)..1, (Real.sqrt 2 * Real.cos ((i : ℝ) * Real.pi * y)) *
      (Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * y))) = if i = j then 1 else 0 := by
  have hrew : (fun y : ℝ => (Real.sqrt 2 * Real.cos ((i : ℝ) * Real.pi * y)) *
      (Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * y))) =
      fun y => Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * y) +
        Real.cos ((((i : ℤ) + (j : ℤ) : ℤ) : ℝ) * Real.pi * y) := by
    ext y
    have h1 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2 := Real.cos_sub ((i : ℝ) * Real.pi * y) ((j : ℝ) * Real.pi * y)
    have h3 := Real.cos_add ((i : ℝ) * Real.pi * y) ((j : ℝ) * Real.pi * y)
    have ha : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi * y = (i : ℝ) * Real.pi * y - (j : ℝ) * Real.pi * y := by
      push_cast; ring
    have hb : (((i : ℤ) + (j : ℤ) : ℤ) : ℝ) * Real.pi * y = (i : ℝ) * Real.pi * y + (j : ℝ) * Real.pi * y := by
      push_cast; ring
    rw [ha, hb, h2, h3]
    calc Real.sqrt 2 * Real.cos (↑i * Real.pi * y) * (Real.sqrt 2 * Real.cos (↑j * Real.pi * y))
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.cos (↑i * Real.pi * y) * Real.cos (↑j * Real.pi * y)) := by ring
      _ = 2 * (Real.cos (↑i * Real.pi * y) * Real.cos (↑j * Real.pi * y)) := by rw [h1]
      _ = _ := by ring
  rw [hrew, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_cos_int_mul_pi ((i : ℤ) + (j : ℤ)) (by omega), add_zero]
  split_ifs with hij
  · subst hij; simp
  · exact integral_cos_int_mul_pi ((i : ℤ) - (j : ℤ)) (by omega)

private noncomputable def sinhKernel (a y : ℝ) : ℝ :=
  Real.sinh (a * (1 - y)) / Real.sinh a

private lemma sinhKernel_props {a : ℝ} (ha : 0 < a) :
    sinhKernel a 0 = 1 ∧ sinhKernel a 1 = 0 ∧
    (∀ y, HasDerivAt (sinhKernel a) (-a * Real.cosh (a * (1 - y)) / Real.sinh a) y) ∧
    (∀ y, HasDerivAt (fun x => -a * Real.cosh (a * (1 - x)) / Real.sinh a) (a ^ 2 * sinhKernel a y) y) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ sinhKernel a y ∧ sinhKernel a y ≤ Real.exp (-a * y)) := by
  have hsh_pos : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsh_ne : Real.sinh a ≠ 0 := ne_of_gt hsh_pos
  refine ⟨by simp [sinhKernel, div_self hsh_ne], by simp [sinhKernel], ?_, ?_, ?_⟩
  · intro y
    unfold sinhKernel
    have h1 := ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).const_mul a
    have h2 := ((Real.hasDerivAt_sinh (a * (1 - y))).comp y h1).div_const (Real.sinh a)
    exact h2.congr_deriv (by ring)
  · intro y
    have h1 := ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).const_mul a
    have h2 := (((Real.hasDerivAt_cosh (a * (1 - y))).comp y h1).const_mul (-a)).div_const (Real.sinh a)
    exact h2.congr_deriv (by unfold sinhKernel; ring)
  · intro y hy
    unfold sinhKernel
    have hnn : 0 ≤ Real.sinh (a * (1 - y)) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le (sub_nonneg.mpr hy.2))
    refine ⟨div_nonneg hnn hsh_pos.le, ?_⟩
    rw [div_le_iff₀ hsh_pos, Real.sinh_eq, Real.sinh_eq]
    have h1 : Real.exp (-a * y) * Real.exp a = Real.exp (a * (1 - y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-a * y) * Real.exp (-a) = Real.exp (-a * (1 + y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-a * (1 + y)) ≤ Real.exp (-(a * (1 - y))) :=
      Real.exp_le_exp.mpr (by nlinarith [hy.1])
    linarith [show Real.exp (-a * y) * ((Real.exp a - Real.exp (-a)) / 2) =
      (Real.exp (-a * y) * Real.exp a - Real.exp (-a * y) * Real.exp (-a)) / 2 by ring]

private lemma sinhKernel_sin_coeff {k : ℝ} (hk : 0 < k) (j : ℕ) (hj : 1 ≤ j) :
    (∫ y in (0 : ℝ)..1, sinhKernel k y * Real.sin ((j : ℝ) * Real.pi * y)) =
      (j : ℝ) * Real.pi / (k ^ 2 + ((j : ℝ) * Real.pi) ^ 2) := by
  set α : ℝ := (j : ℝ) * Real.pi
  have hα_pos : 0 < α := mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hsin0 : Real.sin (α * 0) = 0 := by simp
  have hsin1 : Real.sin (α * 1) = 0 := by rw [mul_one]; exact Real.sin_nat_mul_pi j
  have hcos0 : Real.cos (α * 0) = 1 := by simp
  have hg := sinhKernel_props hk
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 1)
    (u := sinhKernel k) (u' := fun y => -k * Real.cosh (k * (1 - y)) / Real.sinh k)
    (v := fun y => -Real.cos (α * y) / α) (v' := fun y => Real.sin (α * y))
    (fun y _ => hg.2.2.1 y)
    (fun y _ => (((Real.hasDerivAt_cos (α * y)).comp y ((hasDerivAt_id y).const_mul α)).neg.div_const α).congr_deriv
      (by simp; field_simp [hα_ne]))
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hg.2.1, hg.1, zero_mul, one_mul, hcos0, zero_sub, neg_div, neg_neg] at hibp1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 1)
    (u := fun y => -k * Real.cosh (k * (1 - y)) / Real.sinh k) (u' := fun y => k ^ 2 * sinhKernel k y)
    (v := fun y => -Real.sin (α * y) / α ^ 2) (v' := fun y => -Real.cos (α * y) / α)
    (fun y _ => hg.2.2.2.1 y)
    (fun y _ => (((Real.hasDerivAt_sin (α * y)).comp y ((hasDerivAt_id y).const_mul α)).neg.div_const (α ^ 2)).congr_deriv
      (by simp; field_simp [hα_ne]))
    (Continuous.intervalIntegrable (by unfold sinhKernel; fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hsin1, hsin0] at hibp2
  simp only [neg_zero, zero_div, mul_zero, sub_self, zero_sub] at hibp2
  have hneg2 : -(∫ y in (0 : ℝ)..1, (k ^ 2 * sinhKernel k y) * (-Real.sin (α * y) / α ^ 2)) =
      (k ^ 2 / α ^ 2) * ∫ y in (0 : ℝ)..1, sinhKernel k y * Real.sin (α * y) := by
    have hfun : (fun y => (k ^ 2 * sinhKernel k y) * (-Real.sin (α * y) / α ^ 2)) =
        fun y => -((k ^ 2 / α ^ 2) * (sinhKernel k y * Real.sin (α * y))) := by ext y; ring
    rw [hfun, intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_const_mul]
  rw [hneg2] at hibp2
  rw [hibp2] at hibp1
  have hden_ne : k ^ 2 + α ^ 2 ≠ 0 := by positivity
  have hsol : (1 + k ^ 2 / α ^ 2) * ∫ y in (0 : ℝ)..1, sinhKernel k y * Real.sin (α * y) = 1 / α := by
    linarith
  have h1 : 1 + k ^ 2 / α ^ 2 = (k ^ 2 + α ^ 2) / α ^ 2 := by field_simp [hα_ne]; ring
  rw [h1] at hsol
  have := congrArg (fun x => x * (α ^ 2 / (k ^ 2 + α ^ 2))) hsol
  have hL : (k ^ 2 + α ^ 2) / α ^ 2 * (∫ y in (0 : ℝ)..1, sinhKernel k y * Real.sin (α * y)) *
      (α ^ 2 / (k ^ 2 + α ^ 2)) = ∫ y in (0 : ℝ)..1, sinhKernel k y * Real.sin (α * y) := by
    field_simp [hα_ne, hden_ne]
  have hR : 1 / α * (α ^ 2 / (k ^ 2 + α ^ 2)) = α / (k ^ 2 + α ^ 2) := by
    field_simp [hα_ne, hden_ne]
  rw [hL, hR] at this
  exact this

/-- Exact finite-mode Lemma 3.1 inequality via smooth `ψ = (g_k - g_ω)/λ² ≤ φ₁` on `[0, 1]`. -/
private lemma sf_trace_spectral_ineq (k lam : ℝ) (hk : 0 < k) (hlam : 0 < lam)
    (N : ℕ) (η : ℕ → ℂ) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let r : ℝ := min z (1 - z)
    let wHat : ℂ := ∑ j ∈ Finset.Icc 1 N,
      (-(Complex.I * (k : ℂ)) * η j / (((k ^ 2 + ((j : ℝ) * Real.pi) ^ 2 : ℝ)) : ℂ)) *
        ((Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * z) : ℝ) : ℂ)
    ‖wHat‖ ^ 2 ≤
      r ^ 2 * sfTraceFactor k lam *
        ∑ j ∈ Finset.Icc 1 N, (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2) * ‖η j‖ ^ 2 := by
  intro r wHat
  set ω : ℝ := Real.sqrt (k ^ 2 + lam ^ 2)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hω_sq : ω ^ 2 = k ^ 2 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hr_nn : 0 ≤ r := le_min hz.1 (sub_nonneg.mpr hz.2)
  have hsin_le : ∀ j : ℕ, |Real.sin ((j : ℝ) * Real.pi * z)| ≤ (j : ℝ) * Real.pi * r := by
    intro j
    have h1 : |Real.sin ((j : ℝ) * Real.pi * z)| ≤ (j : ℝ) * Real.pi * z := by
      calc |Real.sin ((j : ℝ) * Real.pi * z)| ≤ |(j : ℝ) * Real.pi * z| := Real.abs_sin_le_abs
        _ = (j : ℝ) * Real.pi * z :=
            abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) hz.1)
    have h2 : |Real.sin ((j : ℝ) * Real.pi * z)| ≤ (j : ℝ) * Real.pi * (1 - z) := by
      have hsym : |Real.sin ((j : ℝ) * Real.pi * (1 - z))| = |Real.sin ((j : ℝ) * Real.pi * z)| := by
        have heq : (j : ℝ) * Real.pi * (1 - z) = (j : ℝ) * Real.pi - (j : ℝ) * Real.pi * z := by ring
        rw [heq, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, abs_neg,
          Real.cos_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [← hsym]
      calc |Real.sin ((j : ℝ) * Real.pi * (1 - z))| ≤ |(j : ℝ) * Real.pi * (1 - z)| := Real.abs_sin_le_abs
        _ = (j : ℝ) * Real.pi * (1 - z) :=
            abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (sub_nonneg.mpr hz.2))
    rcases le_total z (1 - z) with hle | hge
    · dsimp only [r]; rw [min_eq_left hle]; exact h1
    · dsimp only [r]; rw [min_eq_right hge]; exact h2
  set S_N : ℝ := ∑ j ∈ Finset.Icc 1 N,
    2 * ((j : ℝ) * Real.pi) ^ 2 /
      ((k ^ 2 + ((j : ℝ) * Real.pi) ^ 2) ^ 2 * (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2))
  have hcs_w : ‖wHat‖ ^ 2 ≤ (r ^ 2 * k ^ 2 * S_N) *
      ∑ j ∈ Finset.Icc 1 N, (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2) * ‖η j‖ ^ 2 := by
    let a : ℕ → ℝ := fun j =>
      (k * Real.sqrt 2 * |Real.sin ((j : ℝ) * Real.pi * z)|) /
        ((k ^ 2 + ((j : ℝ) * Real.pi) ^ 2) * Real.sqrt (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2))
    let b : ℕ → ℝ := fun j =>
      Real.sqrt (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2) * ‖η j‖
    have hnorm_le : ‖wHat‖ ≤ ∑ j ∈ Finset.Icc 1 N, a j * b j := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
      have hden1 : 0 < k ^ 2 + ((j : ℝ) * Real.pi) ^ 2 := by positivity
      have hden2 : 0 < ((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2 := by positivity
      have hsq_ne : Real.sqrt (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hden2)
      rw [norm_mul, norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hk, abs_of_pos hden1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      dsimp only [a, b]
      field_simp [hsq_ne]; exact le_rfl
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N) a b
    have hsum_a : ∑ j ∈ Finset.Icc 1 N, (a j) ^ 2 ≤ r ^ 2 * k ^ 2 * S_N := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hden2 : 0 < ((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2 := by positivity
      dsimp only [a]
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt hden2.le]
      have hsin2 : |Real.sin ((j : ℝ) * Real.pi * z)| ^ 2 ≤ r ^ 2 * ((j : ℝ) * Real.pi) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hsin_le j) 2
        linarith [show ((j : ℝ) * Real.pi * r) ^ 2 = r ^ 2 * ((j : ℝ) * Real.pi) ^ 2 by ring]
      calc k ^ 2 * 2 * |Real.sin ((j : ℝ) * Real.pi * z)| ^ 2 /
              ((k ^ 2 + ((j : ℝ) * Real.pi) ^ 2) ^ 2 * (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2))
          ≤ k ^ 2 * 2 * (r ^ 2 * ((j : ℝ) * Real.pi) ^ 2) /
              ((k ^ 2 + ((j : ℝ) * Real.pi) ^ 2) ^ 2 * (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2)) := by
            gcongr
        _ = r ^ 2 * k ^ 2 * (2 * ((j : ℝ) * Real.pi) ^ 2 /
              ((k ^ 2 + ((j : ℝ) * Real.pi) ^ 2) ^ 2 * (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2))) := by
            ring
    have hsum_b : ∑ j ∈ Finset.Icc 1 N, (b j) ^ 2 =
        ∑ j ∈ Finset.Icc 1 N, (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2) * ‖η j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hnorm_sq : ‖wHat‖ ^ 2 ≤ (∑ j ∈ Finset.Icc 1 N, a j * b j) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    calc ‖wHat‖ ^ 2 ≤ (∑ j ∈ Finset.Icc 1 N, a j * b j) ^ 2 := hnorm_sq
      _ ≤ (∑ j ∈ Finset.Icc 1 N, (a j) ^ 2) * ∑ j ∈ Finset.Icc 1 N, (b j) ^ 2 := hcs
      _ ≤ (r ^ 2 * k ^ 2 * S_N) *
            ∑ j ∈ Finset.Icc 1 N, (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2) * ‖η j‖ ^ 2 := by
          rw [hsum_b]
          exact mul_le_mul_of_nonneg_right hsum_a (Finset.sum_nonneg fun _ _ => by positivity)
  have hS_bound : S_N ≤ 1 / (2 * k * (k + ω) ^ 2) := by
    have hgk := sinhKernel_props hk
    have hgω := sinhKernel_props hω_pos
    let ψ : ℝ → ℝ := fun y => (sinhKernel k y - sinhKernel ω y) / lam ^ 2
    let ψp : ℝ → ℝ := fun y =>
      ((-k * Real.cosh (k * (1 - y)) / Real.sinh k) -
       (-ω * Real.cosh (ω * (1 - y)) / Real.sinh ω)) / lam ^ 2
    have hψ_d1 : ∀ y, HasDerivAt ψ (ψp y) y := fun y =>
      ((hgk.2.2.1 y).sub (hgω.2.2.1 y)).div_const (lam ^ 2)
    have hψ_d2 : ∀ y, HasDerivAt ψp (ω ^ 2 * ψ y - sinhKernel k y) y := by
      intro y
      have h1 := ((hgk.2.2.2.1 y).sub (hgω.2.2.2.1 y)).div_const (lam ^ 2)
      refine h1.congr_deriv ?_
      dsimp only [ψ]
      have hdiff : ω ^ 2 - k ^ 2 = lam ^ 2 := by linarith
      have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hlam)
      field_simp [hl2]
      rw [← hdiff]; ring
    have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; rw [hgk.1, hgω.1, sub_self, zero_div]
    have hψ1 : ψ 1 = 0 := by dsimp only [ψ]; rw [hgk.2.1, hgω.2.1, sub_self, zero_div]
    let c : ℕ → ℝ := fun j =>
      (Real.sqrt 2 * (j : ℝ) * Real.pi) /
        ((k ^ 2 + ((j : ℝ) * Real.pi) ^ 2) * (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2))
    let u : ℝ → ℝ := fun y => ∑ j ∈ Finset.Icc 1 N, c j * (Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * y))
    let up : ℝ → ℝ := fun y =>
      ∑ j ∈ Finset.Icc 1 N, c j * (Real.sqrt 2 * ((j : ℝ) * Real.pi) * Real.cos ((j : ℝ) * Real.pi * y))
    have hu_d : ∀ y, HasDerivAt u (up y) y := by
      intro y
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h1 := ((Real.hasDerivAt_sin ((j : ℝ) * Real.pi * y)).comp y
        ((hasDerivAt_id y).const_mul ((j : ℝ) * Real.pi))).const_mul (Real.sqrt 2)
      exact (h1.const_mul (c j)).congr_deriv (by ring)
    have hu0 : u 0 = 0 := by simp [u]
    have hu1 : u 1 = 0 := by
      dsimp only [u]; refine Finset.sum_eq_zero fun j _ => by simp [Real.sin_nat_mul_pi]
    have hpair : (∫ y in (0 : ℝ)..1, sinhKernel k y * u y) = S_N := by
      have hfun : (fun y => sinhKernel k y * u y) =
          fun y => ∑ j ∈ Finset.Icc 1 N, (c j * Real.sqrt 2) * (sinhKernel k y * Real.sin ((j : ℝ) * Real.pi * y)) := by
        ext y; dsimp only [u]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfun, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [intervalIntegral.integral_const_mul, sinhKernel_sin_coeff hk j (Finset.mem_Icc.mp hj).1]
        dsimp only [c]
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hd1 : k ^ 2 + ((j : ℝ) * Real.pi) ^ 2 ≠ 0 := by positivity
        have hd2 : ((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2 ≠ 0 := by positivity
        calc Real.sqrt 2 * ↑j * Real.pi / ((k ^ 2 + (↑j * Real.pi) ^ 2) * ((↑j * Real.pi) ^ 2 + k ^ 2 + lam ^ 2)) *
              Real.sqrt 2 * (↑j * Real.pi / (k ^ 2 + (↑j * Real.pi) ^ 2))
            = (Real.sqrt 2 * Real.sqrt 2) * (↑j * Real.pi) ^ 2 /
                ((k ^ 2 + (↑j * Real.pi) ^ 2) ^ 2 * ((↑j * Real.pi) ^ 2 + k ^ 2 + lam ^ 2)) := by
              field_simp [hd1, hd2]
          _ = 2 * (↑j * Real.pi) ^ 2 /
                ((k ^ 2 + (↑j * Real.pi) ^ 2) ^ 2 * ((↑j * Real.pi) ^ 2 + k ^ 2 + lam ^ 2)) := by rw [hs2]
      · intro j _; exact Continuous.intervalIntegrable (by unfold sinhKernel; fun_prop) 0 1
    have hu_sq : (∫ y in (0 : ℝ)..1, (u y) ^ 2) = ∑ j ∈ Finset.Icc 1 N, (c j) ^ 2 := by
      have hfun : (fun y => (u y) ^ 2) = fun y => ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
          (c i * c j) * ((Real.sqrt 2 * Real.sin ((i : ℝ) * Real.pi * y)) *
            (Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * y))) := by
        ext y; dsimp only [u]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfun, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [intervalIntegral.integral_finsetSum]
        · rw [Finset.sum_eq_single i]
          · rw [intervalIntegral.integral_const_mul,
              sin_basis_orth i i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).1, ite_eq_left rfl, mul_one, sq]
          · intro j hj hji
            rw [intervalIntegral.integral_const_mul,
              sin_basis_orth i j (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1,
              ite_eq_right (Ne.symm hji), mul_zero]
          · intro hni; exact absurd hi hni
        · intro j _; exact Continuous.intervalIntegrable (by fun_prop) 0 1
      · intro i _; exact Continuous.intervalIntegrable (by fun_prop) 0 1
    have hup_sq : (∫ y in (0 : ℝ)..1, (up y) ^ 2) =
        ∑ j ∈ Finset.Icc 1 N, (c j * ((j : ℝ) * Real.pi)) ^ 2 := by
      have hfun : (fun y => (up y) ^ 2) = fun y => ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
          ((c i * ((i : ℝ) * Real.pi)) * (c j * ((j : ℝ) * Real.pi))) *
            ((Real.sqrt 2 * Real.cos ((i : ℝ) * Real.pi * y)) *
             (Real.sqrt 2 * Real.cos ((j : ℝ) * Real.pi * y))) := by
        ext y; dsimp only [up]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfun, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [intervalIntegral.integral_finsetSum]
        · rw [Finset.sum_eq_single i]
          · rw [intervalIntegral.integral_const_mul,
              cos_basis_orth i i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).1, ite_eq_left rfl, mul_one, sq]
          · intro j hj hji
            rw [intervalIntegral.integral_const_mul,
              cos_basis_orth i j (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1,
              ite_eq_right (Ne.symm hji), mul_zero]
          · intro hni; exact absurd hi hni
        · intro j _; exact Continuous.intervalIntegrable (by fun_prop) 0 1
      · intro i _; exact Continuous.intervalIntegrable (by fun_prop) 0 1
    have hu_energy : (∫ y in (0 : ℝ)..1, ((up y) ^ 2 + ω ^ 2 * (u y) ^ 2)) = S_N := by
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by dsimp only [up]; fun_prop) 0 1)
        (Continuous.intervalIntegrable (by dsimp only [u]; fun_prop) 0 1),
        intervalIntegral.integral_const_mul, hup_sq, hu_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [c]
      have hden1 : k ^ 2 + ((j : ℝ) * Real.pi) ^ 2 ≠ 0 := by positivity
      have hden2 : ((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2 ≠ 0 := by positivity
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 2 * ↑j * Real.pi / ((k ^ 2 + (↑j * Real.pi) ^ 2) * ((↑j * Real.pi) ^ 2 + k ^ 2 + lam ^ 2)) *
              (↑j * Real.pi)) ^ 2 +
            ω ^ 2 * (Real.sqrt 2 * ↑j * Real.pi / ((k ^ 2 + (↑j * Real.pi) ^ 2) * ((↑j * Real.pi) ^ 2 + k ^ 2 + lam ^ 2))) ^ 2
          = ((Real.sqrt 2) ^ 2 * (↑j * Real.pi) ^ 2 * ((↑j * Real.pi) ^ 2 + ω ^ 2)) /
              ((k ^ 2 + (↑j * Real.pi) ^ 2) ^ 2 * ((↑j * Real.pi) ^ 2 + k ^ 2 + lam ^ 2) ^ 2) := by
            field_simp [hden1, hden2]
        _ = (2 * (↑j * Real.pi) ^ 2 * ((↑j * Real.pi) ^ 2 + k ^ 2 + lam ^ 2)) /
              ((k ^ 2 + (↑j * Real.pi) ^ 2) ^ 2 * ((↑j * Real.pi) ^ 2 + k ^ 2 + lam ^ 2) ^ 2) := by
            rw [hs2, hω_sq]; ring
        _ = 2 * (↑j * Real.pi) ^ 2 /
              ((k ^ 2 + (↑j * Real.pi) ^ 2) ^ 2 * ((↑j * Real.pi) ^ 2 + k ^ 2 + lam ^ 2)) := by
            field_simp [hden2]
    have hψ_ibp : ∀ (v vp : ℝ → ℝ), (∀ y, HasDerivAt v (vp y) y) → Continuous vp →
        v 0 = 0 → v 1 = 0 →
        (∫ y in (0 : ℝ)..1, sinhKernel k y * v y) = ∫ y in (0 : ℝ)..1, (ψp y * vp y + ω ^ 2 * ψ y * v y) := by
      intro v vp hv hvp hv0 hv1
      have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun y => (hv y).continuousAt
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := (0 : ℝ)) (b := 1)
        (u := ψp) (u' := fun y => ω ^ 2 * ψ y - sinhKernel k y)
        (v := v) (v' := vp)
        (fun y _ => hψ_d2 y) (fun y _ => hv y)
        (Continuous.intervalIntegrable (by dsimp only [ψ]; unfold sinhKernel; fun_prop) 0 1)
        (hvp.intervalIntegrable 0 1)
      rw [hv1, hv0, mul_zero, mul_zero, sub_self, zero_sub] at hibp
      have hsplit : -(∫ y in (0 : ℝ)..1, (ω ^ 2 * ψ y - sinhKernel k y) * v y) =
          (∫ y in (0 : ℝ)..1, sinhKernel k y * v y) - ∫ y in (0 : ℝ)..1, ω ^ 2 * ψ y * v y := by
        have hfun : (fun y => (ω ^ 2 * ψ y - sinhKernel k y) * v y) =
            fun y => ω ^ 2 * ψ y * v y - sinhKernel k y * v y := by ext y; ring
        rw [hfun, intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by dsimp only [ψ]; unfold sinhKernel; fun_prop) 0 1)
          (Continuous.intervalIntegrable (by unfold sinhKernel; fun_prop) 0 1)]
        ring
      rw [hsplit] at hibp
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by dsimp only [ψp]; fun_prop) 0 1)
        (Continuous.intervalIntegrable (by dsimp only [ψ]; unfold sinhKernel; fun_prop) 0 1)]
      linarith
    have hpair_H1 := hψ_ibp u up hu_d (by dsimp only [up]; fun_prop) hu0 hu1
    have hψ_energy := hψ_ibp ψ ψp hψ_d1 (by dsimp only [ψp]; fun_prop) hψ0 hψ1
    have hS_le_ψ : S_N ≤ ∫ y in (0 : ℝ)..1, sinhKernel k y * ψ y := by
      have hnn : 0 ≤ ∫ y in (0 : ℝ)..1, ((ψp y - up y) ^ 2 + ω ^ 2 * (ψ y - u y) ^ 2) :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ => add_nonneg (sq_nonneg _) (by positivity)
      have hexp : (fun y => (ψp y - up y) ^ 2 + ω ^ 2 * (ψ y - u y) ^ 2) =
          fun y => (ψp y * ψp y + ω ^ 2 * ψ y * ψ y) -
            2 * (ψp y * up y + ω ^ 2 * ψ y * u y) + ((up y) ^ 2 + ω ^ 2 * (u y) ^ 2) := by
        ext y; ring
      have hi1 : IntervalIntegrable (fun y => ψp y * ψp y + ω ^ 2 * ψ y * ψ y) volume 0 1 :=
        Continuous.intervalIntegrable (by dsimp only [ψp, ψ]; unfold sinhKernel; fun_prop) 0 1
      have hi2 : IntervalIntegrable (fun y => 2 * (ψp y * up y + ω ^ 2 * ψ y * u y)) volume 0 1 :=
        Continuous.intervalIntegrable (by dsimp only [ψp, up, ψ, u]; unfold sinhKernel; fun_prop) 0 1
      have hi3 : IntervalIntegrable (fun y => (up y) ^ 2 + ω ^ 2 * (u y) ^ 2) volume 0 1 :=
        Continuous.intervalIntegrable (by dsimp only [up, u]; fun_prop) 0 1
      rw [hexp, intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, ← hψ_energy, ← hpair_H1, hpair, hu_energy] at hnn
      linarith
    have hψ_le_φ : ∀ y ∈ Set.Icc (0 : ℝ) 1, ψ y ≤ sfHalfLineGreen k lam y := by
      let h : ℝ → ℝ := fun y => sfHalfLineGreen k lam y - ψ y
      have hh_cont : Continuous h := by dsimp only [h, sfHalfLineGreen, ψ]; unfold sinhKernel; fun_prop
      obtain ⟨y0, hy0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hh_cont.continuousOn
      intro y hy
      suffices h0 : 0 ≤ h y0 by
        have hle : h y0 ≤ h y := hmin hy
        dsimp only [h] at hle
        linarith
      by_cases hb0 : y0 = 0
      · subst hb0; dsimp only [h]; rw [(sfHalfLineGreen_props k lam hk hlam).1, hψ0, sub_self]
      by_cases hb1 : y0 = 1
      · subst hb1; dsimp only [h]; rw [hψ1, sub_zero]
        unfold sfHalfLineGreen
        have hlt : k < ω := by
          have : k ^ 2 < ω ^ 2 := by linarith [hω_sq, sq_pos_of_pos hlam]
          nlinarith [hk, hω_pos]
        exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (sq_nonneg _)
      · have hy0_Ioo : y0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hy0.1 (Ne.symm hb0), lt_of_le_of_ne hy0.2 hb1⟩
        have hφ_d2 := (sfHalfLineGreen_props k lam hk hlam).2.1 y0
        have hφ_smooth : ContDiff ℝ 2 (sfHalfLineGreen k lam) := by unfold sfHalfLineGreen; fun_prop
        have hψ_smooth : ContDiff ℝ 2 ψ := by dsimp only [ψ]; unfold sinhKernel; fun_prop
        have hh_smooth : ContDiff ℝ 2 h := hφ_smooth.sub hψ_smooth
        have hh_d1_cd : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hh_smooth |>.2.2
        have hh_ode : -deriv (deriv h) y0 + ω ^ 2 * h y0 = Real.exp (-k * y0) - sinhKernel k y0 := by
          have hd1_h : deriv h = fun x => deriv (sfHalfLineGreen k lam) x - ψp x := by
            ext x
            exact ((hφ_smooth.differentiable (by norm_num) x).hasDerivAt.sub (hψ_d1 x)).deriv
          have hφ_d1_cd : ContDiff ℝ 1 (deriv (sfHalfLineGreen k lam)) :=
            (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hφ_smooth |>.2.2
          have hd2_h : deriv (deriv h) y0 = deriv (deriv (sfHalfLineGreen k lam)) y0 - (ω ^ 2 * ψ y0 - sinhKernel k y0) := by
            rw [hd1_h]
            exact ((hφ_d1_cd.differentiable (by norm_num) y0).hasDerivAt.sub (hψ_d2 y0)).deriv
          rw [hd2_h]; dsimp only [h]; linarith
        have hloc : IsLocalMin h y0 := hmin.isLocalMin (Icc_mem_nhds hy0_Ioo.1 hy0_Ioo.2)
        by_contra hneg
        push Not at hneg
        have hge : 0 ≤ Real.exp (-k * y0) - sinhKernel k y0 := sub_nonneg.mpr (hgk.2.2.2.2 y0 hy0).2
        have hd2_neg : deriv (deriv h) y0 < 0 := by
          have : ω ^ 2 * h y0 < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hω_pos) hneg
          linarith
        have hh_d1_zero : deriv h y0 = 0 := hloc.deriv_eq_zero
        have hd2_cont : Continuous (deriv (deriv h)) := hh_d1_cd.continuous_deriv le_rfl
        have hev_neg : ∀ᶠ x in nhds y0, deriv (deriv h) x < 0 :=
          hd2_cont.continuousAt.eventually (Iio_mem_nhds hd2_neg)
        obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (hev_neg.and hloc)
        set y1 := y0 + ε / 2
        have hy1_gt : y0 < y1 := by dsimp only [y1]; linarith
        have hy1_ball : dist y1 y0 < ε := by
          dsimp only [y1]; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
        obtain ⟨c0, hc_Ioo, hc_mvt⟩ := exists_hasDerivAt_eq_slope h (deriv h) hy1_gt
          hh_cont.continuousOn (fun x _ => (hh_smooth.differentiable (by norm_num) x).hasDerivAt)
        obtain ⟨d0, hd_Ioo, hd_mvt⟩ := exists_hasDerivAt_eq_slope (deriv h) (deriv (deriv h)) hc_Ioo.1
          hh_d1_cd.continuous.continuousOn
          (fun x _ => (hh_d1_cd.differentiable (by norm_num) x).hasDerivAt)
        have hd_ball : dist d0 y0 < ε := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hd_Ioo.1)]
          have : d0 < y1 := lt_trans hd_Ioo.2 hc_Ioo.2
          dsimp only [y1] at this; linarith
        have hd_neg : deriv (deriv h) d0 < 0 := (hε hd_ball).1
        have hdp_neg : deriv h c0 < 0 := by
          rw [hh_d1_zero, sub_zero] at hd_mvt
          have : deriv h c0 = deriv (deriv h) d0 * (c0 - y0) := by
            have hne : c0 - y0 ≠ 0 := ne_of_gt (sub_pos.mpr hc_Ioo.1)
            field_simp [hne] at hd_mvt ⊢; linarith
          rw [this]
          exact mul_neg_of_neg_of_pos hd_neg (sub_pos.mpr hc_Ioo.1)
        have hhy1_lt : h y1 < h y0 := by
          have : h y1 - h y0 = deriv h c0 * (y1 - y0) := by
            have hne : y1 - y0 ≠ 0 := ne_of_gt (sub_pos.mpr hy1_gt)
            field_simp [hne] at hc_mvt ⊢; linarith
          have hneg_prod : deriv h c0 * (y1 - y0) < 0 :=
            mul_neg_of_neg_of_pos hdp_neg (sub_pos.mpr hy1_gt)
          linarith
        linarith [(hε hy1_ball).2]
    have hφ_nn : ∀ y ≥ 0, 0 ≤ sfHalfLineGreen k lam y := by
      intro y hy
      unfold sfHalfLineGreen
      have hlt : k ≤ ω := by
        have : k ^ 2 ≤ ω ^ 2 := by linarith [hω_sq, sq_nonneg lam]
        nlinarith [hk, hω_pos]
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (sq_nonneg _)
    have h1 : (∫ y in (0 : ℝ)..1, sinhKernel k y * ψ y) ≤
        ∫ y in (0 : ℝ)..1, Real.exp (-k * y) * sfHalfLineGreen k lam y := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by dsimp only [ψ]; unfold sinhKernel; fun_prop) 0 1)
        (Continuous.intervalIntegrable (by unfold sfHalfLineGreen; fun_prop) 0 1) fun y hy => ?_
      have hg_bd := hgk.2.2.2.2 y hy
      calc sinhKernel k y * ψ y ≤ sinhKernel k y * sfHalfLineGreen k lam y :=
            mul_le_mul_of_nonneg_left (hψ_le_φ y hy) hg_bd.1
        _ ≤ Real.exp (-k * y) * sfHalfLineGreen k lam y :=
            mul_le_mul_of_nonneg_right hg_bd.2 (hφ_nn y hy.1)
    have h2 : (∫ y in (0 : ℝ)..1, Real.exp (-k * y) * sfHalfLineGreen k lam y) ≤
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-k * y) * sfHalfLineGreen k lam y := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hint_Ioi : IntegrableOn (fun y => Real.exp (-k * y) * sfHalfLineGreen k lam y) (Set.Ioi 0) volume := by
        have hrew : (fun y : ℝ => Real.exp (-k * y) * sfHalfLineGreen k lam y) =
            fun y => (lam ^ 2)⁻¹ * (Real.exp (-(2 * k) * y) - Real.exp (-(k + ω) * y)) := by
          ext y; unfold sfHalfLineGreen
          have ha : Real.exp (-k * y) * Real.exp (-k * y) = Real.exp (-(2 * k) * y) := by
            rw [← Real.exp_add]; congr 1; ring
          have hb : Real.exp (-k * y) * Real.exp (-ω * y) = Real.exp (-(k + ω) * y) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-k * y) * ((Real.exp (-k * y) - Real.exp (-ω * y)) / lam ^ 2)
              = (lam ^ 2)⁻¹ * (Real.exp (-k * y) * Real.exp (-k * y) -
                  Real.exp (-k * y) * Real.exp (-ω * y)) := by ring
            _ = (lam ^ 2)⁻¹ * (Real.exp (-(2 * k) * y) - Real.exp (-(k + ω) * y)) := by rw [ha, hb]
        rw [hrew]
        exact ((integrableOn_exp_mul_Ioi (by linarith) 0).sub
          (integrableOn_exp_mul_Ioi (by linarith) 0)).const_mul _
      exact setIntegral_mono_set hint_Ioi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
          mul_nonneg (Real.exp_pos _).le (hφ_nn y (le_of_lt hy)))
        (Filter.Eventually.of_forall fun y hy => hy.1)
    exact le_trans hS_le_ψ (le_trans h1 (le_trans h2 (sfHalfLineGreen_props k lam hk hlam).2.2.le))
  have hk2_S : r ^ 2 * k ^ 2 * S_N ≤ r ^ 2 * sfTraceFactor k lam := by
    have h1 : k ^ 2 * S_N ≤ sfTraceFactor k lam := by
      unfold sfTraceFactor
      calc k ^ 2 * S_N ≤ k ^ 2 * (1 / (2 * k * (k + ω) ^ 2)) := mul_le_mul_of_nonneg_left hS_bound (sq_nonneg _)
        _ = k / (2 * (k + ω) ^ 2) := by
            have hkne : k ≠ 0 := ne_of_gt hk
            field_simp [hkne]
    calc r ^ 2 * k ^ 2 * S_N = r ^ 2 * (k ^ 2 * S_N) := by ring
      _ ≤ r ^ 2 * sfTraceFactor k lam := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  exact le_trans hcs_w (mul_le_mul_of_nonneg_right hk2_S (Finset.sum_nonneg fun _ _ => by positivity))

private lemma sf_lambda_infimum (ih : IHConfig) (R E V H L2 : ℝ)
    (hR : 0 < R) (hE0 : 0 ≤ E) (hE : E ≤ globalE0 R) (hV0 : 0 ≤ V)
    (hH0 : 0 ≤ H) (hH : H ≤ globalH0 ih) (hV : V ≤ R * Real.sqrt (E * H))
    (hinf : ∀ lam > 0, L2 ≤ (V + lam ^ 2 * E) / (6 * Real.sqrt 3 * lam)) :
    L2 ≤ Real.sqrt (E * V) / (3 * Real.sqrt 3) ∧
    L2 ≤ (velCoeff .stressFree ih R) ^ 2 := by
  have hL2_1 : L2 ≤ Real.sqrt (E * V) / (3 * Real.sqrt 3) := by
    rcases eq_or_lt_of_le hE0 with rfl | hE_pos
    · rw [zero_mul, Real.sqrt_zero, zero_div]
      by_contra hgt; push Not at hgt
      have hlam_pos : 0 < (V + 1) / (6 * Real.sqrt 3 * L2) := by positivity
      have h := hinf ((V + 1) / (6 * Real.sqrt 3 * L2)) hlam_pos
      rw [mul_zero, add_zero] at h
      have hsimpl : V / (6 * Real.sqrt 3 * ((V + 1) / (6 * Real.sqrt 3 * L2))) = V / (V + 1) * L2 := by
        have h1 : 6 * Real.sqrt 3 ≠ 0 := by positivity
        have h2 : L2 ≠ 0 := ne_of_gt hgt
        have h3 : V + 1 ≠ 0 := by linarith
        field_simp [h1, h2, h3]
      rw [hsimpl] at h
      have hlt : V / (V + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    · rcases eq_or_lt_of_le hV0 with rfl | hV_pos
      · rw [mul_zero, Real.sqrt_zero, zero_div]
        by_contra hgt; push Not at hgt
        have hlam_pos : 0 < 3 * Real.sqrt 3 * L2 / E := by positivity
        have h := hinf (3 * Real.sqrt 3 * L2 / E) hlam_pos
        rw [zero_add] at h
        have hsimpl : (3 * Real.sqrt 3 * L2 / E) ^ 2 * E /
            (6 * Real.sqrt 3 * (3 * Real.sqrt 3 * L2 / E)) = L2 / 2 := by
          have h1 : Real.sqrt 3 ≠ 0 := by positivity
          have h2 : E ≠ 0 := ne_of_gt hE_pos
          have h3 : L2 ≠ 0 := ne_of_gt hgt
          field_simp [h1, h2, h3]; ring
        rw [hsimpl] at h; linarith
      · set lam := Real.sqrt (V / E)
        have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hV_pos hE_pos)
        have h := hinf lam hlam_pos
        have hlam_sq : lam ^ 2 * E = V := by
          dsimp only [lam]; rw [Real.sq_sqrt (div_nonneg hV0 hE0), div_mul_cancel₀ V (ne_of_gt hE_pos)]
        have hEq : (V + lam ^ 2 * E) / (6 * Real.sqrt 3 * lam) = Real.sqrt (E * V) / (3 * Real.sqrt 3) := by
          rw [hlam_sq]
          have h1 : V / lam = Real.sqrt (E * V) := by
            dsimp only [lam]
            rw [Real.sqrt_div hV0, div_div_eq_mul_div, Real.sqrt_mul hE0]
            have hne : Real.sqrt V ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hV_pos)
            calc V * Real.sqrt E / Real.sqrt V
                = (Real.sqrt V * Real.sqrt V) * Real.sqrt E / Real.sqrt V := by rw [Real.mul_self_sqrt hV0]
              _ = Real.sqrt E * Real.sqrt V := by field_simp [hne]
          calc (V + V) / (6 * Real.sqrt 3 * lam) = (V / lam) / (3 * Real.sqrt 3) := by
                have hne : lam ≠ 0 := ne_of_gt hlam_pos
                have hs3 : Real.sqrt 3 ≠ 0 := by positivity
                field_simp [hne, hs3]; ring
            _ = Real.sqrt (E * V) / (3 * Real.sqrt 3) := by rw [h1]
        rwa [hEq] at h
  refine ⟨hL2_1, le_trans hL2_1 ?_⟩
  unfold velCoeff
  have hE0_nn : 0 ≤ globalE0 R := by unfold globalE0; positivity
  have hH0_nn : 0 ≤ globalH0 ih := by
    unfold globalH0
    have : (0 : ℝ) < (ihMass ih : ℝ) := by cases ih <;> simp [ihMass]
    positivity
  rw [Real.sq_sqrt (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hEV : E * V ≤ R * E * Real.sqrt (E * H) := by
    calc E * V ≤ E * (R * Real.sqrt (E * H)) := mul_le_mul_of_nonneg_left hV hE0
      _ = R * E * Real.sqrt (E * H) := by ring
  have h1 : Real.sqrt (E * V) ≤ Real.sqrt (R * globalE0 R * Real.sqrt (globalE0 R * globalH0 ih)) := by
    refine Real.sqrt_le_sqrt (le_trans hEV ?_)
    have hEH : Real.sqrt (E * H) ≤ Real.sqrt (globalE0 R * globalH0 ih) :=
      Real.sqrt_le_sqrt (mul_le_mul hE hH hH0 hE0_nn)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hE hR.le) hEH (Real.sqrt_nonneg _) (mul_nonneg hR.le hE0_nn)
  refine le_trans h1 ?_
  rw [Real.sqrt_mul (mul_nonneg hR.le hE0_nn), Real.sqrt_mul hR.le,
    Real.sqrt_eq_rpow R, Real.sqrt_eq_rpow (globalE0 R),
    Real.sqrt_eq_rpow (Real.sqrt _), Real.sqrt_eq_rpow (globalE0 R * globalH0 ih),
    ← Real.rpow_mul (mul_nonneg hE0_nn hH0_nn), Real.mul_rpow hE0_nn hH0_nn]
  have hE_comb : (globalE0 R) ^ (1 / 2 : ℝ) * (globalE0 R) ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) =
      (globalE0 R) ^ (3 / 4 : ℝ) := by
    have hE0_pos : 0 < globalE0 R := by unfold globalE0; positivity
    rw [← Real.rpow_add hE0_pos]; congr 1; norm_num
  have h14 : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
  rw [show R ^ (1 / 2 : ℝ) * (globalE0 R) ^ (1 / 2 : ℝ) *
      ((globalE0 R) ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) * (globalH0 ih) ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ))) =
      R ^ (1 / 2 : ℝ) * ((globalE0 R) ^ (1 / 2 : ℝ) * (globalE0 R) ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ))) *
        (globalH0 ih) ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) by ring, hE_comb, h14]

/-- Sections 3.1--3.3 & Lemma 3.1 (Wall-Velocity Bounds for Universal, Stress-Free, and Rotating
Rigid-Bottom Regimes, Table 1 Rows 1--3, Eqs. (14)--(15)). -/
theorem sec3_wall_velocity_bounds_and_sf_trace :
    (∀ (w : ℝ → ℝ), ContDiff ℝ 1 w → w 0 = 0 →
      ∀ z ∈ Set.Icc (0 : ℝ) 1, (w z) ^ 2 ≤ z * ∫ y in (0 : ℝ)..1, (deriv w y) ^ 2) ∧
    (∀ (k lam : ℝ), 0 < k → 0 < lam →
      let ω : ℝ := Real.sqrt (k ^ 2 + lam ^ 2)
      sfHalfLineGreen k lam 0 = 0 ∧
      (∀ y, -deriv (deriv (sfHalfLineGreen k lam)) y + ω ^ 2 * sfHalfLineGreen k lam y =
        Real.exp (-k * y)) ∧
      (∫ y in Set.Ioi (0 : ℝ), Real.exp (-k * y) * sfHalfLineGreen k lam y) =
        1 / (2 * k * (k + ω) ^ 2) ∧
      sfTraceFactor k lam ≤ 1 / (6 * Real.sqrt 3 * lam) ∧
      sfTraceFactor (lam / Real.sqrt 3) lam = 1 / (6 * Real.sqrt 3 * lam) ∧
      (∀ (N : ℕ) (η : ℕ → ℂ) (z : ℝ), z ∈ Set.Icc (0 : ℝ) 1 →
        let r : ℝ := min z (1 - z)
        let wHat : ℂ := ∑ j ∈ Finset.Icc 1 N,
          (-(Complex.I * (k : ℂ)) * η j / (((k ^ 2 + ((j : ℝ) * Real.pi) ^ 2 : ℝ)) : ℂ)) *
            ((Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * z) : ℝ) : ℂ)
        ‖wHat‖ ^ 2 ≤
          r ^ 2 * sfTraceFactor k lam *
            ∑ j ∈ Finset.Icc 1 N, (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2) * ‖η j‖ ^ 2)) ∧
    (∀ (ih : IHConfig) (R E V H L2 : ℝ),
      0 < R → 0 ≤ E → E ≤ globalE0 R → 0 ≤ V → 0 ≤ H → H ≤ globalH0 ih →
      V ≤ R * Real.sqrt (E * H) →
      (∀ lam > 0, L2 ≤ (V + lam ^ 2 * E) / (6 * Real.sqrt 3 * lam)) →
      L2 ≤ Real.sqrt (E * V) / (3 * Real.sqrt 3) ∧
      L2 ≤ (velCoeff .stressFree ih R) ^ 2) ∧
    (∀ (w : ℝ → ℝ), ContDiff ℝ 2 w → w 0 = 0 → deriv w 0 = 0 →
      ∀ z ∈ Set.Icc (0 : ℝ) 1,
        (w z) ^ 2 ≤ (z ^ 3 / 3) * ∫ y in (0 : ℝ)..1, (deriv (deriv w) y) ^ 2) ∧
    (∀ (ih : IHConfig) (R E H : ℝ),
      0 < R → 0 ≤ E → E ≤ globalE0 R → 0 ≤ H → H ≤ globalH0 ih →
      Real.sqrt (R * Real.sqrt (E * H) / 3) ≤ velCoeff .rigidBottom ih R) :=
  ⟨universal_wall_ineq,
   fun k lam hk hlam =>
     ⟨(sfHalfLineGreen_props k lam hk hlam).1,
      (sfHalfLineGreen_props k lam hk hlam).2.1,
      (sfHalfLineGreen_props k lam hk hlam).2.2,
      (sfTraceFactor_peak k lam hk hlam).1,
      (sfTraceFactor_peak k lam hk hlam).2,
      sf_trace_spectral_ineq k lam hk hlam⟩,
   sf_lambda_infimum,
   rigidBottom_wall_ineq,
   rigidBottom_coeff_le⟩

end GoluskinBottomHeatLoss
