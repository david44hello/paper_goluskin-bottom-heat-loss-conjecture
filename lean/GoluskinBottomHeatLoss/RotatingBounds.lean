/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import GoluskinBottomHeatLoss.Core

/-!
# Rotation-Dependent Bottom and Mean-Temperature Bounds at `Pr = ∞` (Section 5, Theorem 2)

Unconditional pure-Mathlib proof of `thm2_rotating_bounds_and_nhqg_upgrade`:
1. Exact algebraic elimination of the rotating Stokes mode equations (Eq. (20));
2. Sharp multiplier upper bounds for both full rotating Stokes and reduced NH-QG systems;
3. Decreasing-series integral bound `2 ∑_{j ≥ 1} min((jπr)², 1) / (jπ)^{8/3} ≤ (36/(5π)) r^{5/3}`
   (Eq. (21));
4. Exact optimized rotating bottom bounds for IH1 and IH3 (Eqs. (16)--(17), constants `5/22`,
   `11.6978`, `5/34`, `25.9655`);
5. Common rotating IH1 mean-temperature bound `Θ_* ≥ 0.83697 ρ^{-3/4} - 2.73646 ρ^{-3/2}` for
   `ρ ≥ 9.081` (Eq. (18));
6. Strict dominance over Zhang et al. (2026) for `ρ ≥ 19.18` (large-`ρ` branch) and `ρ ≥ 14.33`
   (intermediate branch).
-/

@[expose] public section

namespace GoluskinBottomHeatLoss

open scoped BigOperators
open MeasureTheory

/-! ### Part 1: Rotating Stokes Elimination & Multiplier Bounds (Eq. (20)) -/

private lemma rot_stokes_elimination (R Ω k ℓ : ℝ) (Upar Uperp phat W T : ℂ)
    (hk : 0 < k) (hℓ : 0 < ℓ) (hΩ : 0 < Ω)
    (h1 : Complex.I * (k : ℂ) * Upar + (ℓ : ℂ) * W = 0)
    (h2 : ((k ^ 2 + ℓ ^ 2 : ℝ) : ℂ) * Upar - (Ω : ℂ) * Uperp = -(Complex.I * (k : ℂ) * phat))
    (h3 : ((k ^ 2 + ℓ ^ 2 : ℝ) : ℂ) * Uperp + (Ω : ℂ) * Upar = 0)
    (h4 : ((k ^ 2 + ℓ ^ 2 : ℝ) : ℂ) * W = (ℓ : ℂ) * phat + (R : ℂ) * T) :
    W = (rotStokesMultiplier R Ω k ℓ : ℂ) * T := by
  set μ : ℝ := k ^ 2 + ℓ ^ 2
  have hμ_pos : 0 < μ := by positivity
  have hden_pos : 0 < μ ^ 3 + Ω ^ 2 * ℓ ^ 2 := by positivity
  have hden_ne : ((μ ^ 3 + Ω ^ 2 * ℓ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
  have hcomb : ((μ ^ 3 + Ω ^ 2 * ℓ ^ 2 : ℝ) : ℂ) * W = ((R * k ^ 2 * μ : ℝ) : ℂ) * T := by
    have hμc : (μ : ℂ) = (k : ℂ) ^ 2 + (ℓ : ℂ) ^ 2 := by
      dsimp only [μ]; push_cast; ring
    have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
    push_cast at h2 h3 h4 ⊢
    linear_combination
      ((μ : ℂ) ^ 2 + (Ω : ℂ) ^ 2) * (ℓ : ℂ) * h1 -
      Complex.I * (k : ℂ) * (μ : ℂ) * (ℓ : ℂ) * h2 -
      Complex.I * (k : ℂ) * (Ω : ℂ) * (ℓ : ℂ) * h3 +
      (k : ℂ) ^ 2 * (μ : ℂ) * h4 +
      ((μ : ℂ) ^ 2 * W) * hμc +
      ((k : ℂ) ^ 2 * (μ : ℂ) * (ℓ : ℂ) * phat) * hI2
  have hrew : (rotStokesMultiplier R Ω k ℓ : ℂ) =
      ((R * k ^ 2 * μ : ℝ) : ℂ) / ((μ ^ 3 + Ω ^ 2 * ℓ ^ 2 : ℝ) : ℂ) := by
    unfold rotStokesMultiplier; dsimp only [μ]; push_cast; rfl
  rw [hrew, div_mul_eq_mul_div, eq_div_iff hden_ne]
  simpa [mul_comm] using hcomb

private lemma amgm_cube_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / (a ^ 3 + b ^ 2) ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) / 3) * b ^ (-(4 / 3 : ℝ)) := by
  have hden : 0 < a ^ 3 + b ^ 2 := by positivity
  have hbp : 0 < b ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hb _
  rw [Real.rpow_neg (le_of_lt hb), div_le_iff₀ hden]
  have hlhs_pos : 0 ≤ 3 * a * b ^ (4 / 3 : ℝ) := by positivity
  have hrhs_pos : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (a ^ 3 + b ^ 2) := by positivity
  have hcube : (3 * a * b ^ (4 / 3 : ℝ)) ^ 3 ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) * (a ^ 3 + b ^ 2)) ^ 3 := by
    have hb3 : (b ^ (4 / 3 : ℝ)) ^ 3 = b ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb)]
      norm_num
    have h23 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [mul_pow, mul_pow, hb3, mul_pow, h23]
    have hfac : 4 * (a ^ 3 + b ^ 2) ^ 3 - 27 * a ^ 3 * b ^ 4 =
        (2 * a ^ 3 - b ^ 2) ^ 2 * (a ^ 3 + 4 * b ^ 2) := by ring
    have hnn : 0 ≤ (2 * a ^ 3 - b ^ 2) ^ 2 * (a ^ 3 + 4 * b ^ 2) := by positivity
    linarith
  have hle : 3 * a * b ^ (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (a ^ 3 + b ^ 2) := by
    by_contra hlt
    push Not at hlt
    have : ((2 : ℝ) ^ (2 / 3 : ℝ) * (a ^ 3 + b ^ 2)) ^ 3 < (3 * a * b ^ (4 / 3 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hlt hrhs_pos (by norm_num)
    linarith
  have hdiv : a ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) / 3) * (b ^ (4 / 3 : ℝ))⁻¹ * (a ^ 3 + b ^ 2) := by
    rw [show ((2 : ℝ) ^ (2 / 3 : ℝ) / 3) * (b ^ (4 / 3 : ℝ))⁻¹ * (a ^ 3 + b ^ 2) =
        ((2 : ℝ) ^ (2 / 3 : ℝ) * (a ^ 3 + b ^ 2)) / (3 * b ^ (4 / 3 : ℝ)) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  exact hdiv

private lemma rot_stokes_mult_bound (R Ω k ℓ : ℝ)
    (hR : 0 ≤ R) (hΩ : 0 < Ω) (hk : 0 < k) (hℓ : 0 < ℓ) :
    rotStokesMultiplier R Ω k ℓ / k ≤
      ((2 : ℝ) ^ (2 / 3 : ℝ) / 3) * (R * Ω ^ (-(4 / 3 : ℝ))) * k * ℓ ^ (-(4 / 3 : ℝ)) := by
  set μ : ℝ := k ^ 2 + ℓ ^ 2
  have hμ : 0 < μ := by positivity
  have hbase := amgm_cube_bound hμ (mul_pos hΩ hℓ)
  have hrew : rotStokesMultiplier R Ω k ℓ / k = R * k * (μ / (μ ^ 3 + (Ω * ℓ) ^ 2)) := by
    unfold rotStokesMultiplier
    have hk_ne : k ≠ 0 := ne_of_gt hk
    field_simp
    ring
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left hbase (mul_nonneg hR (le_of_lt hk))
  have hrpow : (Ω * ℓ) ^ (-(4 / 3 : ℝ)) = Ω ^ (-(4 / 3 : ℝ)) * ℓ ^ (-(4 / 3 : ℝ)) :=
    Real.mul_rpow (le_of_lt hΩ) (le_of_lt hℓ)
  rw [hrpow] at hmul
  linarith

private lemma nhqg_mult_bound (ρ k ℓ : ℝ) (hρ : 0 ≤ ρ) (hk : 0 < k) (hℓ : 0 < ℓ) :
    nhqgMultiplier ρ k ℓ / k ≤
      ((2 : ℝ) ^ (2 / 3 : ℝ) / 3) * ρ * k * ℓ ^ (-(4 / 3 : ℝ)) := by
  have hbase := amgm_cube_bound (sq_pos_of_pos hk) hℓ
  have hrew : nhqgMultiplier ρ k ℓ / k = ρ * k * (k ^ 2 / ((k ^ 2) ^ 3 + ℓ ^ 2)) := by
    unfold nhqgMultiplier
    have hk_ne : k ≠ 0 := ne_of_gt hk
    field_simp
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left hbase (mul_nonneg hρ (le_of_lt hk))
  linarith

/-! ### Part 2: Decreasing-Series Integral Bound (Eq. (21)) -/

private lemma rot_series_antitone {r : ℝ} (hr : 0 < r) :
    AntitoneOn (fun x : ℝ => min ((x * r) ^ 2) 1 / x ^ (8 / 3 : ℝ)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := hx
  have hypos : 0 < y := hy
  have hval : ∀ t : ℝ, 0 < t →
      min ((t * r) ^ 2) 1 / t ^ (8 / 3 : ℝ) =
        if t ≤ 1 / r then r ^ 2 * t ^ (-(2 / 3 : ℝ)) else t ^ (-(8 / 3 : ℝ)) := by
    intro t ht
    split_ifs with hle
    · have h1 : (t * r) ^ 2 ≤ 1 := by
        have htr : t * r ≤ 1 := (le_div_iff₀ hr).mp hle
        nlinarith [mul_pos ht hr]
      rw [min_eq_left h1, mul_pow, mul_div_right_comm, Real.rpow_neg (le_of_lt ht)]
      have ht2 : t ^ 2 / t ^ (8 / 3 : ℝ) = (t ^ (2 / 3 : ℝ))⁻¹ := by
        rw [show (t ^ 2 : ℝ) = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub ht,
          show (2 : ℝ) - 8 / 3 = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg (le_of_lt ht)]
      rw [ht2]; ring
    · push Not at hle
      have h1 : 1 ≤ (t * r) ^ 2 := by
        have htr : 1 ≤ t * r := le_of_lt ((div_lt_iff₀ hr).mp hle)
        nlinarith
      rw [min_eq_right h1, one_div, Real.rpow_neg (le_of_lt ht)]
  dsimp only
  rw [hval x hxpos, hval y hypos]
  by_cases hxle : x ≤ 1 / r
  · by_cases hyle : y ≤ 1 / r
    · simp only [hxle, hyle, ↓reduceIte]
      have hdec : y ^ (-(2 / 3 : ℝ)) ≤ x ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hxpos hxy (by norm_num)
      exact mul_le_mul_of_nonneg_left hdec (sq_nonneg r)
    · simp only [hxle, hyle, ↓reduceIte]
      push Not at hyle
      have hmid : r ^ 2 * (1 / r) ^ (-(2 / 3 : ℝ)) = (1 / r) ^ (-(8 / 3 : ℝ)) := by
        have h1 : r ^ 2 = (1 / r) ^ (-(2 : ℝ)) := by
          rw [one_div, Real.inv_rpow (le_of_lt hr), Real.rpow_neg (le_of_lt hr), inv_inv]
          norm_cast
        rw [h1, ← Real.rpow_add (by positivity)]
        norm_num
      have hstep1 : (1 / r) ^ (-(8 / 3 : ℝ)) ≤ r ^ 2 * x ^ (-(2 / 3 : ℝ)) := by
        rw [← hmid]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hxpos hxle (by norm_num)) (sq_nonneg r)
      have hstep2 : y ^ (-(8 / 3 : ℝ)) ≤ (1 / r) ^ (-(8 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (le_of_lt hyle) (by norm_num)
      exact le_trans hstep2 hstep1
  · have hyle : ¬ y ≤ 1 / r := fun h => hxle (le_trans hxy h)
    simp only [hxle, hyle, ↓reduceIte]
    exact Real.rpow_le_rpow_of_nonpos hxpos hxy (by norm_num)

private lemma rot_integral_upper {r ε B : ℝ} (hr : 0 < r) (hε : 0 < ε) (hεB : ε ≤ B) :
    (∫ x in ε..B, min ((x * r) ^ 2) 1 / x ^ (8 / 3 : ℝ)) ≤ (18 / 5 : ℝ) * r ^ (5 / 3 : ℝ) := by
  set f : ℝ → ℝ := fun x => min ((x * r) ^ 2) 1 / x ^ (8 / 3 : ℝ)
  have hf_cont : ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn f (Set.uIcc a b) := by
    intro a b ha hab
    rw [Set.uIcc_of_le hab]
    apply ContinuousOn.div
    · exact (((continuous_id.mul continuous_const).pow 2).min continuous_const).continuousOn
    · exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le ha hx.1)))
    · intro x hx; exact ne_of_gt (Real.rpow_pos_of_pos (lt_of_lt_of_le ha hx.1) _)
  -- Helper FTC for x^{-2/3} and x^{-8/3} on [a, b] ⊂ (0, ∞)
  have hint_m23 : ∀ a b : ℝ, 0 < a → a ≤ b →
      (∫ x in a..b, r ^ 2 * x ^ (-(2 / 3 : ℝ))) =
        3 * r ^ 2 * (b ^ (1 / 3 : ℝ) - a ^ (1 / 3 : ℝ)) := by
    intro a b ha hab
    let F : ℝ → ℝ := fun x => 3 * r ^ 2 * x ^ (1 / 3 : ℝ)
    have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (r ^ 2 * x ^ (-(2 / 3 : ℝ))) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
      have hd := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hxne)).const_mul (3 * r ^ 2)
      convert hd using 1
      norm_num; ring
    have hc : ContinuousOn (fun x : ℝ => r ^ 2 * x ^ (-(2 / 3 : ℝ))) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.mul
        (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le ha hx.1))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
    dsimp only [F]; ring
  have hint_m83 : ∀ a b : ℝ, 0 < a → a ≤ b →
      (∫ x in a..b, x ^ (-(8 / 3 : ℝ))) =
        (3 / 5 : ℝ) * (a ^ (-(5 / 3 : ℝ)) - b ^ (-(5 / 3 : ℝ))) := by
    intro a b ha hab
    let F : ℝ → ℝ := fun x => -(3 / 5 : ℝ) * x ^ (-(5 / 3 : ℝ))
    have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (x ^ (-(8 / 3 : ℝ))) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
      have hd := (Real.hasDerivAt_rpow_const (p := -(5 / 3 : ℝ)) (Or.inl hxne)).const_mul
        (-(3 / 5 : ℝ))
      convert hd using 1
      norm_num; ring
    have hc : ContinuousOn (fun x : ℝ => x ^ (-(8 / 3 : ℝ))) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le ha hx.1)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
    dsimp only [F]; ring
  have h1r_13 : r ^ 2 * (1 / r) ^ (1 / 3 : ℝ) = r ^ (5 / 3 : ℝ) := by
    rw [one_div, Real.inv_rpow (le_of_lt hr), ← Real.rpow_neg (le_of_lt hr),
      show (r ^ 2 : ℝ) = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hr]
    norm_num
  have h1r_53 : (1 / r) ^ (-(5 / 3 : ℝ)) = r ^ (5 / 3 : ℝ) := by
    rw [one_div, Real.inv_rpow (le_of_lt hr), Real.rpow_neg (le_of_lt hr), inv_inv]
  by_cases hB : B ≤ 1 / r
  · -- Entire interval [ε, B] lies in (0, 1/r]
    have hcongr : (∫ x in ε..B, f x) = ∫ x in ε..B, r ^ 2 * x ^ (-(2 / 3 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hεB] at hx
      have hxpos : 0 < x := lt_of_lt_of_le hε hx.1
      have h1 : (x * r) ^ 2 ≤ 1 := by
        have : x * r ≤ 1 := (le_div_iff₀ hr).mp (le_trans hx.2 hB)
        nlinarith [mul_pos hxpos hr]
      dsimp only [f]
      rw [min_eq_left h1, mul_pow, mul_div_right_comm,
        show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hxpos]
      norm_num; ring
    rw [hcongr, hint_m23 ε B hε hεB]
    have hB13 : B ^ (1 / 3 : ℝ) ≤ (1 / r) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt (lt_of_lt_of_le hε hεB)) hB (by norm_num)
    have hε13 : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg (le_of_lt hε) _
    have h1 : 3 * r ^ 2 * (B ^ (1 / 3 : ℝ) - ε ^ (1 / 3 : ℝ)) ≤ 3 * (r ^ 2 * (1 / r) ^ (1 / 3 : ℝ)) := by
      nlinarith [sq_nonneg r]
    rw [h1r_13] at h1
    have hr53 : 0 ≤ r ^ (5 / 3 : ℝ) := Real.rpow_nonneg (le_of_lt hr) _
    linarith
  · push Not at hB
    by_cases hε_le : ε ≤ 1 / r
    · -- Split [ε, B] at 1/r
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hf_cont ε (1 / r) hε hε_le).intervalIntegrable)
        ((hf_cont (1 / r) B (by positivity) (le_of_lt hB)).intervalIntegrable)
      rw [← hsplit]
      have hI1 : (∫ x in ε..(1 / r), f x) = ∫ x in ε..(1 / r), r ^ 2 * x ^ (-(2 / 3 : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hε_le] at hx
        have hxpos : 0 < x := lt_of_lt_of_le hε hx.1
        have h1 : (x * r) ^ 2 ≤ 1 := by
          have : x * r ≤ 1 := (le_div_iff₀ hr).mp hx.2
          nlinarith [mul_pos hxpos hr]
        dsimp only [f]
        rw [min_eq_left h1, mul_pow, mul_div_right_comm,
          show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hxpos]
        norm_num; ring
      have hI2 : (∫ x in (1 / r)..B, f x) = ∫ x in (1 / r)..B, x ^ (-(8 / 3 : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt hB)] at hx
        have h1 : 1 ≤ (x * r) ^ 2 := by
          have : 1 ≤ x * r := (div_le_iff₀ hr).mp hx.1
          nlinarith
        dsimp only [f]
        rw [min_eq_right h1, one_div, Real.rpow_neg (le_of_lt (lt_of_lt_of_le (by positivity) hx.1))]
      rw [hI1, hI2, hint_m23 ε (1 / r) hε hε_le, hint_m83 (1 / r) B (by positivity) (le_of_lt hB)]
      have hε13 : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg (le_of_lt hε) _
      have hB53 : 0 ≤ B ^ (-(5 / 3 : ℝ)) := Real.rpow_nonneg (le_of_lt (lt_trans (by positivity) hB)) _
      have h1 : 3 * r ^ 2 * ((1 / r) ^ (1 / 3 : ℝ) - ε ^ (1 / 3 : ℝ)) ≤ 3 * r ^ (5 / 3 : ℝ) := by
        nlinarith [sq_nonneg r, h1r_13]
      have h2 : (3 / 5 : ℝ) * ((1 / r) ^ (-(5 / 3 : ℝ)) - B ^ (-(5 / 3 : ℝ))) ≤
          (3 / 5 : ℝ) * r ^ (5 / 3 : ℝ) := by
        rw [h1r_53]; linarith
      linarith
    · -- Entire interval [ε, B] lies in (1/r, ∞)
      push Not at hε_le
      have hcongr : (∫ x in ε..B, f x) = ∫ x in ε..B, x ^ (-(8 / 3 : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hεB] at hx
        have h1 : 1 ≤ (x * r) ^ 2 := by
          have : 1 ≤ x * r := (div_le_iff₀ hr).mp (le_trans (le_of_lt hε_le) hx.1)
          nlinarith
        dsimp only [f]
        rw [min_eq_right h1, one_div, Real.rpow_neg (le_of_lt (lt_of_lt_of_le hε hx.1))]
      rw [hcongr, hint_m83 ε B hε hεB]
      have hε53 : ε ^ (-(5 / 3 : ℝ)) ≤ (1 / r) ^ (-(5 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (le_of_lt hε_le) (by norm_num)
      have hB53 : 0 ≤ B ^ (-(5 / 3 : ℝ)) := Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le hε hεB)) _
      rw [h1r_53] at hε53
      have hr53 : 0 ≤ r ^ (5 / 3 : ℝ) := Real.rpow_nonneg (le_of_lt hr) _
      linarith

private lemma rot_series_bound (r : ℝ) (hr : 0 < r) :
    2 * (∑' j : ℕ, min ((((j + 1 : ℕ) : ℝ) * Real.pi * r) ^ 2) 1 /
      (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (8 / 3 : ℝ)) ≤
      (36 / (5 * Real.pi)) * r ^ (5 / 3 : ℝ) := by
  set f : ℝ → ℝ := fun x => min ((x * r) ^ 2) 1 / x ^ (8 / 3 : ℝ)
  have hanti : AntitoneOn f (Set.Ioi 0) := rot_series_antitone hr
  have hf_cont : ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn f (Set.uIcc a b) := by
    intro a b ha hab
    rw [Set.uIcc_of_le hab]
    apply ContinuousOn.div
    · exact (((continuous_id.mul continuous_const).pow 2).min continuous_const).continuousOn
    · exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le ha hx.1)))
    · intro x hx; exact ne_of_gt (Real.rpow_pos_of_pos (lt_of_lt_of_le ha hx.1) _)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hterm_nn : ∀ j : ℕ, 0 ≤ f (((j + 1 : ℕ) : ℝ) * Real.pi) := fun j => by
    dsimp only [f]
    exact div_nonneg (le_min (sq_nonneg _) (by norm_num)) (by positivity)
  have hpart : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, f (((j + 1 : ℕ) : ℝ) * Real.pi)) ≤
        (18 / (5 * Real.pi)) * r ^ (5 / 3 : ℝ) := by
    intro N
    cases N with
    | zero => simp; positivity
    | succ M =>
      set S : ℝ := ∑ j ∈ Finset.range (M + 1), f (((j + 1 : ℕ) : ℝ) * Real.pi)
      -- For every ε ∈ (0, π), π * S - ε * f π ≤ ∫_ε^{(M+1)π} f ≤ (18/5) r^{5/3}
      have hstep : ∀ ε : ℝ, 0 < ε → ε < Real.pi →
          Real.pi * S - ε * f Real.pi ≤ (18 / 5 : ℝ) * r ^ (5 / 3 : ℝ) := by
        intro ε hε hεpi
        -- Bound each term by integral on subinterval
        have h0 : (Real.pi - ε) * f Real.pi ≤ ∫ x in ε..Real.pi, f x := by
          have h := intervalIntegral.integral_mono_on (μ := volume) (le_of_lt hεpi)
            (continuousOn_const.intervalIntegrable)
            ((hf_cont ε Real.pi hε (le_of_lt hεpi)).intervalIntegrable)
            (fun x hx => hanti (lt_of_lt_of_le hε hx.1) hpi hx.2)
          rw [intervalIntegral.integral_const, smul_eq_mul] at h
          exact h
        have hrest : ∀ k : ℕ, 1 ≤ k →
            Real.pi * f (((k + 1 : ℕ) : ℝ) * Real.pi) ≤
              ∫ x in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), f x := by
          intro k hk
          have ha : 0 < (k : ℝ) * Real.pi := by positivity
          have hab : (k : ℝ) * Real.pi ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := by
            push_cast; nlinarith
          have h := intervalIntegral.integral_mono_on (μ := volume) hab
            (continuousOn_const.intervalIntegrable)
            ((hf_cont _ _ ha hab).intervalIntegrable)
            (fun x hx => hanti (Set.mem_Ioi.mpr (lt_of_lt_of_le ha hx.1))
              (Set.mem_Ioi.mpr (by positivity)) hx.2)
          rw [intervalIntegral.integral_const, smul_eq_mul] at h
          have hdiff : ((k + 1 : ℕ) : ℝ) * Real.pi - (k : ℝ) * Real.pi = Real.pi := by
            push_cast; ring
          rw [hdiff] at h
          exact h
        -- Sum over j = 0 .. M
        have hsum_tail :
            (∑ k ∈ Finset.range M, Real.pi * f (((k + 2 : ℕ) : ℝ) * Real.pi)) ≤
              ∫ x in Real.pi..(((M + 1 : ℕ) : ℝ) * Real.pi), f x := by
          have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
            (a := fun k : ℕ => ((k + 1 : ℕ) : ℝ) * Real.pi) (f := f) (n := M)
            (fun k _ => (hf_cont _ _ (by positivity) (by push_cast; nlinarith)).intervalIntegrable)
          simp only [zero_add, Nat.cast_one, one_mul] at hsplit
          rw [← hsplit]
          apply Finset.sum_le_sum
          intro k _
          have h2 : (((k + 2 : ℕ) : ℝ)) = (((k + 1 + 1 : ℕ) : ℝ)) := by norm_cast
          rw [h2]
          exact hrest (k + 1) (by omega)
        have hS_split : Real.pi * S =
            Real.pi * f Real.pi +
              ∑ k ∈ Finset.range M, Real.pi * f (((k + 2 : ℕ) : ℝ) * Real.pi) := by
          dsimp only [S]
          rw [Finset.mul_sum, Finset.sum_range_succ']
          rw [add_comm]
          simp only [zero_add, Nat.cast_one, one_mul]
        have hjoin := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hf_cont ε Real.pi hε (le_of_lt hεpi)).intervalIntegrable)
          ((hf_cont Real.pi (((M + 1 : ℕ) : ℝ) * Real.pi) hpi (by push_cast; nlinarith)).intervalIntegrable)
        have hub := rot_integral_upper hr hε
          (le_trans (le_of_lt hεpi) (by push_cast; nlinarith : Real.pi ≤ ((M + 1 : ℕ) : ℝ) * Real.pi))
        linarith
      -- Let ε → 0
      have hpiS : Real.pi * S ≤ (18 / 5 : ℝ) * r ^ (5 / 3 : ℝ) := by
        by_contra hgt
        push Not at hgt
        set δ : ℝ := Real.pi * S - (18 / 5 : ℝ) * r ^ (5 / 3 : ℝ)
        have hδ : 0 < δ := sub_pos.mpr hgt
        have hfpi_nn : 0 ≤ f Real.pi := by
          simpa using hterm_nn 0
        set ε : ℝ := min (Real.pi / 2) (δ / (2 * (f Real.pi + 1)))
        have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
        have hε_lt : ε < Real.pi := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hε_bound : ε * f Real.pi < δ := by
          have h1 : ε ≤ δ / (2 * (f Real.pi + 1)) := min_le_right _ _
          have h2 : ε * f Real.pi ≤ (δ / (2 * (f Real.pi + 1))) * f Real.pi :=
            mul_le_mul_of_nonneg_right h1 hfpi_nn
          have h3 : (δ / (2 * (f Real.pi + 1))) * f Real.pi < δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
          exact lt_of_le_of_lt h2 h3
        have hs := hstep ε hε_pos hε_lt
        dsimp only [δ] at hε_bound
        linarith
      rw [show (18 / (5 * Real.pi)) * r ^ (5 / 3 : ℝ) =
          ((18 / 5 : ℝ) * r ^ (5 / 3 : ℝ)) / Real.pi by ring]
      exact (le_div_iff₀' hpi).mpr hpiS
  have hsum_le : (∑' j : ℕ, f (((j + 1 : ℕ) : ℝ) * Real.pi)) ≤
      (18 / (5 * Real.pi)) * r ^ (5 / 3 : ℝ) :=
    Real.tsum_le_of_sum_range_le hterm_nn hpart
  have hrew : (36 / (5 * Real.pi)) * r ^ (5 / 3 : ℝ) =
      2 * ((18 / (5 * Real.pi)) * r ^ (5 / 3 : ℝ)) := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hsum_le (by norm_num)

/-! ### Part 3: Exact Algebraic Identities for `rotAStar`, `rotCStar`, `rotRho1`, `rotRho2` -/

private lemma rotAStar_pos : 0 < rotAStar := by
  unfold rotAStar
  have := Real.pi_pos
  positivity

private lemma rotCStar_pos : 0 < rotCStar := by
  unfold rotCStar
  have := rotAStar_pos
  positivity

private lemma rotRho1_pos : 0 < rotRho1 := by
  unfold rotRho1
  have := rotAStar_pos
  positivity

private lemma rotRho2_pos : 0 < rotRho2 := by
  unfold rotRho2
  have := rotAStar_pos
  positivity

private lemma rotAStar_pow6 : rotAStar ^ 6 = 1024 / (125 * Real.pi ^ 3) := by
  unfold rotAStar
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 6 = 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsq : (Real.sqrt (36 / (5 * Real.pi))) ^ 6 = (36 / (5 * Real.pi)) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mul_pow, div_pow, h2, hsq]
  field_simp
  ring

private lemma rotCStar_pow6 : rotCStar ^ 6 = 432 / (125 * Real.pi ^ 3) := by
  unfold rotCStar
  have hsq : (Real.sqrt (3 / 4)) ^ 6 = (3 / 4 : ℝ) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [mul_pow, hsq, rotAStar_pow6]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  ring

private lemma rotRho1_pow6 : rotRho1 ^ 6 = (144 / 11 : ℝ) ^ 6 * (125 * Real.pi ^ 3 / 54) := by
  unfold rotRho1
  have hsq : (Real.sqrt (3 / 8)) ^ 6 = (3 / 8 : ℝ) ^ 3 := by
    calc (Real.sqrt (3 / 8)) ^ 6 = ((Real.sqrt (3 / 8)) ^ 2) ^ 3 := by ring
      _ = (3 / 8 : ℝ) ^ 3 := by rw [Real.sq_sqrt (by norm_num)]
  rw [div_pow, mul_pow, mul_pow, rotAStar_pow6, hsq]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  ring

private lemma rotRho2_pow6 : rotRho2 ^ 6 = (72 / 17 : ℝ) ^ 6 * (125 * Real.pi ^ 3 / 54) := by
  unfold rotRho2
  have hsq : (Real.sqrt (3 / 8)) ^ 6 = (3 / 8 : ℝ) ^ 3 := by
    calc (Real.sqrt (3 / 8)) ^ 6 = ((Real.sqrt (3 / 8)) ^ 2) ^ 3 := by ring
      _ = (3 / 8 : ℝ) ^ 3 := by rw [Real.sq_sqrt (by norm_num)]
  rw [div_pow, mul_pow, mul_pow, rotAStar_pow6, hsq]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  ring

private lemma rot_B_prefactor_le :
    (116978 / 10000 : ℝ) ≤ (5 / 22 : ℝ) * rotRho1 ^ (6 / 5 : ℝ) := by
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_d20]
  have hrho_pos : 0 < rotRho1 := rotRho1_pos
  -- Raise both sides to the 5th power: (116978/10000 * 22/5)^5 ≤ rotRho1^6
  have hpow5 : ((116978 / 10000 : ℝ) * (22 / 5)) ^ 5 ≤ rotRho1 ^ 6 := by
    rw [rotRho1_pow6]
    have hpi3 : (3.1415926535 : ℝ) ^ 3 ≤ Real.pi ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt hpi_lo) 3
    have hnum : ((116978 / 10000 : ℝ) * (22 / 5)) ^ 5 ≤
        (144 / 11 : ℝ) ^ 6 * (125 * (3.1415926535 : ℝ) ^ 3 / 54) := by norm_num
    nlinarith
  have h5_eq : (rotRho1 ^ (6 / 5 : ℝ)) ^ 5 = rotRho1 ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hle : (116978 / 10000 : ℝ) * (22 / 5) ≤ rotRho1 ^ (6 / 5 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have : (rotRho1 ^ (6 / 5 : ℝ)) ^ 5 < ((116978 / 10000 : ℝ) * (22 / 5)) ^ 5 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt hrho_pos) _) (by norm_num)
    linarith
  linarith

private lemma rot_D0_prefactor_le :
    (259655 / 10000 : ℝ) ≤ (5 / 34 : ℝ) * rotRho2 ^ (12 / 5 : ℝ) := by
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_d20]
  have hrho_pos : 0 < rotRho2 := rotRho2_pos
  have hpow5 : ((259655 / 10000 : ℝ) * (34 / 5)) ^ 5 ≤ rotRho2 ^ 12 := by
    rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, rotRho2_pow6]
    have hpi3 : (3.1415926535 : ℝ) ^ 3 ≤ Real.pi ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt hpi_lo) 3
    have hbase : (72 / 17 : ℝ) ^ 6 * (125 * (3.1415926535 : ℝ) ^ 3 / 54) ≤
        (72 / 17 : ℝ) ^ 6 * (125 * Real.pi ^ 3 / 54) := by nlinarith
    have hsq : ((72 / 17 : ℝ) ^ 6 * (125 * (3.1415926535 : ℝ) ^ 3 / 54)) ^ 2 ≤
        ((72 / 17 : ℝ) ^ 6 * (125 * Real.pi ^ 3 / 54)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    have hnum : ((259655 / 10000 : ℝ) * (34 / 5)) ^ 5 ≤
        ((72 / 17 : ℝ) ^ 6 * (125 * (3.1415926535 : ℝ) ^ 3 / 54)) ^ 2 := by norm_num
    linarith
  have h5_eq : (rotRho2 ^ (12 / 5 : ℝ)) ^ 5 = rotRho2 ^ 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hle : (259655 / 10000 : ℝ) * (34 / 5) ≤ rotRho2 ^ (12 / 5 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have : (rotRho2 ^ (12 / 5 : ℝ)) ^ 5 < ((259655 / 10000 : ℝ) * (34 / 5)) ^ 5 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt hrho_pos) _) (by norm_num)
    linarith
  linarith

/-! ### Part 4: Optimized Rotating Bottom Bounds (Eqs. (16)--(17)) -/

private lemma rot_bottom_bounds (ρ B D0 : ℝ) (hρ : 0 < ρ) :
    ((∀ δ ∈ Set.Ioc (0 : ℝ) 1,
        δ * (1 / 2 - (rotAStar * Real.sqrt (3 / 8) / 48) * ρ * δ ^ (5 / 6 : ℝ)) ≤ B) →
      (5 / 22 : ℝ) * min 1 ((ρ / rotRho1) ^ (-(6 / 5 : ℝ))) ≤ B ∧
      min (5 / 22 : ℝ) ((116978 / 10000 : ℝ) * ρ ^ (-(6 / 5 : ℝ))) ≤ B) ∧
    ((∀ δ ∈ Set.Ioc (0 : ℝ) 1,
        δ ^ 2 * (1 / 2 - (rotAStar * Real.sqrt (3 / 8) / 12) * ρ * δ ^ (5 / 6 : ℝ)) ≤ D0) →
      (5 / 34 : ℝ) * min 1 ((ρ / rotRho2) ^ (-(12 / 5 : ℝ))) ≤ D0 ∧
      min (5 / 34 : ℝ) ((259655 / 10000 : ℝ) * ρ ^ (-(12 / 5 : ℝ))) ≤ D0) := by
  have hA := rotAStar_pos
  have hr1 := rotRho1_pos
  have hr2 := rotRho2_pos
  have hK1 : (rotAStar * Real.sqrt (3 / 8) / 48) * rotRho1 = 3 / 11 := by
    unfold rotRho1
    have hne : rotAStar * Real.sqrt (3 / 8) ≠ 0 := by positivity
    field_simp; ring
  have hK2 : (rotAStar * Real.sqrt (3 / 8) / 12) * rotRho2 = 6 / 17 := by
    unfold rotRho2
    have hne : rotAStar * Real.sqrt (3 / 8) ≠ 0 := by positivity
    field_simp; ring
  constructor
  · intro hB
    have hmain : (5 / 22 : ℝ) * min 1 ((ρ / rotRho1) ^ (-(6 / 5 : ℝ))) ≤ B := by
      rcases le_total ρ rotRho1 with hle | hge
      · have h1 : (5 / 22 : ℝ) ≤ B := by
          have h := hB 1 ⟨by norm_num, le_rfl⟩
          simp only [one_mul, Real.one_rpow, mul_one] at h
          have hK_nn : 0 ≤ rotAStar * Real.sqrt (3 / 8) / 48 := by positivity
          have : (rotAStar * Real.sqrt (3 / 8) / 48) * ρ ≤ 3 / 11 := by
            rw [← hK1]; exact mul_le_mul_of_nonneg_left hle hK_nn
          linarith
        have hmin : min (1 : ℝ) ((ρ / rotRho1) ^ (-(6 / 5 : ℝ))) ≤ 1 := min_le_left _ _
        linarith
      · set δ : ℝ := (ρ / rotRho1) ^ (-(6 / 5 : ℝ))
        have hq : 1 ≤ ρ / rotRho1 := (one_le_div hr1).mpr hge
        have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hρ hr1) _
        have hδ_le : δ ≤ 1 := by
          dsimp only [δ]
          rw [Real.rpow_neg (le_of_lt (div_pos hρ hr1))]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq (by norm_num))
        have hδ56 : δ ^ (5 / 6 : ℝ) = (ρ / rotRho1)⁻¹ := by
          dsimp only [δ]
          rw [← Real.rpow_mul (le_of_lt (div_pos hρ hr1))]
          rw [show -(6 / 5 : ℝ) * (5 / 6 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        have h := hB δ ⟨hδ_pos, hδ_le⟩
        rw [hδ56] at h
        have hprod : (rotAStar * Real.sqrt (3 / 8) / 48) * ρ * (ρ / rotRho1)⁻¹ = 3 / 11 := by
          rw [inv_div]
          have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
          calc (rotAStar * Real.sqrt (3 / 8) / 48) * ρ * (rotRho1 / ρ)
              = (rotAStar * Real.sqrt (3 / 8) / 48) * rotRho1 := by field_simp
            _ = 3 / 11 := hK1
        rw [hprod] at h
        have hmin : min (1 : ℝ) δ = δ := min_eq_right hδ_le
        rw [hmin]
        linarith
    refine ⟨hmain, ?_⟩
    have hsplit : (5 / 22 : ℝ) * min 1 ((ρ / rotRho1) ^ (-(6 / 5 : ℝ))) =
        min (5 / 22 : ℝ) (((5 / 22 : ℝ) * rotRho1 ^ (6 / 5 : ℝ)) * ρ ^ (-(6 / 5 : ℝ))) := by
      rw [mul_min_of_nonneg _ _ (by norm_num), mul_one,
        Real.div_rpow (le_of_lt hρ) (le_of_lt hr1),
        Real.rpow_neg (le_of_lt hr1), div_inv_eq_mul]
      ring_nf
    have hcmp : min (5 / 22 : ℝ) ((116978 / 10000 : ℝ) * ρ ^ (-(6 / 5 : ℝ))) ≤
        min (5 / 22 : ℝ) (((5 / 22 : ℝ) * rotRho1 ^ (6 / 5 : ℝ)) * ρ ^ (-(6 / 5 : ℝ))) :=
      min_le_min_left _ (mul_le_mul_of_nonneg_right rot_B_prefactor_le
        (Real.rpow_nonneg (le_of_lt hρ) _))
    linarith
  · intro hD
    have hmain : (5 / 34 : ℝ) * min 1 ((ρ / rotRho2) ^ (-(12 / 5 : ℝ))) ≤ D0 := by
      rcases le_total ρ rotRho2 with hle | hge
      · have h1 : (5 / 34 : ℝ) ≤ D0 := by
          have h := hD 1 ⟨by norm_num, le_rfl⟩
          simp only [one_pow, one_mul, Real.one_rpow, mul_one] at h
          have hK_nn : 0 ≤ rotAStar * Real.sqrt (3 / 8) / 12 := by positivity
          have : (rotAStar * Real.sqrt (3 / 8) / 12) * ρ ≤ 6 / 17 := by
            rw [← hK2]; exact mul_le_mul_of_nonneg_left hle hK_nn
          linarith
        have hmin : min (1 : ℝ) ((ρ / rotRho2) ^ (-(12 / 5 : ℝ))) ≤ 1 := min_le_left _ _
        linarith
      · set δ : ℝ := (ρ / rotRho2) ^ (-(6 / 5 : ℝ))
        have hq : 1 ≤ ρ / rotRho2 := (one_le_div hr2).mpr hge
        have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hρ hr2) _
        have hδ_le : δ ≤ 1 := by
          dsimp only [δ]
          rw [Real.rpow_neg (le_of_lt (div_pos hρ hr2))]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq (by norm_num))
        have hδ56 : δ ^ (5 / 6 : ℝ) = (ρ / rotRho2)⁻¹ := by
          dsimp only [δ]
          rw [← Real.rpow_mul (le_of_lt (div_pos hρ hr2))]
          rw [show -(6 / 5 : ℝ) * (5 / 6 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        have hδ2 : δ ^ 2 = (ρ / rotRho2) ^ (-(12 / 5 : ℝ)) := by
          dsimp only [δ]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (div_pos hρ hr2))]
          norm_num
        have h := hD δ ⟨hδ_pos, hδ_le⟩
        rw [hδ56, hδ2] at h
        have hprod : (rotAStar * Real.sqrt (3 / 8) / 12) * ρ * (ρ / rotRho2)⁻¹ = 6 / 17 := by
          rw [inv_div]
          have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
          calc (rotAStar * Real.sqrt (3 / 8) / 12) * ρ * (rotRho2 / ρ)
              = (rotAStar * Real.sqrt (3 / 8) / 12) * rotRho2 := by field_simp
            _ = 6 / 17 := hK2
        rw [hprod] at h
        have hδ2_le : (ρ / rotRho2) ^ (-(12 / 5 : ℝ)) ≤ 1 := by
          rw [← hδ2]; nlinarith
        rw [min_eq_right hδ2_le]
        linarith
    refine ⟨hmain, ?_⟩
    have hsplit : (5 / 34 : ℝ) * min 1 ((ρ / rotRho2) ^ (-(12 / 5 : ℝ))) =
        min (5 / 34 : ℝ) (((5 / 34 : ℝ) * rotRho2 ^ (12 / 5 : ℝ)) * ρ ^ (-(12 / 5 : ℝ))) := by
      rw [mul_min_of_nonneg _ _ (by norm_num), mul_one,
        Real.div_rpow (le_of_lt hρ) (le_of_lt hr2),
        Real.rpow_neg (le_of_lt hr2), div_inv_eq_mul]
      ring_nf
    have hcmp : min (5 / 34 : ℝ) ((259655 / 10000 : ℝ) * ρ ^ (-(12 / 5 : ℝ))) ≤
        min (5 / 34 : ℝ) (((5 / 34 : ℝ) * rotRho2 ^ (12 / 5 : ℝ)) * ρ ^ (-(12 / 5 : ℝ))) :=
      min_le_min_left _ (mul_le_mul_of_nonneg_right rot_D0_prefactor_le
        (Real.rpow_nonneg (le_of_lt hρ) _))
    linarith

/-! ### Part 5: Common Rotating IH1 Mean-Temperature Bound & Zhang Comparisons (Eq. (18)) -/

private lemma rot_mean_bound (ρ Θ H : ℝ)
    (hρ : (9081 / 1000 : ℝ) ≤ ρ) (_hH : 0 ≤ H) (hHΘ : H ≤ Θ)
    (hmaster : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      1 - δ ≤ Real.sqrt (2 * (Θ - H) / δ) + rotCStar * ρ * δ ^ (1 / 3 : ℝ) * H) :
    rotMeanLower ρ ≤ Θ := by
  have hρ_pos : 0 < ρ := by linarith
  have hC := rotCStar_pos
  have hpi_lo : (3.1415926535 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.1415926536 : ℝ) := by linarith [Real.pi_lt_d20]
  set d0 : ℝ := (5 / (2 * rotCStar)) ^ (3 / 4 : ℝ)
  have hd0_pos : 0 < d0 := by positivity
  set δ : ℝ := d0 * ρ ^ (-(3 / 4 : ℝ))
  have hδ_pos : 0 < δ := by positivity
  -- Verify δ ≤ 1/2 from ρ ≥ 9.081 (via ((2 d0)^{4/3})^6 = 5^9 π^3 / 108 < 9.081^6)
  have hδ_le : δ ≤ 1 / 2 := by
    have hpow6 : (2 * d0) ^ 8 < (9081 / 1000 : ℝ) ^ 6 := by
      have hd0_4 : d0 ^ 4 = (5 / (2 * rotCStar)) ^ 3 := by
        dsimp only [d0]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hd0_8 : d0 ^ 8 = (5 / (2 * rotCStar)) ^ 6 := by
        rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, hd0_4, ← pow_mul]
      rw [mul_pow, hd0_8, div_pow, mul_pow, rotCStar_pow6]
      have hpi3 : Real.pi ^ 3 < (3.1415926536 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hpi_hi (le_of_lt Real.pi_pos) (by norm_num)
      have hsimp : (2 : ℝ) ^ 8 * (5 ^ 6 / (2 ^ 6 * (432 / (125 * Real.pi ^ 3)))) =
          (5 ^ 9 / 108 : ℝ) * Real.pi ^ 3 := by
        have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp; ring
      rw [hsimp]
      have hnum : (5 ^ 9 / 108 : ℝ) * (3.1415926536 : ℝ) ^ 3 < (9081 / 1000 : ℝ) ^ 6 := by norm_num
      nlinarith
    have h2d0_le : 2 * d0 ≤ ρ ^ (3 / 4 : ℝ) := by
      have hρ6 : (9081 / 1000 : ℝ) ^ 6 ≤ ρ ^ 6 := pow_le_pow_left₀ (by norm_num) hρ 6
      have h8_eq : (ρ ^ (3 / 4 : ℝ)) ^ 8 = ρ ^ 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hρ_pos)]; norm_num
      by_contra hlt
      push Not at hlt
      have : (ρ ^ (3 / 4 : ℝ)) ^ 8 < (2 * d0) ^ 8 :=
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt hρ_pos) _) (by norm_num)
      linarith
    dsimp only [δ]
    rw [Real.rpow_neg (le_of_lt hρ_pos)]
    have hρ34 : 0 < ρ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hρ_pos _
    rw [← div_eq_mul_inv, div_le_iff₀ hρ34]
    linarith
  -- Apply master inequality at δ and eliminate H via Young: √(2x/δ) ≤ γ0 x + 1/(2 γ0 δ)
  have hm := hmaster δ ⟨hδ_pos, hδ_le⟩
  set γ0 : ℝ := rotCStar * ρ * δ ^ (1 / 3 : ℝ)
  have hγ0_pos : 0 < γ0 := by positivity
  have hyoung : Real.sqrt (2 * (Θ - H) / δ) ≤ γ0 * (Θ - H) + 1 / (2 * γ0 * δ) := by
    have hsub_nn : 0 ≤ Θ - H := sub_nonneg.mpr hHΘ
    have hsq_nn : 0 ≤ (γ0 * Real.sqrt (Θ - H) - 1 / Real.sqrt (2 * δ)) ^ 2 := sq_nonneg _
    have h2 : Real.sqrt (2 * (Θ - H) / δ) =
        2 * (γ0 * Real.sqrt (Θ - H)) * (1 / Real.sqrt (2 * δ)) / γ0 := by
      have hne : γ0 ≠ 0 := ne_of_gt hγ0_pos
      have h2δ : 0 < 2 * δ := by positivity
      have hsq2δ : Real.sqrt (2 * δ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2δ)
      have hrew : 2 * (Θ - H) / δ = 4 * (Θ - H) / (2 * δ) := by field_simp; ring
      rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      field_simp
    have hle1 : 2 * (γ0 * Real.sqrt (Θ - H)) * (1 / Real.sqrt (2 * δ)) ≤
        γ0 ^ 2 * (Θ - H) + 1 / (2 * δ) := by
      have h1 : (γ0 * Real.sqrt (Θ - H)) ^ 2 = γ0 ^ 2 * (Θ - H) := by
        rw [mul_pow, Real.sq_sqrt hsub_nn]
      have h2' : (1 / Real.sqrt (2 * δ)) ^ 2 = 1 / (2 * δ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    rw [h2, div_le_iff₀ hγ0_pos]
    have hrhs : (γ0 * (Θ - H) + 1 / (2 * γ0 * δ)) * γ0 = γ0 ^ 2 * (Θ - H) + 1 / (2 * δ) := by
      have hne : γ0 ≠ 0 := ne_of_gt hγ0_pos
      field_simp
    linarith
  have hΘ_ge : (1 - δ - 1 / (2 * γ0 * δ)) / γ0 ≤ Θ := by
    rw [div_le_iff₀ hγ0_pos]
    have : γ0 * (Θ - H) + γ0 * H = γ0 * Θ := by ring
    linarith
  -- Simplify (1 - δ - 1/(2 γ0 δ)) / γ0 = lead * ρ^{-3/4} - corr * ρ^{-3/2}
  have hγ0_eq : γ0 = rotCStar * d0 ^ (1 / 3 : ℝ) * ρ ^ (3 / 4 : ℝ) := by
    dsimp only [γ0, δ]
    rw [Real.mul_rpow (le_of_lt hd0_pos) (Real.rpow_nonneg (le_of_lt hρ_pos) _),
      ← Real.rpow_mul (le_of_lt hρ_pos)]
    have hρ_comb : ρ * ρ ^ (-(3 / 4 : ℝ) * (1 / 3 : ℝ)) = ρ ^ (3 / 4 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one ρ]
      rw [← Real.rpow_add hρ_pos]; norm_num
    calc rotCStar * ρ * (d0 ^ (1 / 3 : ℝ) * ρ ^ (-(3 / 4 : ℝ) * (1 / 3 : ℝ)))
        = rotCStar * d0 ^ (1 / 3 : ℝ) * (ρ * ρ ^ (-(3 / 4 : ℝ) * (1 / 3 : ℝ))) := by ring
      _ = rotCStar * d0 ^ (1 / 3 : ℝ) * ρ ^ (3 / 4 : ℝ) := by rw [hρ_comb]
  have h2γδ : 1 / (2 * γ0 * δ) = 1 / 5 := by
    rw [hγ0_eq]
    dsimp only [δ]
    have hρ_cancel : ρ ^ (3 / 4 : ℝ) * ρ ^ (-(3 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hρ_pos]; norm_num
    have hd0_43 : d0 ^ (1 / 3 : ℝ) * d0 = 5 / (2 * rotCStar) := by
      dsimp only [d0]
      conv_lhs => rhs; rw [← Real.rpow_one ((5 / (2 * rotCStar)) ^ (3 / 4 : ℝ))]
      rw [← Real.rpow_add (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    have hprod : 2 * (rotCStar * d0 ^ (1 / 3 : ℝ) * ρ ^ (3 / 4 : ℝ)) *
        (d0 * ρ ^ (-(3 / 4 : ℝ))) = 5 := by
      have hne : rotCStar ≠ 0 := ne_of_gt hC
      calc 2 * (rotCStar * d0 ^ (1 / 3 : ℝ) * ρ ^ (3 / 4 : ℝ)) * (d0 * ρ ^ (-(3 / 4 : ℝ)))
          = 2 * rotCStar * (d0 ^ (1 / 3 : ℝ) * d0) * (ρ ^ (3 / 4 : ℝ) * ρ ^ (-(3 / 4 : ℝ))) := by ring
        _ = 2 * rotCStar * (5 / (2 * rotCStar)) * 1 := by rw [hd0_43, hρ_cancel]
        _ = 5 := by field_simp
    rw [hprod]
  set lead : ℝ := 4 / (5 * rotCStar * d0 ^ (1 / 3 : ℝ))
  set corr : ℝ := d0 ^ (2 / 3 : ℝ) / rotCStar
  have hformula : (1 - δ - 1 / (2 * γ0 * δ)) / γ0 =
      lead * ρ ^ (-(3 / 4 : ℝ)) - corr * ρ ^ (-(3 / 2 : ℝ)) := by
    rw [h2γδ, hγ0_eq]
    have hρ34_ne : ρ ^ (3 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hρ_pos _)
    have hC_ne : rotCStar ≠ 0 := ne_of_gt hC
    have hd13_ne : d0 ^ (1 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hd0_pos _)
    have hinv34 : (ρ ^ (3 / 4 : ℝ))⁻¹ = ρ ^ (-(3 / 4 : ℝ)) := (Real.rpow_neg (le_of_lt hρ_pos) _).symm
    have hρ32 : ρ ^ (-(3 / 4 : ℝ)) / ρ ^ (3 / 4 : ℝ) = ρ ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_sub hρ_pos]; norm_num
    have hd23 : d0 / d0 ^ (1 / 3 : ℝ) = d0 ^ (2 / 3 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one d0]
      rw [← Real.rpow_sub hd0_pos]; norm_num
    dsimp only [δ, lead, corr]
    rw [show 1 - d0 * ρ ^ (-(3 / 4 : ℝ)) - 1 / 5 = 4 / 5 - d0 * ρ ^ (-(3 / 4 : ℝ)) by ring,
      sub_div]
    have ht1 : (4 / 5 : ℝ) / (rotCStar * d0 ^ (1 / 3 : ℝ) * ρ ^ (3 / 4 : ℝ)) =
        (4 / (5 * rotCStar * d0 ^ (1 / 3 : ℝ))) * ρ ^ (-(3 / 4 : ℝ)) := by
      rw [← hinv34]; field_simp
    have ht2 : d0 * ρ ^ (-(3 / 4 : ℝ)) / (rotCStar * d0 ^ (1 / 3 : ℝ) * ρ ^ (3 / 4 : ℝ)) =
        d0 ^ (2 / 3 : ℝ) / rotCStar * ρ ^ (-(3 / 2 : ℝ)) := by
      rw [← hρ32, ← hd23]; field_simp
    rw [ht1, ht2]
  -- Certify lead > 0.83697 and corr < 2.73646 via exact powers in π
  have hlead : (83697 / 100000 : ℝ) ≤ lead := by
    have hlead_pos : 0 < lead := by positivity
    have hlead8 : lead ^ 8 = (2 : ℝ) ^ 14 * Real.pi ^ 3 / (5 ^ 7 * 27) := by
      dsimp only [lead, d0]
      rw [← Real.rpow_mul (by positivity), show (3 / 4 : ℝ) * (1 / 3 : ℝ) = 1 / 4 by norm_num]
      have hpow : ((5 / (2 * rotCStar)) ^ (1 / 4 : ℝ)) ^ 8 = (5 / (2 * rotCStar)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [div_pow, mul_pow, mul_pow, hpow, div_pow, mul_pow]
      have hrew : (4 : ℝ) ^ 8 / ((5 : ℝ) ^ 8 * rotCStar ^ 8 * ((5 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 * rotCStar ^ 2))) =
          (4 : ℝ) ^ 8 * (2 : ℝ) ^ 2 / ((5 : ℝ) ^ 10 * rotCStar ^ 6) := by
        have : rotCStar ≠ 0 := ne_of_gt hC
        field_simp
      rw [hrew, rotCStar_pow6]
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp
      norm_num
    have hpow8 : (83697 / 100000 : ℝ) ^ 8 ≤ lead ^ 8 := by
      rw [hlead8]
      have hpi3 : (3.1415926535 : ℝ) ^ 3 ≤ Real.pi ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (le_of_lt hpi_lo) 3
      have hnum : (83697 / 100000 : ℝ) ^ 8 ≤
          (2 : ℝ) ^ 14 * (3.1415926535 : ℝ) ^ 3 / (5 ^ 7 * 27) := by norm_num
      nlinarith
    by_contra hlt
    push Not at hlt
    have : lead ^ 8 < (83697 / 100000 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hlt (le_of_lt hlead_pos) (by norm_num)
    linarith
  have hcorr : corr ≤ (273646 / 100000 : ℝ) := by
    have hcorr_pos : 0 < corr := by positivity
    have hcorr4 : corr ^ 4 = (3125 / 1728 : ℝ) * Real.pi ^ 3 := by
      dsimp only [corr, d0]
      rw [← Real.rpow_mul (by positivity), show (3 / 4 : ℝ) * (2 / 3 : ℝ) = 1 / 2 by norm_num,
        div_pow]
      have hpow : ((5 / (2 * rotCStar)) ^ (1 / 2 : ℝ)) ^ 4 = (5 / (2 * rotCStar)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hpow, div_pow, mul_pow]
      have hrew : (5 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 * rotCStar ^ 2) / rotCStar ^ 4 =
          (25 / 4 : ℝ) / rotCStar ^ 6 := by
        have : rotCStar ≠ 0 := ne_of_gt hC
        field_simp; norm_num
      rw [hrew, rotCStar_pow6]
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp
      norm_num
    have hpow4 : corr ^ 4 ≤ (273646 / 100000 : ℝ) ^ 4 := by
      rw [hcorr4]
      have hpi3 : Real.pi ^ 3 ≤ (3.1415926536 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt Real.pi_pos) (le_of_lt hpi_hi) 3
      have hnum : (3125 / 1728 : ℝ) * (3.1415926536 : ℝ) ^ 3 ≤ (273646 / 100000 : ℝ) ^ 4 := by
        norm_num
      nlinarith
    by_contra hlt
    push Not at hlt
    have : (273646 / 100000 : ℝ) ^ 4 < corr ^ 4 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  rw [hformula] at hΘ_ge
  unfold rotMeanLower
  have h1 : (83697 / 100000 : ℝ) * ρ ^ (-(3 / 4 : ℝ)) ≤ lead * ρ ^ (-(3 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_right hlead (Real.rpow_nonneg (le_of_lt hρ_pos) _)
  have h2 : corr * ρ ^ (-(3 / 2 : ℝ)) ≤ (273646 / 100000 : ℝ) * ρ ^ (-(3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hcorr (Real.rpow_nonneg (le_of_lt hρ_pos) _)
  linarith

private lemma rot_beats_zhang_large (ρ : ℝ) (hρ : (1918 / 100 : ℝ) ≤ ρ) :
    zhangLargeRho ρ < rotMeanLower ρ := by
  have hρ_pos : 0 < ρ := by linarith
  have hρ34 : (1918 / 100 : ℝ) ^ (3 / 4 : ℝ) ≤ ρ ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hρ (by norm_num)
  have hnum : (122446 / 100000 : ℝ) < (17707 / 100000 : ℝ) * (1918 / 100 : ℝ) ^ (3 / 4 : ℝ) := by
    have h4 : (122446 / 100000 : ℝ) ^ 4 <
        ((17707 / 100000 : ℝ) * (1918 / 100 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((1918 / 100 : ℝ) ^ (3 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hle
    push Not at hle
    have : ((17707 / 100000 : ℝ) * (1918 / 100 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤
        (122446 / 100000 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hle 4
    linarith
  have hstrict : (122446 / 100000 : ℝ) < (17707 / 100000 : ℝ) * ρ ^ (3 / 4 : ℝ) := by
    linarith
  have hmul := mul_lt_mul_of_pos_right hstrict (Real.rpow_pos_of_pos hρ_pos (-(3 / 2 : ℝ)))
  have hadd : ρ ^ (3 / 4 : ℝ) * ρ ^ (-(3 / 2 : ℝ)) = ρ ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hρ_pos]; norm_num
  rw [mul_assoc, hadd] at hmul
  unfold zhangLargeRho rotMeanLower
  linarith

private lemma rot_beats_zhang_intermediate (ρ : ℝ) (hρ : (1433 / 100 : ℝ) ≤ ρ) :
    zhangIntermediate ρ < rotMeanLower ρ := by
  have hρ_pos : 0 < ρ := by linarith
  set u : ℝ := ρ ^ (-(3 / 28 : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hρ_pos _
  set u0 : ℝ := 15037 / 20000
  -- Check u ≤ u0 (via 14.33^3 * u0^28 > 1)
  have hu_le : u ≤ u0 := by
    have h28 : u ^ 28 = ρ ^ (-(3 : ℝ)) := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hρ_pos)]
      norm_num
    have hρ3 : (1433 / 100 : ℝ) ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (by norm_num) hρ 3
    have hnum : (1 : ℝ) ≤ (1433 / 100 : ℝ) ^ 3 * u0 ^ 28 := by norm_num [u0]
    have hu28_le : u ^ 28 ≤ u0 ^ 28 := by
      rw [h28, Real.rpow_neg (le_of_lt hρ_pos), show (ρ ^ (3 : ℝ)) = ρ ^ 3 by norm_cast]
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      have h1 : (1433 / 100 : ℝ) ^ 3 * u0 ^ 28 ≤ ρ ^ 3 * u0 ^ 28 :=
        mul_le_mul_of_nonneg_right hρ3 (by dsimp only [u0]; positivity)
      exact le_trans hnum h1
    by_contra hlt
    push Not at hlt
    have : u0 ^ 28 < u ^ 28 := pow_lt_pow_left₀ hlt (by dsimp only [u0]; norm_num) (by norm_num)
    linarith
  -- Factor rotMeanLower ρ - zhangIntermediate ρ = u^7 * P(u)
  let P : ℝ → ℝ := fun t =>
    (83697 / 100000 : ℝ) - (1132 / 1000 : ℝ) * t +
      (1606 / 1000 : ℝ) * t ^ 5 - (273646 / 100000 : ℝ) * t ^ 7
  have hfactor : rotMeanLower ρ - zhangIntermediate ρ = u ^ 7 * P u := by
    have hu7 : u ^ 7 = ρ ^ (-(3 / 4 : ℝ)) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hρ_pos)]; norm_num
    have hu8 : u ^ 8 = ρ ^ (-(6 / 7 : ℝ)) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hρ_pos)]; norm_num
    have hu12 : u ^ 12 = ρ ^ (-(9 / 7 : ℝ)) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hρ_pos)]; norm_num
    have hu14 : u ^ 14 = ρ ^ (-(3 / 2 : ℝ)) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hρ_pos)]; norm_num
    unfold rotMeanLower zhangIntermediate
    dsimp only [P]
    rw [← hu7, ← hu8, ← hu12, ← hu14]
    ring
  -- P is antitone on [0, 1] because P'(t) < 0 on [0, 1]
  have hP_anti : AntitoneOn P (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · dsimp only [P]; fun_prop
    · dsimp only [P]; fun_prop
    · intro t ht
      rw [interior_Icc] at ht
      have hderiv : HasDerivAt P
          (-(1132 / 1000 : ℝ) + (803 / 100 : ℝ) * t ^ 4 - (1915522 / 100000 : ℝ) * t ^ 6) t := by
        have h := (((hasDerivAt_const t (83697 / 100000 : ℝ)).sub
          ((hasDerivAt_id t).const_mul (1132 / 1000 : ℝ))).add
          ((hasDerivAt_pow 5 t).const_mul (1606 / 1000 : ℝ))).sub
          ((hasDerivAt_pow 7 t).const_mul (273646 / 100000 : ℝ))
        convert h using 1
        · ext s; dsimp only [P]; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
        · norm_num; ring
      rw [hderiv.deriv]
      set x : ℝ := t ^ 2
      have hx0 : 0 ≤ x := sq_nonneg t
      have hx1 : x ≤ 1 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 = x ^ 2 := by dsimp only [x]; ring
      have ht6 : t ^ 6 = x ^ 3 := by dsimp only [x]; ring
      rw [ht4, ht6]
      have hsq1 : 0 ≤ 19 * x * (x - 7 / 25) ^ 2 := by positivity
      have hsq2 : 0 ≤ (261 / 100 : ℝ) * (x - 7 / 25) ^ 2 := by positivity
      have hcube : 0 ≤ (15522 / 100000 : ℝ) * x ^ 3 := by positivity
      nlinarith
  have hPu0_pos : 0 < P u0 := by dsimp only [P, u0]; norm_num
  have hPu_pos : 0 < P u :=
    lt_of_lt_of_le hPu0_pos
      (hP_anti ⟨le_of_lt hu_pos, le_trans hu_le (by dsimp only [u0]; norm_num)⟩
        ⟨by dsimp only [u0]; norm_num, by dsimp only [u0]; norm_num⟩ hu_le)
  have hdiff : 0 < rotMeanLower ρ - zhangIntermediate ρ := by
    rw [hfactor]; exact mul_pos (pow_pos hu_pos 7) hPu_pos
  linarith

/-! ### Main Theorem -/

/-- Theorem 2 (Rotation-Dependent Bottom and Mean-Temperature Bounds at `Pr = ∞`, Section 5,
Eqs. (16)--(22)). -/
theorem thm2_rotating_bounds_and_nhqg_upgrade :
    (∀ (R Ω k ℓ : ℝ) (Upar Uperp phat W T : ℂ),
      0 < k → 0 < ℓ → 0 < Ω →
      let μ : ℝ := k ^ 2 + ℓ ^ 2
      Complex.I * (k : ℂ) * Upar + (ℓ : ℂ) * W = 0 →
      (μ : ℂ) * Upar - (Ω : ℂ) * Uperp = -(Complex.I * (k : ℂ) * phat) →
      (μ : ℂ) * Uperp + (Ω : ℂ) * Upar = 0 →
      (μ : ℂ) * W = (ℓ : ℂ) * phat + (R : ℂ) * T →
      W = (rotStokesMultiplier R Ω k ℓ : ℂ) * T) ∧
    (∀ (R Ω k ℓ : ℝ), 0 ≤ R → 0 < Ω → 0 < k → 0 < ℓ →
      rotStokesMultiplier R Ω k ℓ / k ≤
        ((2 : ℝ) ^ (2 / 3 : ℝ) / 3) * (R * Ω ^ (-(4 / 3 : ℝ))) * k * ℓ ^ (-(4 / 3 : ℝ))) ∧
    (∀ (ρ k ℓ : ℝ), 0 ≤ ρ → 0 < k → 0 < ℓ →
      nhqgMultiplier ρ k ℓ / k ≤
        ((2 : ℝ) ^ (2 / 3 : ℝ) / 3) * ρ * k * ℓ ^ (-(4 / 3 : ℝ))) ∧
    (∀ (r : ℝ), 0 < r →
      2 * (∑' j : ℕ, min ((((j + 1 : ℕ) : ℝ) * Real.pi * r) ^ 2) 1 /
        (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (8 / 3 : ℝ)) ≤
        (36 / (5 * Real.pi)) * r ^ (5 / 3 : ℝ)) ∧
    (∀ (ρ B D0 : ℝ), 0 < ρ →
      ((∀ δ ∈ Set.Ioc (0 : ℝ) 1,
          δ * (1 / 2 - (rotAStar * Real.sqrt (3 / 8) / 48) * ρ * δ ^ (5 / 6 : ℝ)) ≤ B) →
        (5 / 22 : ℝ) * min 1 ((ρ / rotRho1) ^ (-(6 / 5 : ℝ))) ≤ B ∧
        min (5 / 22 : ℝ) ((116978 / 10000 : ℝ) * ρ ^ (-(6 / 5 : ℝ))) ≤ B) ∧
      ((∀ δ ∈ Set.Ioc (0 : ℝ) 1,
          δ ^ 2 * (1 / 2 - (rotAStar * Real.sqrt (3 / 8) / 12) * ρ * δ ^ (5 / 6 : ℝ)) ≤ D0) →
        (5 / 34 : ℝ) * min 1 ((ρ / rotRho2) ^ (-(12 / 5 : ℝ))) ≤ D0 ∧
        min (5 / 34 : ℝ) ((259655 / 10000 : ℝ) * ρ ^ (-(12 / 5 : ℝ))) ≤ D0)) ∧
    (∀ (ρ Θ H : ℝ), (9081 / 1000 : ℝ) ≤ ρ → 0 ≤ H → H ≤ Θ →
      (∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
        1 - δ ≤ Real.sqrt (2 * (Θ - H) / δ) + rotCStar * ρ * δ ^ (1 / 3 : ℝ) * H) →
      rotMeanLower ρ ≤ Θ) ∧
    (∀ ρ : ℝ, (1918 / 100 : ℝ) ≤ ρ → zhangLargeRho ρ < rotMeanLower ρ) ∧
    (∀ ρ : ℝ, (1433 / 100 : ℝ) ≤ ρ → zhangIntermediate ρ < rotMeanLower ρ) :=
  ⟨rot_stokes_elimination, rot_stokes_mult_bound, nhqg_mult_bound, rot_series_bound,
    rot_bottom_bounds, rot_mean_bound, rot_beats_zhang_large, rot_beats_zhang_intermediate⟩

end GoluskinBottomHeatLoss
