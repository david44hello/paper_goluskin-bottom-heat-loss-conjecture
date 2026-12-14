/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import GoluskinBottomHeatLoss.Core

/-!
# Clamped Fourth-Order Stokes Mode ODE and Sharp `L^∞` Interpolation (Section 3.4)

Unconditional pure-Mathlib proof of `sec3_4_clamped_biharmonic_interpolation`:
1. Exact polynomial integrals: `∫_0^1 z³(1-z)³/3 = 1/420`, moment identities for `4 - 6x`,
   and `∫_0^1 (-y(1-y)²)² = 1/105`;
2. Sharp clamped Poincaré inequality `‖v‖₂² ≤ (1/420) ‖v''‖₂²` via orthogonal projection of
   `(z - y)_+` off `span{1, y}`;
3. Exact Taylor-remainder identity with kernel `K_T(y) = -y(1-y)²` yielding `√420 A ≤ F` and
   `|v''(z)| ≤ √2 (1 + 2/√105) A^{3/4} F^{1/4}` on `[0, 1]`;
4. Energy bounds `A ≤ M_k / 2`, `F ≤ 3 k² M_k`, exact wavenumber `k`-cancellation, and `β = 2`
   wall-velocity bound `|v(z)| ≤ (z²/2) Bnd`.
-/

@[expose] public section

namespace GoluskinBottomHeatLoss

open scoped BigOperators
open MeasureTheory

/-! ### Part 1: Elementary `L^2(0, 1)` Cauchy--Schwarz and Minkowski Helpers -/

private lemma integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.uIcc a b)) (hg : ContinuousOn g (Set.uIcc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, (f x) ^ 2) * (∫ x in a..b, (g x) ^ 2) := by
  have hf2 : IntervalIntegrable (fun x => (f x) ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable
  have hg2 : IntervalIntegrable (fun x => (g x) ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable
  have hfg : IntervalIntegrable (fun x => f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable
  have hquad : ∀ t : ℝ, 0 ≤
      (∫ x in a..b, (f x) ^ 2) * t ^ 2 + 2 * (∫ x in a..b, f x * g x) * t +
        (∫ x in a..b, (g x) ^ 2) := by
    intro t
    have hpt : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have hexp : (∫ x in a..b, (t * f x + g x) ^ 2) =
        (∫ x in a..b, (f x) ^ 2) * t ^ 2 + 2 * (∫ x in a..b, f x * g x) * t +
          (∫ x in a..b, (g x) ^ 2) := by
      have h1 : ∀ x : ℝ, (t * f x + g x) ^ 2 =
          (t ^ 2) * (f x) ^ 2 + (2 * t) * (f x * g x) + (g x) ^ 2 := fun x => by ring
      simp_rw [h1]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
      · simp only [intervalIntegral.integral_const_mul]
        ring
      · exact hf2.const_mul _
      · exact hfg.const_mul _
      · exact (hf2.const_mul _).add (hfg.const_mul _)
      · exact hg2
    linarith
  set A := ∫ x in a..b, (f x) ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, (g x) ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  by_cases hA0 : A = 0
  · by_contra hgt
    push Not at hgt
    have hBne : B ≠ 0 := by
      intro hB0; rw [hA0, hB0] at hgt; norm_num at hgt
    have hq := hquad (-(C + 1) / (2 * B))
    rw [hA0] at hq
    have hsimp : 0 * (-(C + 1) / (2 * B)) ^ 2 + 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
      field_simp
      ring
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hq := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp
      ring
    rw [hsimp, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

private lemma abs_integral_mul_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.uIcc a b)) (hg : ContinuousOn g (Set.uIcc a b)) :
    |∫ x in a..b, f x * g x| ≤
      Real.sqrt (∫ x in a..b, (f x) ^ 2) * Real.sqrt (∫ x in a..b, (g x) ^ 2) := by
  have hcs := integral_mul_le_sqrt_mul_sqrt hab hf hg
  have h1 : 0 ≤ ∫ x in a..b, (f x) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have h2 : 0 ≤ ∫ x in a..b, (g x) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hrhs : 0 ≤ Real.sqrt (∫ x in a..b, (f x) ^ 2) * Real.sqrt (∫ x in a..b, (g x) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : |∫ x in a..b, f x * g x| ^ 2 ≤
      (Real.sqrt (∫ x in a..b, (f x) ^ 2) * Real.sqrt (∫ x in a..b, (g x) ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    exact hcs
  nlinarith [abs_nonneg (∫ x in a..b, f x * g x)]

private lemma l2_add_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (f x + g x) ^ 2) ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2) +
        Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
  have hf2 : IntervalIntegrable (fun x => (f x) ^ 2) volume 0 1 := (hf.pow 2).intervalIntegrable _ _
  have hg2 : IntervalIntegrable (fun x => (g x) ^ 2) volume 0 1 := (hg.pow 2).intervalIntegrable _ _
  have hfg : IntervalIntegrable (fun x => f x * g x) volume 0 1 := (hf.mul hg).intervalIntegrable _ _
  have hexp : (∫ x in (0 : ℝ)..1, (f x + g x) ^ 2) =
      (∫ x in (0 : ℝ)..1, (f x) ^ 2) + 2 * (∫ x in (0 : ℝ)..1, f x * g x) +
        (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
    have hpt : ∀ x, (f x + g x) ^ 2 = (f x) ^ 2 + 2 * (f x * g x) + (g x) ^ 2 := fun x => by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul]
    · exact hf2
    · exact hfg.const_mul 2
    · exact hf2.add (hfg.const_mul 2)
    · exact hg2
  have hcs := abs_integral_mul_le (by norm_num : (0 : ℝ) ≤ 1) hf.continuousOn hg.continuousOn
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..1, (f x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..1, (g x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  have hle : (∫ x in (0 : ℝ)..1, (f x + g x) ^ 2) ≤
      (Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2) +
        Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2)) ^ 2 := by
    rw [hexp]
    have hsq : (Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2) +
        Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2)) ^ 2 =
        (∫ x in (0 : ℝ)..1, (f x) ^ 2) +
        2 * (Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2) *
          Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2)) +
        (∫ x in (0 : ℝ)..1, (g x) ^ 2) := by
      rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
      ring
    linarith [le_abs_self (∫ x in (0 : ℝ)..1, f x * g x)]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hle⟩

private lemma eq_zero_of_integral_sq_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : (∫ x in (0 : ℝ)..1, (f x) ^ 2) = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < (f x) ^ 2 := sq_pos_of_ne_zero hne
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, (f t) ^ 2 := by
    apply intervalIntegral.integral_pos (by norm_num) (hf.pow 2).continuousOn
    · intro t _; exact sq_nonneg _
    · exact ⟨x, hx, hpos⟩
  linarith

/-! ### Part 2: Exact Polynomial Integrals (Section 3.4) -/

private lemma clamped_poly_integrals :
    (∫ z in (0 : ℝ)..1, clampedResidual z) = 1 / 420 ∧
    (∫ x in (0 : ℝ)..1, (4 - 6 * x)) = 1 ∧
    (∫ x in (0 : ℝ)..1, x * (4 - 6 * x)) = 0 ∧
    (∫ x in (0 : ℝ)..1, (4 - 6 * x) ^ 2) = 4 ∧
    (∫ y in (0 : ℝ)..1, (clampedTaylorKernel y) ^ 2) = 1 / 105 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ∫_0^1 z³(1-z)³/3 = 1/420
    let F : ℝ → ℝ := fun z =>
      z ^ 4 / 12 - (3 / 15 : ℝ) * z ^ 5 + z ^ 6 / 6 - z ^ 7 / 21
    have hF : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (clampedResidual z) z := by
      intro z _
      unfold clampedResidual
      convert ((((hasDerivAt_pow 4 z).div_const 12).sub
        ((hasDerivAt_pow 5 z).const_mul (3 / 15 : ℝ))).add
        ((hasDerivAt_pow 6 z).div_const 6)).sub
        ((hasDerivAt_pow 7 z).div_const 21) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by unfold clampedResidual; fun_prop : Continuous clampedResidual).intervalIntegrable 0 1)]
    dsimp only [F]
    norm_num
  · -- ∫_0^1 (4 - 6x) = 1
    let F : ℝ → ℝ := fun x => 4 * x - 3 * x ^ 2
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (4 - 6 * x) x := by
      intro x _
      have h := ((hasDerivAt_id x).const_mul 4).sub ((hasDerivAt_pow 2 x).const_mul 3)
      convert h using 1
      · ext t; dsimp only [F]; simp only [Pi.sub_apply, id_eq]
      · norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun x : ℝ => 4 - 6 * x).intervalIntegrable 0 1)]
    dsimp only [F]; norm_num
  · -- ∫_0^1 x(4 - 6x) = 0
    let F : ℝ → ℝ := fun x => 2 * x ^ 2 - 2 * x ^ 3
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (x * (4 - 6 * x)) x := by
      intro x _
      convert ((hasDerivAt_pow 2 x).const_mul 2).sub ((hasDerivAt_pow 3 x).const_mul 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun x : ℝ => x * (4 - 6 * x)).intervalIntegrable 0 1)]
    dsimp only [F]; norm_num
  · -- ∫_0^1 (4 - 6x)² = 4
    let F : ℝ → ℝ := fun x => 16 * x - 24 * x ^ 2 + 12 * x ^ 3
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((4 - 6 * x) ^ 2) x := by
      intro x _
      have h := (((hasDerivAt_id x).const_mul 16).sub ((hasDerivAt_pow 2 x).const_mul 24)).add
        ((hasDerivAt_pow 3 x).const_mul 12)
      convert h using 1
      · ext t; dsimp only [F]; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
      · norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun x : ℝ => (4 - 6 * x) ^ 2).intervalIntegrable 0 1)]
    dsimp only [F]; norm_num
  · -- ∫_0^1 (-y(1-y)²)² = 1/105
    let F : ℝ → ℝ := fun y =>
      y ^ 3 / 3 - y ^ 4 + (6 / 5 : ℝ) * y ^ 5 - (2 / 3 : ℝ) * y ^ 6 + y ^ 7 / 7
    have hF : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((clampedTaylorKernel y) ^ 2) y := by
      intro y _
      unfold clampedTaylorKernel
      convert (((((hasDerivAt_pow 3 y).div_const 3).sub (hasDerivAt_pow 4 y)).add
        ((hasDerivAt_pow 5 y).const_mul (6 / 5 : ℝ))).sub
        ((hasDerivAt_pow 6 y).const_mul (2 / 3 : ℝ))).add
        ((hasDerivAt_pow 7 y).div_const 7) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by unfold clampedTaylorKernel; fun_prop :
        Continuous fun y : ℝ => (clampedTaylorKernel y) ^ 2).intervalIntegrable 0 1)]
    dsimp only [F]; norm_num

/-! ### Part 3: Sharp Clamped Poincaré Bound (`1 / 420`) -/

private lemma clamped_repr {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (hv0 : v 0 = 0) (hdv0 : deriv v 0 = 0) (z : ℝ) :
    v z = ∫ y in (0 : ℝ)..z, (z - y) * deriv (deriv v) y := by
  have hd1 : Differentiable ℝ v := hv.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv v) :=
    (hv.iterate_deriv' 1 1).differentiable (by decide)
  have hc2 : Continuous (deriv (deriv v)) := by
    have h := (hv.continuous_iteratedDeriv 2 le_rfl)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  let G : ℝ → ℝ := fun y => (z - y) * deriv v y + v y
  have hG : ∀ y ∈ Set.uIcc (0 : ℝ) z, HasDerivAt G ((z - y) * deriv (deriv v) y) y := by
    intro y _
    have h1 : HasDerivAt (fun t => z - t) (-1) y := by
      convert (hasDerivAt_const y z).sub (hasDerivAt_id y) using 1
      · ext t; simp
      · norm_num
    have h2 : HasDerivAt (deriv v) (deriv (deriv v) y) y := (hd2 y).hasDerivAt
    have h3 : HasDerivAt v (deriv v y) y := (hd1 y).hasDerivAt
    convert (h1.mul h2).add h3 using 1
    ring
  have hint : IntervalIntegrable (fun y => (z - y) * deriv (deriv v) y) volume 0 z :=
    ((continuous_const.sub continuous_id).mul hc2).intervalIntegrable 0 z
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  dsimp only [G] at hftc
  rw [hftc, hv0, hdv0]
  ring

private lemma clamped_orthogonality {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hdv0 : deriv v 0 = 0) (hdv1 : deriv v 1 = 0) :
    (∫ y in (0 : ℝ)..1, deriv (deriv v) y) = 0 ∧
    (∫ y in (0 : ℝ)..1, y * deriv (deriv v) y) = 0 := by
  have hd1 : Differentiable ℝ v := hv.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv v) :=
    (hv.iterate_deriv' 1 1).differentiable (by decide)
  have hc2 : Continuous (deriv (deriv v)) := by
    have h := (hv.continuous_iteratedDeriv 2 le_rfl)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  constructor
  · have hF : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (deriv v) (deriv (deriv v) y) y :=
      fun y _ => (hd2 y).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc2.intervalIntegrable 0 1), hdv1, hdv0,
      sub_self]
  · let G : ℝ → ℝ := fun y => y * deriv v y - v y
    have hG : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (y * deriv (deriv v) y) y := by
      intro y _
      have h := ((hasDerivAt_id y).mul (hd2 y).hasDerivAt).sub (hd1 y).hasDerivAt
      convert h using 1
      · ext t; dsimp only [G]; simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
      · simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((continuous_id.mul hc2).intervalIntegrable 0 1)]
    dsimp only [G]
    rw [hv0, hv1, hdv0, hdv1]
    ring

private lemma clamped_residual_integral (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let α : ℝ := 2 * z ^ 2 - z ^ 3
    let β : ℝ := -3 * z ^ 2 + 2 * z ^ 3
    (∫ y in (0 : ℝ)..1, (max 0 (z - y) - α - β * y) ^ 2) = clampedResidual z := by
  intro α β
  have hcont : Continuous (fun y : ℝ => (max 0 (z - y) - α - β * y) ^ 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 z) (hcont.intervalIntegrable z 1)]
  -- On [0, z], max 0 (z - y) = z - y
  have hI1 : (∫ y in (0 : ℝ)..z, (max 0 (z - y) - α - β * y) ^ 2) =
      ∫ y in (0 : ℝ)..z, ((z - α) - (1 + β) * y) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hyz : y ≤ z := by
      rw [Set.uIcc_of_le hz.1] at hy; exact hy.2
    dsimp only
    rw [max_eq_right (sub_nonneg.mpr hyz)]
    ring
  -- On [z, 1], max 0 (z - y) = 0
  have hI2 : (∫ y in z..1, (max 0 (z - y) - α - β * y) ^ 2) =
      ∫ y in z..1, (-α - β * y) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hzy : z ≤ y := by
      rw [Set.uIcc_of_le hz.2] at hy; exact hy.1
    dsimp only
    rw [max_eq_left (sub_nonpos.mpr hzy)]
    ring
  rw [hI1, hI2]
  -- Evaluate both polynomial integrals via FTC
  let F1 : ℝ → ℝ := fun y =>
    (z - α) ^ 2 * y - (z - α) * (1 + β) * y ^ 2 + (1 + β) ^ 2 * y ^ 3 / 3
  have hF1 : ∀ y ∈ Set.uIcc (0 : ℝ) z, HasDerivAt F1 (((z - α) - (1 + β) * y) ^ 2) y := by
    intro y _
    have h := (((hasDerivAt_id y).const_mul ((z - α) ^ 2)).sub
      ((hasDerivAt_pow 2 y).const_mul ((z - α) * (1 + β)))).add
      (((hasDerivAt_pow 3 y).const_mul ((1 + β) ^ 2)).div_const 3)
    convert h using 1
    · ext t; dsimp only [F1]; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · norm_num; ring
  let F2 : ℝ → ℝ := fun y => α ^ 2 * y + α * β * y ^ 2 + β ^ 2 * y ^ 3 / 3
  have hF2 : ∀ y ∈ Set.uIcc z 1, HasDerivAt F2 ((-α - β * y) ^ 2) y := by
    intro y _
    have h := (((hasDerivAt_id y).const_mul (α ^ 2)).add
      ((hasDerivAt_pow 2 y).const_mul (α * β))).add
      (((hasDerivAt_pow 3 y).const_mul (β ^ 2)).div_const 3)
    convert h using 1
    · ext t; dsimp only [F2]; simp only [Pi.add_apply, id_eq]
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF1
        ((by fun_prop : Continuous fun y : ℝ => ((z - α) - (1 + β) * y) ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF2
        ((by fun_prop : Continuous fun y : ℝ => (-α - β * y) ^ 2).intervalIntegrable _ _)]
  dsimp only [F1, F2, α, β, clampedResidual]
  ring

private lemma clamped_poincare (v : ℝ → ℝ) (hv : ContDiff ℝ 2 v)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hdv0 : deriv v 0 = 0) (hdv1 : deriv v 1 = 0) :
    (∫ z in (0 : ℝ)..1, (v z) ^ 2) ≤
      (1 / 420) * ∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2 := by
  have hc0 : Continuous v := hv.continuous
  have hc2 : Continuous (deriv (deriv v)) := by
    have h := (hv.continuous_iteratedDeriv 2 le_rfl)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  obtain ⟨horth0, horth1⟩ := clamped_orthogonality hv hv0 hv1 hdv0 hdv1
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (v z) ^ 2 ≤ clampedResidual z * ∫ y in (0 : ℝ)..1, (deriv (deriv v) y) ^ 2 := by
    intro z hz
    set α : ℝ := 2 * z ^ 2 - z ^ 3
    set β : ℝ := -3 * z ^ 2 + 2 * z ^ 3
    set K : ℝ → ℝ := fun y => max 0 (z - y) - α - β * y
    have hK_cont : Continuous K := by dsimp only [K]; fun_prop
    have hvz_eq : v z = ∫ y in (0 : ℝ)..1, K y * deriv (deriv v) y := by
      have hsplit : (∫ y in (0 : ℝ)..1, max 0 (z - y) * deriv (deriv v) y) =
          ∫ y in (0 : ℝ)..z, (z - y) * deriv (deriv v) y := by
        have hm : Continuous (fun y : ℝ => max 0 (z - y) * deriv (deriv v) y) := by fun_prop
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hm.intervalIntegrable 0 z) (hm.intervalIntegrable z 1)]
        have hleft : (∫ y in (0 : ℝ)..z, max 0 (z - y) * deriv (deriv v) y) =
            ∫ y in (0 : ℝ)..z, (z - y) * deriv (deriv v) y := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [Set.uIcc_of_le hz.1] at hy
          dsimp only
          rw [max_eq_right (sub_nonneg.mpr hy.2)]
        have hright : (∫ y in z..1, max 0 (z - y) * deriv (deriv v) y) = 0 := by
          have : (∫ y in z..1, max 0 (z - y) * deriv (deriv v) y) = ∫ _y in z..1, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro y hy
            rw [Set.uIcc_of_le hz.2] at hy
            dsimp only
            rw [max_eq_left (sub_nonpos.mpr hy.1), zero_mul]
          rw [this, intervalIntegral.integral_zero]
        rw [hleft, hright, add_zero]
      have hK_exp : (∫ y in (0 : ℝ)..1, K y * deriv (deriv v) y) =
          (∫ y in (0 : ℝ)..1, max 0 (z - y) * deriv (deriv v) y) -
          α * (∫ y in (0 : ℝ)..1, deriv (deriv v) y) -
          β * (∫ y in (0 : ℝ)..1, y * deriv (deriv v) y) := by
        have hpt' : ∀ y, K y * deriv (deriv v) y =
            max 0 (z - y) * deriv (deriv v) y - α * deriv (deriv v) y -
              β * (y * deriv (deriv v) y) := fun y => by dsimp only [K]; ring
        simp_rw [hpt']
        have hi1 : IntervalIntegrable (fun y => max 0 (z - y) * deriv (deriv v) y) volume 0 1 :=
          (by fun_prop : Continuous fun y => max 0 (z - y) * deriv (deriv v) y).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun y => α * deriv (deriv v) y) volume 0 1 :=
          (hc2.intervalIntegrable 0 1).const_mul α
        have hi3 : IntervalIntegrable (fun y => β * (y * deriv (deriv v) y)) volume 0 1 :=
          ((continuous_id.mul hc2).intervalIntegrable 0 1).const_mul β
        rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3,
          intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hK_exp, horth0, horth1, mul_zero, mul_zero, sub_zero, sub_zero, hsplit,
        ← clamped_repr hv hv0 hdv0 z]
    rw [hvz_eq]
    have hcs := integral_mul_le_sqrt_mul_sqrt (by norm_num : (0 : ℝ) ≤ 1)
      hK_cont.continuousOn hc2.continuousOn
    rw [clamped_residual_integral z hz] at hcs
    exact hcs
  have hint_le : (∫ z in (0 : ℝ)..1, (v z) ^ 2) ≤
      ∫ z in (0 : ℝ)..1, clampedResidual z * ∫ y in (0 : ℝ)..1, (deriv (deriv v) y) ^ 2 := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hc0.pow 2).intervalIntegrable 0 1)
      (((by unfold clampedResidual; fun_prop : Continuous clampedResidual).mul
        continuous_const).intervalIntegrable 0 1)
    exact hpt
  rw [intervalIntegral.integral_mul_const, clamped_poly_integrals.1] at hint_le
  exact hint_le

/-! ### Part 4: Clamped `C^4` Interpolation (`√420 A ≤ F` and Pointwise `|v''(z)|` Bound) -/

private lemma clamped_ibp_fourth {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hdv0 : deriv v 0 = 0) (hdv1 : deriv v 1 = 0) :
    (∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2) =
      ∫ z in (0 : ℝ)..1, v z * iteratedDeriv 4 v z := by
  have hd1 : Differentiable ℝ v := hv.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv v) := by
    have h := (hv.iterate_deriv' 3 1).differentiable (by decide)
    simpa [iteratedDeriv_one] using h
  have hd3 : Differentiable ℝ (deriv (deriv v)) := by
    have h := (hv.iterate_deriv' 2 2).differentiable (by decide)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  have hd4 : Differentiable ℝ (deriv (deriv (deriv v))) := by
    have h := (hv.iterate_deriv' 1 3).differentiable (by decide)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  have hc0 : Continuous v := hv.continuous
  have hc2 : Continuous (deriv (deriv v)) := by
    have h := hv.continuous_iteratedDeriv 2 (by decide)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  have hc4 : Continuous (iteratedDeriv 4 v) := hv.continuous_iteratedDeriv 4 le_rfl
  let G : ℝ → ℝ := fun z =>
    deriv v z * deriv (deriv v) z - v z * deriv (deriv (deriv v)) z
  have hG : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G ((deriv (deriv v) z) ^ 2 - v z * iteratedDeriv 4 v z) z := by
    intro z _
    have h4 : deriv (deriv (deriv (deriv v))) z = iteratedDeriv 4 v z := by
      simp [iteratedDeriv_succ]
    have hterm1 : HasDerivAt (fun t => deriv v t * deriv (deriv v) t)
        (deriv (deriv v) z * deriv (deriv v) z + deriv v z * deriv (deriv (deriv v)) z) z :=
      (hd2 z).hasDerivAt.mul (hd3 z).hasDerivAt
    have hterm2 : HasDerivAt (fun t => v t * deriv (deriv (deriv v)) t)
        (deriv v z * deriv (deriv (deriv v)) z + v z * deriv (deriv (deriv (deriv v))) z) z :=
      (hd1 z).hasDerivAt.mul (hd4 z).hasDerivAt
    convert hterm1.sub hterm2 using 1
    rw [h4]
    ring
  have hi_a : IntervalIntegrable (fun z => (deriv (deriv v) z) ^ 2) volume 0 1 :=
    (hc2.pow 2).intervalIntegrable 0 1
  have hi_b : IntervalIntegrable (fun z => v z * iteratedDeriv 4 v z) volume 0 1 :=
    (hc0.mul hc4).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hi_a.sub hi_b)
  dsimp only [G] at hftc
  rw [hv0, hv1, hdv0, hdv1] at hftc
  simp only [zero_mul, sub_self] at hftc
  rw [intervalIntegral.integral_sub hi_a hi_b] at hftc
  linarith

private lemma taylor_avg_identity {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (z s ℓ : ℝ) :
    q z = (∫ x in (0 : ℝ)..1, (4 - 6 * x) * q (z + s * ℓ * x)) -
      (s * ℓ) ^ 2 * ∫ x in (0 : ℝ)..1, clampedTaylorKernel x * deriv (deriv q) (z + s * ℓ * x) := by
  have hd1 : Differentiable ℝ q := hq.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv q) := (hq.iterate_deriv' 1 1).differentiable (by decide)
  have hc0 : Continuous q := hq.continuous
  have hc2 : Continuous (deriv (deriv q)) := by
    have h := hq.continuous_iteratedDeriv 2 le_rfl
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  set c : ℝ := s * ℓ
  let g : ℝ → ℝ := fun x => q (z + c * x)
  let g1 : ℝ → ℝ := fun x => c * deriv q (z + c * x)
  let g2 : ℝ → ℝ := fun x => c ^ 2 * deriv (deriv q) (z + c * x)
  have haff : ∀ x : ℝ, HasDerivAt (fun t => z + c * t) c x := fun x => by
    convert (hasDerivAt_const x z).add ((hasDerivAt_id x).const_mul c) using 1
    · ext t; simp
    · ring
  have hg : ∀ x : ℝ, HasDerivAt g (g1 x) x := fun x => by
    have := ((hd1 (z + c * x)).hasDerivAt).comp x (haff x)
    convert this using 1
    · rfl
    · dsimp only [g1]; ring
  have hg1 : ∀ x : ℝ, HasDerivAt g1 (g2 x) x := fun x => by
    have := (((hd2 (z + c * x)).hasDerivAt).comp x (haff x)).const_mul c
    convert this using 1
    · ext t; dsimp only [g1]; rfl
    · dsimp only [g2]; ring
  let KT : ℝ → ℝ := clampedTaylorKernel
  let KT1 : ℝ → ℝ := fun x => -1 + 4 * x - 3 * x ^ 2
  have hKT : ∀ x : ℝ, HasDerivAt KT (KT1 x) x := fun x => by
    have heq : KT = fun t : ℝ => -t + 2 * t ^ 2 - t ^ 3 := by
      ext t; unfold KT clampedTaylorKernel; ring
    rw [heq]
    have h := (((hasDerivAt_id x).neg).add ((hasDerivAt_pow 2 x).const_mul 2)).sub
      (hasDerivAt_pow 3 x)
    convert h using 1
    · ext t; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
    · dsimp only [KT1]; norm_num; ring
  have hKT1 : ∀ x : ℝ, HasDerivAt KT1 (4 - 6 * x) x := fun x => by
    have h := (((hasDerivAt_const x (-1 : ℝ)).add ((hasDerivAt_id x).const_mul 4)).sub
      ((hasDerivAt_pow 2 x).const_mul 3))
    convert h using 1
    · ext t; dsimp only [KT1]; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · norm_num; ring
  let G : ℝ → ℝ := fun x => KT1 x * g x - KT x * g1 x
  have hG : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G ((4 - 6 * x) * g x - KT x * g2 x) x := by
    intro x _
    convert ((hKT1 x).mul (hg x)).sub ((hKT x).mul (hg1 x)) using 1
    ring
  have hcont_g : Continuous g := hc0.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hcont_g2 : Continuous g2 :=
    continuous_const.mul (hc2.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hcont_KT : Continuous KT := by unfold KT clampedTaylorKernel; fun_prop
  have hi1 : IntervalIntegrable (fun x => (4 - 6 * x) * g x) volume 0 1 :=
    ((by fun_prop : Continuous fun x : ℝ => 4 - 6 * x).mul hcont_g).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x => KT x * g2 x) volume 0 1 :=
    (hcont_KT.mul hcont_g2).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hi1.sub hi2)
  have hG1 : G 1 = 0 := by dsimp only [G, KT, KT1, clampedTaylorKernel]; ring
  have hG0 : G 0 = -q z := by dsimp only [G, KT, KT1, g, clampedTaylorKernel]; simp
  rw [hG1, hG0, zero_sub, neg_neg, intervalIntegral.integral_sub hi1 hi2] at hftc
  have hpull : (∫ x in (0 : ℝ)..1, KT x * g2 x) =
      c ^ 2 * ∫ x in (0 : ℝ)..1, clampedTaylorKernel x * deriv (deriv q) (z + c * x) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x; dsimp only [KT, g2]; ring
  rw [hpull] at hftc
  exact hftc.symm

private lemma integral_segment_le_unit {h : ℝ → ℝ} (hh : Continuous h)
    (hh_nonneg : ∀ u, 0 ≤ h u) {z s ℓ : ℝ} (hℓ : 0 < ℓ) (hs : s = 1 ∨ s = -1)
    (h0 : z + s * ℓ * 0 ∈ Set.Icc (0 : ℝ) 1) (h1 : z + s * ℓ * 1 ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, h (z + s * ℓ * x)) ≤ (1 / ℓ) * ∫ u in (0 : ℝ)..1, h u := by
  rcases hs with rfl | rfl
  · -- s = 1: u = z + ℓ x on [z, z + ℓ] ⊆ [0, 1]
    have hch : (∫ x in (0 : ℝ)..1, h (z + 1 * ℓ * x)) =
        (1 / ℓ) * ∫ u in z..(z + ℓ), h u := by
      have hmul := intervalIntegral.integral_comp_mul_left
        (f := fun t => h (z + t)) (a := (0 : ℝ)) (b := 1) (c := ℓ)
      have hadd := intervalIntegral.integral_comp_add_left h z (a := (0 : ℝ)) (b := ℓ)
      simp only [mul_zero, mul_one, add_zero, smul_eq_mul] at hmul hadd
      have hrew : (∫ x in (0 : ℝ)..1, h (z + 1 * ℓ * x)) = ∫ x in (0 : ℝ)..1, h (z + ℓ * x) := by
        congr 1; ext x; ring_nf
      rw [hrew, hmul (ne_of_gt hℓ), hadd]
      ring
    rw [hch]
    have hsub1 : (∫ u in z..(z + ℓ), h u) ≤ ∫ u in (0 : ℝ)..1, h u := by
      have hz0 : 0 ≤ z := by simpa using h0.1
      have hz1 : z + ℓ ≤ 1 := by simpa using h1.2
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hh.intervalIntegrable 0 z) (hh.intervalIntegrable z (z + ℓ))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hh.intervalIntegrable 0 (z + ℓ)) (hh.intervalIntegrable (z + ℓ) 1)
      have hn1 : 0 ≤ ∫ u in (0 : ℝ)..z, h u :=
        intervalIntegral.integral_nonneg hz0 (fun u _ => hh_nonneg u)
      have hn2 : 0 ≤ ∫ u in (z + ℓ)..1, h u :=
        intervalIntegral.integral_nonneg hz1 (fun u _ => hh_nonneg u)
      linarith
    exact mul_le_mul_of_nonneg_left hsub1 (by positivity)
  · -- s = -1: u = z - ℓ x on [z - ℓ, z] ⊆ [0, 1]
    have hch : (∫ x in (0 : ℝ)..1, h (z + (-1) * ℓ * x)) =
        (1 / ℓ) * ∫ u in (z - ℓ)..z, h u := by
      have hmul := intervalIntegral.integral_comp_mul_left
        (f := fun t => h (z + t)) (a := (0 : ℝ)) (b := 1) (c := -ℓ)
      have hadd := intervalIntegral.integral_comp_add_left h z (a := (0 : ℝ)) (b := -ℓ)
      simp only [mul_zero, mul_one, add_zero, smul_eq_mul] at hmul hadd
      have hrew : (∫ x in (0 : ℝ)..1, h (z + (-1) * ℓ * x)) =
          ∫ x in (0 : ℝ)..1, h (z + (-ℓ) * x) := by
        congr 1; ext x; ring_nf
      rw [hrew, hmul (neg_ne_zero.mpr (ne_of_gt hℓ)), hadd,
        show z + -ℓ = z - ℓ by ring, intervalIntegral.integral_symm]
      ring
    rw [hch]
    have hsub1 : (∫ u in (z - ℓ)..z, h u) ≤ ∫ u in (0 : ℝ)..1, h u := by
      have hzl0 : 0 ≤ z - ℓ := by
        have := h1.1; linarith
      have hz1 : z ≤ 1 := by simpa using h0.2
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hh.intervalIntegrable 0 (z - ℓ)) (hh.intervalIntegrable (z - ℓ) z)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hh.intervalIntegrable 0 z) (hh.intervalIntegrable z 1)
      have hn1 : 0 ≤ ∫ u in (0 : ℝ)..(z - ℓ), h u :=
        intervalIntegral.integral_nonneg hzl0 (fun u _ => hh_nonneg u)
      have hn2 : 0 ≤ ∫ u in z..1, h u :=
        intervalIntegral.integral_nonneg hz1 (fun u _ => hh_nonneg u)
      linarith
    exact mul_le_mul_of_nonneg_left hsub1 (by positivity)

private lemma clamped_c4_interpolation (v : ℝ → ℝ)
    (hv : ContDiff ℝ 4 v) (hv0 : v 0 = 0) (hv1 : v 1 = 0)
    (hdv0 : deriv v 0 = 0) (hdv1 : deriv v 1 = 0) :
    let A : ℝ := Real.sqrt (∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2)
    let F : ℝ := Real.sqrt (∫ z in (0 : ℝ)..1, (iteratedDeriv 4 v z) ^ 2)
    Real.sqrt 420 * A ≤ F ∧
    ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |deriv (deriv v) z| ≤
        Real.sqrt 2 * (1 + 2 / Real.sqrt 105) * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ) := by
  intro A F
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by decide)
  have hc0 : Continuous v := hv.continuous
  have hc2 : Continuous (deriv (deriv v)) := by
    have h := hv.continuous_iteratedDeriv 2 (by decide)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  have hc4 : Continuous (iteratedDeriv 4 v) := hv.continuous_iteratedDeriv 4 le_rfl
  have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hF_nonneg : 0 ≤ F := Real.sqrt_nonneg _
  have hI2_nonneg : 0 ≤ ∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun z _ => sq_nonneg _)
  have hI4_nonneg : 0 ≤ ∫ z in (0 : ℝ)..1, (iteratedDeriv 4 v z) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun z _ => sq_nonneg _)
  -- Step 1: √420 * A ≤ F
  have hAF : Real.sqrt 420 * A ≤ F := by
    by_cases hA0 : A = 0
    · rw [hA0, mul_zero]; exact hF_nonneg
    · have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have hibp := clamped_ibp_fourth hv hv0 hv1 hdv0 hdv1
      have hcs := abs_integral_mul_le (by norm_num : (0 : ℝ) ≤ 1) hc0.continuousOn hc4.continuousOn
      have hpoin := clamped_poincare v hv2 hv0 hv1 hdv0 hdv1
      have hnorm_v : Real.sqrt (∫ z in (0 : ℝ)..1, (v z) ^ 2) ≤ A / Real.sqrt 420 := by
        have h1 : Real.sqrt (∫ z in (0 : ℝ)..1, (v z) ^ 2) ≤
            Real.sqrt ((1 / 420) * ∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2) :=
          Real.sqrt_le_sqrt hpoin
        rw [Real.sqrt_mul (by norm_num), one_div, Real.sqrt_inv] at h1
        simpa [A, div_eq_mul_inv, mul_comm] using h1
      have hA2 : A ^ 2 ≤ (A / Real.sqrt 420) * F := by
        have h1 : A ^ 2 = ∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2 := Real.sq_sqrt hI2_nonneg
        have h2 : ∫ z in (0 : ℝ)..1, v z * iteratedDeriv 4 v z ≤
            Real.sqrt (∫ z in (0 : ℝ)..1, (v z) ^ 2) * F :=
          le_trans (le_abs_self _) hcs
        have h3 : Real.sqrt (∫ z in (0 : ℝ)..1, (v z) ^ 2) * F ≤ (A / Real.sqrt 420) * F :=
          mul_le_mul_of_nonneg_right hnorm_v hF_nonneg
        linarith
      have h420_pos : 0 < Real.sqrt 420 := Real.sqrt_pos.mpr (by norm_num)
      have hcancel : A ≤ F / Real.sqrt 420 := by
        have : A * A ≤ A * (F / Real.sqrt 420) := by
          have : (A / Real.sqrt 420) * F = A * (F / Real.sqrt 420) := by ring
          nlinarith
        exact le_of_mul_le_mul_left this hApos
      rw [mul_comm]
      exact (le_div_iff₀ h420_pos).mp hcancel
  refine ⟨hAF, ?_⟩
  -- Step 2: Pointwise |v''(z)| ≤ √2 (1 + 2/√105) A^{3/4} F^{1/4}
  intro z hz
  by_cases hA0 : A = 0
  · have hI0 : (∫ x in (0 : ℝ)..1, (deriv (deriv v) x) ^ 2) = 0 := by
      have : A ^ 2 = ∫ x in (0 : ℝ)..1, (deriv (deriv v) x) ^ 2 := Real.sq_sqrt hI2_nonneg
      rw [hA0] at this; linarith
    have hv2z : deriv (deriv v) z = 0 := eq_zero_of_integral_sq_eq_zero hc2 hI0 z hz
    rw [hv2z, abs_zero]
    positivity
  · have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    have h420_pos : 0 < Real.sqrt 420 := Real.sqrt_pos.mpr (by norm_num)
    have hFpos : 0 < F := lt_of_lt_of_le (mul_pos h420_pos hApos) hAF
    set ℓ : ℝ := 2 * Real.sqrt (A / F)
    have hℓ_pos : 0 < ℓ := by positivity
    have hℓ_le_half : ℓ ≤ 1 / 2 := by
      -- ℓ^2 = 4 A / F ≤ 4 / √420 < 1/4 since 16^2 = 256 < 420
      have hsq : ℓ ^ 2 = 4 * (A / F) := by
        dsimp only [ℓ]; rw [mul_pow, Real.sq_sqrt (div_nonneg hA_nonneg hF_nonneg)]; norm_num
      have h420 : (16 : ℝ) ≤ Real.sqrt 420 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hAF' : A / F ≤ 1 / 16 := by
        rw [div_le_iff₀ hFpos]
        have : 16 * A ≤ Real.sqrt 420 * A := mul_le_mul_of_nonneg_right h420 hA_nonneg
        linarith
      have hℓ2 : ℓ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
      nlinarith
    -- Pick sign s ∈ {1, -1} so that [z, z + s ℓ] ⊆ [0, 1]
    have hs_ex : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        z + s * ℓ * 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z + s * ℓ * 1 ∈ Set.Icc (0 : ℝ) 1 := by
      rcases le_total z (1 / 2 : ℝ) with hle | hge
      · exact ⟨1, Or.inl rfl, by simpa using hz, ⟨by linarith [hz.1], by linarith⟩⟩
      · exact ⟨-1, Or.inr rfl, by simpa using hz, ⟨by linarith, by linarith [hz.2]⟩⟩
    obtain ⟨s, hs, hseg0, hseg1⟩ := hs_ex
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hq_c2 : ContDiff ℝ 2 (deriv (deriv v)) := by
      have h := hv.iterate_deriv' 2 2
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
    have hid := taylor_avg_identity hq_c2 z s ℓ
    have hddq : deriv (deriv (deriv (deriv v))) = iteratedDeriv 4 v := by
      ext t; simp [iteratedDeriv_succ]
    rw [hddq] at hid
    -- Apply triangle inequality and Cauchy-Schwarz to both integrals
    have hq_shift : Continuous (fun x : ℝ => deriv (deriv v) (z + s * ℓ * x)) :=
      hc2.comp (continuous_const.add (continuous_const.mul continuous_id))
    have hq2_shift : Continuous (fun x : ℝ => iteratedDeriv 4 v (z + s * ℓ * x)) :=
      hc4.comp (continuous_const.add (continuous_const.mul continuous_id))
    have hcs1 := abs_integral_mul_le (by norm_num : (0 : ℝ) ≤ 1)
      (by fun_prop : Continuous fun x : ℝ => 4 - 6 * x).continuousOn hq_shift.continuousOn
    have hcs2 := abs_integral_mul_le (by norm_num : (0 : ℝ) ≤ 1)
      (by unfold clampedTaylorKernel; fun_prop : Continuous clampedTaylorKernel).continuousOn
      hq2_shift.continuousOn
    rw [clamped_poly_integrals.2.2.2.1, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hcs1
    rw [clamped_poly_integrals.2.2.2.2, one_div, Real.sqrt_inv] at hcs2
    -- Segment bounds
    have hseg_q : (∫ x in (0 : ℝ)..1, (deriv (deriv v) (z + s * ℓ * x)) ^ 2) ≤
        (1 / ℓ) * ∫ u in (0 : ℝ)..1, (deriv (deriv v) u) ^ 2 :=
      integral_segment_le_unit (hc2.pow 2) (fun u => sq_nonneg _) hℓ_pos hs hseg0 hseg1
    have hseg_q2 : (∫ x in (0 : ℝ)..1, (iteratedDeriv 4 v (z + s * ℓ * x)) ^ 2) ≤
        (1 / ℓ) * ∫ u in (0 : ℝ)..1, (iteratedDeriv 4 v u) ^ 2 :=
      integral_segment_le_unit (hc4.pow 2) (fun u => sq_nonneg _) hℓ_pos hs hseg0 hseg1
    have hsqrt_q : Real.sqrt (∫ x in (0 : ℝ)..1, (deriv (deriv v) (z + s * ℓ * x)) ^ 2) ≤
        A / Real.sqrt ℓ := by
      have := Real.sqrt_le_sqrt hseg_q
      rw [Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv] at this
      simpa [A, div_eq_mul_inv, mul_comm] using this
    have hsqrt_q2 : Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDeriv 4 v (z + s * ℓ * x)) ^ 2) ≤
        F / Real.sqrt ℓ := by
      have := Real.sqrt_le_sqrt hseg_q2
      rw [Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv] at this
      simpa [F, div_eq_mul_inv, mul_comm] using this
    have htri : |deriv (deriv v) z| ≤
        2 * (A / Real.sqrt ℓ) + ℓ ^ 2 * ((Real.sqrt 105)⁻¹ * (F / Real.sqrt ℓ)) := by
      have h1 : |deriv (deriv v) z| ≤
          |∫ x in (0 : ℝ)..1, (4 - 6 * x) * deriv (deriv v) (z + s * ℓ * x)| +
          |(s * ℓ) ^ 2 * ∫ x in (0 : ℝ)..1,
            clampedTaylorKernel x * iteratedDeriv 4 v (z + s * ℓ * x)| := by
        rw [hid]; exact abs_sub _ _
      have hsℓ : |(s * ℓ) ^ 2| = ℓ ^ 2 := by
        rw [mul_pow, hs2, one_mul, abs_of_nonneg (sq_nonneg ℓ)]
      rw [abs_mul, hsℓ] at h1
      have hb1 : 2 * Real.sqrt (∫ x in (0 : ℝ)..1, (deriv (deriv v) (z + s * ℓ * x)) ^ 2) ≤
          2 * (A / Real.sqrt ℓ) := mul_le_mul_of_nonneg_left hsqrt_q (by norm_num)
      have hb2 : ℓ ^ 2 * ((Real.sqrt 105)⁻¹ *
          Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDeriv 4 v (z + s * ℓ * x)) ^ 2)) ≤
          ℓ ^ 2 * ((Real.sqrt 105)⁻¹ * (F / Real.sqrt ℓ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_q2 (by positivity)) (sq_nonneg ℓ)
      have hb2' : ℓ ^ 2 * |∫ x in (0 : ℝ)..1,
          clampedTaylorKernel x * iteratedDeriv 4 v (z + s * ℓ * x)| ≤
          ℓ ^ 2 * ((Real.sqrt 105)⁻¹ * (F / Real.sqrt ℓ)) :=
        le_trans (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg ℓ)) hb2
      linarith
    -- Simplify 2 * (A / √ℓ) + ℓ^2 * ((√105)⁻¹ * (F / √ℓ)) = √2 (1 + 2/√105) A^{3/4} F^{1/4}
    have hsimp_eq :
        2 * (A / Real.sqrt ℓ) + ℓ ^ 2 * ((Real.sqrt 105)⁻¹ * (F / Real.sqrt ℓ)) =
          Real.sqrt 2 * (1 + 2 / Real.sqrt 105) * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ) := by
      have hℓ_sqrt : Real.sqrt ℓ = Real.sqrt 2 * (A ^ (1 / 4 : ℝ) / F ^ (1 / 4 : ℝ)) := by
        have h1 : ℓ = 2 * (A ^ (1 / 2 : ℝ) / F ^ (1 / 2 : ℝ)) := by
          dsimp only [ℓ]
          rw [Real.sqrt_div hA_nonneg, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity),
          Real.sqrt_eq_rpow (A ^ (1 / 2 : ℝ)), Real.sqrt_eq_rpow (F ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul hA_nonneg, ← Real.rpow_mul hF_nonneg]
        norm_num
      have hA_split : A = A ^ (3 / 4 : ℝ) * A ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hApos]; norm_num
      have hℓ2_eq : ℓ ^ 2 = 4 * (A / F) := by
        dsimp only [ℓ]; rw [mul_pow, Real.sq_sqrt (div_nonneg hA_nonneg hF_nonneg)]; norm_num
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hAp : (0 : ℝ) < A ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hApos _
      have hFp : (0 : ℝ) < F ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hFpos _
      have h2p : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h105p : (0 : ℝ) < Real.sqrt 105 := Real.sqrt_pos.mpr (by norm_num)
      have hFne : F ≠ 0 := ne_of_gt hFpos
      have ht1 : 2 * (A / Real.sqrt ℓ) = Real.sqrt 2 * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ) := by
        have hAp_ne : A ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt hAp
        have hFp_ne : F ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt hFp
        have h2p_ne : Real.sqrt 2 ≠ 0 := ne_of_gt h2p
        calc 2 * (A / Real.sqrt ℓ)
            = 2 * (A ^ (3 / 4 : ℝ) * A ^ (1 / 4 : ℝ) /
                (Real.sqrt 2 * (A ^ (1 / 4 : ℝ) / F ^ (1 / 4 : ℝ)))) := by
              rw [hℓ_sqrt]; conv_lhs => arg 2; arg 1; rw [hA_split]
          _ = (2 / Real.sqrt 2) * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ) := by field_simp
          _ = Real.sqrt 2 * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ) := by
              rw [show (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 by
                rw [div_eq_iff h2p_ne]; exact hs2.symm]
      have ht2 : ℓ ^ 2 * ((Real.sqrt 105)⁻¹ * (F / Real.sqrt ℓ)) =
          Real.sqrt 2 * (2 / Real.sqrt 105) * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ) := by
        rw [hℓ2_eq]
        calc 4 * (A / F) * ((Real.sqrt 105)⁻¹ * (F / Real.sqrt ℓ))
            = (2 / Real.sqrt 105) * (2 * (A / Real.sqrt ℓ)) := by field_simp; ring
          _ = (2 / Real.sqrt 105) * (Real.sqrt 2 * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ)) := by rw [ht1]
          _ = Real.sqrt 2 * (2 / Real.sqrt 105) * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ) := by ring
      rw [ht1, ht2]
      ring
    linarith

/-! ### Part 5: Clamped Fourth-Order Stokes Mode ODE & Exact `k`-Cancellation -/

private lemma clamped_ibp_second {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    (∫ z in (0 : ℝ)..1, deriv (deriv v) z * v z) = -∫ z in (0 : ℝ)..1, (deriv v z) ^ 2 := by
  have hd1 : Differentiable ℝ v := hv.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv v) := (hv.iterate_deriv' 1 1).differentiable (by decide)
  have hc0 : Continuous v := hv.continuous
  have hc1 : Continuous (deriv v) := by
    have h := hv.continuous_iteratedDeriv 1 (by decide)
    simpa [iteratedDeriv_one] using h
  have hc2 : Continuous (deriv (deriv v)) := by
    have h := hv.continuous_iteratedDeriv 2 le_rfl
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  let G : ℝ → ℝ := fun z => deriv v z * v z
  have hG : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (deriv (deriv v) z * v z + (deriv v z) ^ 2) z := by
    intro z _
    convert (hd2 z).hasDerivAt.mul (hd1 z).hasDerivAt using 1
    ring
  have hi_a : IntervalIntegrable (fun z => deriv (deriv v) z * v z) volume 0 1 :=
    (hc2.mul hc0).intervalIntegrable 0 1
  have hi_b : IntervalIntegrable (fun z => (deriv v z) ^ 2) volume 0 1 :=
    (hc1.pow 2).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hi_a.add hi_b)
  dsimp only [G] at hftc
  rw [hv0, hv1, mul_zero, mul_zero, sub_self, intervalIntegral.integral_add hi_a hi_b] at hftc
  linarith

private lemma clamped_stokes_ode_bounds (k R e_k : ℝ) (v θ : ℝ → ℝ)
    (hk : 0 < k) (hR : 0 < R) (he : 0 ≤ e_k)
    (hv : ContDiff ℝ 4 v) (hθ : Continuous θ)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hdv0 : deriv v 0 = 0) (hdv1 : deriv v 1 = 0)
    (hode : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv 4 v z - 2 * k ^ 2 * deriv (deriv v) z + k ^ 4 * v z = R * k ^ 2 * θ z) :
    let A : ℝ := Real.sqrt (∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2)
    let F : ℝ := Real.sqrt (∫ z in (0 : ℝ)..1, (iteratedDeriv 4 v z) ^ 2)
    let M_k : ℝ := R * Real.sqrt (∫ z in (0 : ℝ)..1, (θ z) ^ 2)
    let H_k : ℝ := k ^ 2 * ∫ z in (0 : ℝ)..1, (θ z) ^ 2
    A ≤ M_k / 2 ∧ F ≤ 3 * k ^ 2 * M_k ∧
    (A ≤ k * Real.sqrt e_k →
      let Bnd : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + 2 / Real.sqrt 105) *
        e_k ^ (1 / 8 : ℝ) * R ^ (3 / 4 : ℝ) * H_k ^ (3 / 8 : ℝ)
      ∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv v) z| ≤ Bnd ∧ |v z| ≤ (z ^ 2 / 2) * Bnd) := by
  intro A F M_k H_k
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by decide)
  have hc0 : Continuous v := hv.continuous
  have hc1 : Continuous (deriv v) := by
    have h := hv.continuous_iteratedDeriv 1 (by decide)
    simpa [iteratedDeriv_one] using h
  have hc2 : Continuous (deriv (deriv v)) := by
    have h := hv.continuous_iteratedDeriv 2 (by decide)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  have hc4 : Continuous (iteratedDeriv 4 v) := hv.continuous_iteratedDeriv 4 le_rfl
  set V0 : ℝ := Real.sqrt (∫ z in (0 : ℝ)..1, (v z) ^ 2)
  have hI0_nn : 0 ≤ ∫ z in (0 : ℝ)..1, (v z) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun z _ => sq_nonneg _)
  have hI2_nn : 0 ≤ ∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun z _ => sq_nonneg _)
  have hI4_nn : 0 ≤ ∫ z in (0 : ℝ)..1, (iteratedDeriv 4 v z) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun z _ => sq_nonneg _)
  have hIθ_nn : 0 ≤ ∫ z in (0 : ℝ)..1, (θ z) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun z _ => sq_nonneg _)
  -- Test ODE against v on [0, 1]
  have htest : A ^ 2 + k ^ 4 * V0 ^ 2 ≤ M_k * k ^ 2 * V0 := by
    have hcongr :
        (∫ z in (0 : ℝ)..1,
          (iteratedDeriv 4 v z - 2 * k ^ 2 * deriv (deriv v) z + k ^ 4 * v z) * v z) =
        ∫ z in (0 : ℝ)..1, (R * k ^ 2 * θ z) * v z := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
      dsimp only
      rw [hode z hz]
    have hlhs :
        (∫ z in (0 : ℝ)..1,
          (iteratedDeriv 4 v z - 2 * k ^ 2 * deriv (deriv v) z + k ^ 4 * v z) * v z) =
        A ^ 2 + 2 * k ^ 2 * (∫ z in (0 : ℝ)..1, (deriv v z) ^ 2) + k ^ 4 * V0 ^ 2 := by
      have hpt : ∀ z,
          (iteratedDeriv 4 v z - 2 * k ^ 2 * deriv (deriv v) z + k ^ 4 * v z) * v z =
          v z * iteratedDeriv 4 v z - (2 * k ^ 2) * (deriv (deriv v) z * v z) +
            k ^ 4 * (v z) ^ 2 := fun z => by ring
      simp_rw [hpt]
      have hi1 : IntervalIntegrable (fun z => v z * iteratedDeriv 4 v z) volume 0 1 :=
        (hc0.mul hc4).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun z => (2 * k ^ 2) * (deriv (deriv v) z * v z)) volume 0 1 :=
        ((hc2.mul hc0).intervalIntegrable 0 1).const_mul _
      have hi3 : IntervalIntegrable (fun z => k ^ 4 * (v z) ^ 2) volume 0 1 :=
        ((hc0.pow 2).intervalIntegrable 0 1).const_mul _
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← clamped_ibp_fourth hv hv0 hv1 hdv0 hdv1, clamped_ibp_second hv2 hv0 hv1]
      have hA2 : A ^ 2 = ∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2 := Real.sq_sqrt hI2_nn
      have hV2 : V0 ^ 2 = ∫ z in (0 : ℝ)..1, (v z) ^ 2 := Real.sq_sqrt hI0_nn
      rw [← hA2, ← hV2]
      ring
    have hrhs : (∫ z in (0 : ℝ)..1, (R * k ^ 2 * θ z) * v z) ≤ M_k * k ^ 2 * V0 := by
      have hpull : (∫ z in (0 : ℝ)..1, (R * k ^ 2 * θ z) * v z) =
          (R * k ^ 2) * ∫ z in (0 : ℝ)..1, θ z * v z := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
      rw [hpull]
      have hcs := abs_integral_mul_le (by norm_num : (0 : ℝ) ≤ 1) hθ.continuousOn hc0.continuousOn
      have h1 : (∫ z in (0 : ℝ)..1, θ z * v z) ≤ Real.sqrt (∫ z in (0 : ℝ)..1, (θ z) ^ 2) * V0 :=
        le_trans (le_abs_self _) hcs
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ R * k ^ 2)
      have heq : (R * k ^ 2) * (Real.sqrt (∫ z in (0 : ℝ)..1, (θ z) ^ 2) * V0) =
          M_k * k ^ 2 * V0 := by dsimp only [M_k]; ring
      linarith
    have hdv1_nn : 0 ≤ ∫ z in (0 : ℝ)..1, (deriv v z) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun z _ => sq_nonneg _)
    nlinarith [sq_nonneg k]
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hV0_nn : 0 ≤ V0 := Real.sqrt_nonneg _
  have hMk_nn : 0 ≤ M_k := by dsimp only [M_k]; positivity
  -- Complete square: A^2 + (k^2 V0 - M_k / 2)^2 ≤ (M_k / 2)^2
  have hA_le : A ≤ M_k / 2 := by
    have : A ^ 2 ≤ (M_k / 2) ^ 2 := by nlinarith [sq_nonneg (k ^ 2 * V0 - M_k / 2)]
    nlinarith
  have hk2V0_le : k ^ 2 * V0 ≤ M_k := by
    have : (k ^ 2 * V0 - M_k / 2) ^ 2 ≤ (M_k / 2) ^ 2 := by nlinarith [sq_nonneg A]
    nlinarith
  -- Minkowski triangle inequality for F = ‖v''''‖₂
  have hF_le : F ≤ 3 * k ^ 2 * M_k := by
    have h4_eq : (∫ z in (0 : ℝ)..1, (iteratedDeriv 4 v z) ^ 2) =
        ∫ z in (0 : ℝ)..1, ((2 * k ^ 2 * deriv (deriv v) z + (-k ^ 4) * v z) + R * k ^ 2 * θ z) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
      have h := hode z hz
      have h4 : iteratedDeriv 4 v z = (2 * k ^ 2 * deriv (deriv v) z + (-k ^ 4) * v z) +
          R * k ^ 2 * θ z := by linarith
      dsimp only
      rw [h4]
    have ht1 := l2_add_le
      (f := fun z => 2 * k ^ 2 * deriv (deriv v) z + (-k ^ 4) * v z)
      (g := fun z => R * k ^ 2 * θ z)
      ((continuous_const.mul hc2).add (continuous_const.mul hc0))
      (continuous_const.mul hθ)
    have ht2 := l2_add_le
      (f := fun z => 2 * k ^ 2 * deriv (deriv v) z)
      (g := fun z => (-k ^ 4) * v z)
      (continuous_const.mul hc2) (continuous_const.mul hc0)
    have hsc1 : Real.sqrt (∫ z in (0 : ℝ)..1, (2 * k ^ 2 * deriv (deriv v) z) ^ 2) =
        2 * k ^ 2 * A := by
      have : (∫ z in (0 : ℝ)..1, (2 * k ^ 2 * deriv (deriv v) z) ^ 2) =
          (2 * k ^ 2) ^ 2 * ∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsc2 : Real.sqrt (∫ z in (0 : ℝ)..1, ((-k ^ 4) * v z) ^ 2) = k ^ 4 * V0 := by
      have : (∫ z in (0 : ℝ)..1, ((-k ^ 4) * v z) ^ 2) =
          (k ^ 4) ^ 2 * ∫ z in (0 : ℝ)..1, (v z) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsc3 : Real.sqrt (∫ z in (0 : ℝ)..1, (R * k ^ 2 * θ z) ^ 2) = k ^ 2 * M_k := by
      have : (∫ z in (0 : ℝ)..1, (R * k ^ 2 * θ z) ^ 2) =
          (R * k ^ 2) ^ 2 * ∫ z in (0 : ℝ)..1, (θ z) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      dsimp only [M_k]; ring
    have hF_tri : F ≤ 2 * k ^ 2 * A + k ^ 4 * V0 + k ^ 2 * M_k := by
      dsimp only [F]
      rw [h4_eq]
      linarith
    have h1 : 2 * k ^ 2 * A ≤ k ^ 2 * M_k := by nlinarith [sq_nonneg k]
    have h2 : k ^ 4 * V0 ≤ k ^ 2 * M_k := by
      have : k ^ 4 * V0 = k ^ 2 * (k ^ 2 * V0) := by ring
      nlinarith [sq_nonneg k]
    linarith
  refine ⟨hA_le, hF_le, ?_⟩
  -- Exact k-cancellation and β = 2 bound
  intro hA_ek Bnd
  have hinterp := (clamped_c4_interpolation v hv hv0 hv1 hdv0 hdv1).2
  have hBnd_bound :
      Real.sqrt 2 * (1 + 2 / Real.sqrt 105) * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ) ≤ Bnd := by
    have hA_split : A ^ (3 / 4 : ℝ) = A ^ (1 / 4 : ℝ) * A ^ (1 / 2 : ℝ) := by
      by_cases h0 : A = 0
      · simp [h0]
      · rw [← Real.rpow_add (lt_of_le_of_ne hA_nn (Ne.symm h0))]; norm_num
    have h1 : A ^ (1 / 4 : ℝ) ≤ (k * Real.sqrt e_k) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hA_nn hA_ek (by norm_num)
    have h2 : A ^ (1 / 2 : ℝ) ≤ (M_k / 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hA_nn hA_le (by norm_num)
    have h3 : F ^ (1 / 4 : ℝ) ≤ (3 * k ^ 2 * M_k) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Real.sqrt_nonneg _) hF_le (by norm_num)
    have hprod : A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ) ≤
        (k * Real.sqrt e_k) ^ (1 / 4 : ℝ) * (M_k / 2) ^ (1 / 2 : ℝ) *
          (3 * k ^ 2 * M_k) ^ (1 / 4 : ℝ) := by
      rw [hA_split]
      have h12 : A ^ (1 / 4 : ℝ) * A ^ (1 / 2 : ℝ) ≤
          (k * Real.sqrt e_k) ^ (1 / 4 : ℝ) * (M_k / 2) ^ (1 / 2 : ℝ) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hA_nn _) (by positivity)
      exact mul_le_mul h12 h3 (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by positivity)
    -- Algebraic simplification of the RHS = Bnd / (√2 (1 + 2/√105))
    have hrhs_eq :
        Real.sqrt 2 * ((k * Real.sqrt e_k) ^ (1 / 4 : ℝ) * (M_k / 2) ^ (1 / 2 : ℝ) *
          (3 * k ^ 2 * M_k) ^ (1 / 4 : ℝ)) =
        (3 : ℝ) ^ (1 / 4 : ℝ) * e_k ^ (1 / 8 : ℝ) * R ^ (3 / 4 : ℝ) * H_k ^ (3 / 8 : ℝ) := by
      rw [Real.mul_rpow (le_of_lt hk) (Real.sqrt_nonneg e_k),
        Real.sqrt_eq_rpow e_k, ← Real.rpow_mul he,
        Real.div_rpow hMk_nn (by norm_num),
        Real.mul_rpow (by positivity) hMk_nn,
        Real.mul_rpow (by norm_num) (sq_nonneg k)]
      have hk2_rpow : (k ^ 2) ^ (1 / 4 : ℝ) = k ^ (1 / 2 : ℝ) := by
        rw [show (k ^ 2 : ℝ) = k ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (le_of_lt hk)]
        norm_num
      have h2_cancel : Real.sqrt 2 / (2 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
        rw [Real.sqrt_eq_rpow, div_self (by positivity)]
      have hk_mul : k ^ (1 / 4 : ℝ) * k ^ (1 / 2 : ℝ) = k ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hk]; norm_num
      have hMk_mul : M_k ^ (1 / 2 : ℝ) * M_k ^ (1 / 4 : ℝ) = M_k ^ (3 / 4 : ℝ) := by
        by_cases h0 : M_k = 0
        · simp [h0]
        · rw [← Real.rpow_add (lt_of_le_of_ne hMk_nn (Ne.symm h0))]; norm_num
      have hkMk : k ^ (3 / 4 : ℝ) * M_k ^ (3 / 4 : ℝ) = R ^ (3 / 4 : ℝ) * H_k ^ (3 / 8 : ℝ) := by
        rw [← Real.mul_rpow (le_of_lt hk) hMk_nn]
        have heq : k * M_k = R * H_k ^ (1 / 2 : ℝ) := by
          dsimp only [M_k, H_k]
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq (le_of_lt hk)]
          ring
        rw [heq, Real.mul_rpow (le_of_lt hR) (by positivity), ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hk2_rpow]
      calc Real.sqrt 2 * (k ^ (1 / 4 : ℝ) * e_k ^ ((1 / 2 : ℝ) * (1 / 4 : ℝ)) *
              (M_k ^ (1 / 2 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ)) *
              ((3 : ℝ) ^ (1 / 4 : ℝ) * k ^ (1 / 2 : ℝ) * M_k ^ (1 / 4 : ℝ)))
          = (Real.sqrt 2 / (2 : ℝ) ^ (1 / 2 : ℝ)) * (3 : ℝ) ^ (1 / 4 : ℝ) *
              e_k ^ (1 / 8 : ℝ) * ((k ^ (1 / 4 : ℝ) * k ^ (1 / 2 : ℝ)) *
              (M_k ^ (1 / 2 : ℝ) * M_k ^ (1 / 4 : ℝ))) := by norm_num; ring
        _ = 1 * (3 : ℝ) ^ (1 / 4 : ℝ) * e_k ^ (1 / 8 : ℝ) *
              (k ^ (3 / 4 : ℝ) * M_k ^ (3 / 4 : ℝ)) := by rw [h2_cancel, hk_mul, hMk_mul]
        _ = (3 : ℝ) ^ (1 / 4 : ℝ) * e_k ^ (1 / 8 : ℝ) *
              R ^ (3 / 4 : ℝ) * H_k ^ (3 / 8 : ℝ) := by rw [hkMk]; ring
    have hc_nn : 0 ≤ Real.sqrt 2 * (1 + 2 / Real.sqrt 105) := by positivity
    calc Real.sqrt 2 * (1 + 2 / Real.sqrt 105) * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ)
        = (Real.sqrt 2 * (1 + 2 / Real.sqrt 105)) * (A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ)) := by ring
      _ ≤ (Real.sqrt 2 * (1 + 2 / Real.sqrt 105)) *
            ((k * Real.sqrt e_k) ^ (1 / 4 : ℝ) * (M_k / 2) ^ (1 / 2 : ℝ) *
              (3 * k ^ 2 * M_k) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod hc_nn
      _ = (1 + 2 / Real.sqrt 105) *
            (Real.sqrt 2 * ((k * Real.sqrt e_k) ^ (1 / 4 : ℝ) * (M_k / 2) ^ (1 / 2 : ℝ) *
              (3 * k ^ 2 * M_k) ^ (1 / 4 : ℝ))) := by ring
      _ = Bnd := by rw [hrhs_eq]; dsimp only [Bnd]; ring
  have hpt_v2 : ∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv v) z| ≤ Bnd :=
    fun z hz => le_trans (hinterp z hz) hBnd_bound
  intro z hz
  refine ⟨hpt_v2 z hz, ?_⟩
  rw [clamped_repr hv2 hv0 hdv0 z]
  calc |∫ y in (0 : ℝ)..z, (z - y) * deriv (deriv v) y|
      ≤ ∫ y in (0 : ℝ)..z, |(z - y) * deriv (deriv v) y| :=
        intervalIntegral.abs_integral_le_integral_abs hz.1
    _ ≤ ∫ y in (0 : ℝ)..z, (z - y) * Bnd := by
        apply intervalIntegral.integral_mono_on hz.1
          (((continuous_const.sub continuous_id).mul hc2).abs.intervalIntegrable 0 z)
          (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 z)
        intro y hy
        simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hy.2)]
        have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, le_trans hy.2 hz.2⟩
        exact mul_le_mul_of_nonneg_left (hpt_v2 y hy01) (sub_nonneg.mpr hy.2)
    _ = (z ^ 2 / 2) * Bnd := by
        rw [intervalIntegral.integral_mul_const]
        let G : ℝ → ℝ := fun y => z * y - y ^ 2 / 2
        have hG : ∀ y ∈ Set.uIcc (0 : ℝ) z, HasDerivAt G (z - y) y := fun y _ => by
          have h := ((hasDerivAt_id y).const_mul z).sub ((hasDerivAt_pow 2 y).div_const 2)
          convert h using 1
          · ext t; dsimp only [G]; simp only [Pi.sub_apply, id_eq]
          · norm_num
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
          ((continuous_const.sub continuous_id).intervalIntegrable 0 z)]
        dsimp only [G]; ring

/-! ### Main Theorem -/

/-- Section 3.4 (Clamped Fourth-Order Stokes Mode ODE and Sharp `L^∞` Interpolation, Table 1
Row 4). -/
theorem sec3_4_clamped_biharmonic_interpolation :
    ((∫ z in (0 : ℝ)..1, clampedResidual z) = 1 / 420 ∧
      (∫ x in (0 : ℝ)..1, (4 - 6 * x)) = 1 ∧
      (∫ x in (0 : ℝ)..1, x * (4 - 6 * x)) = 0 ∧
      (∫ x in (0 : ℝ)..1, (4 - 6 * x) ^ 2) = 4 ∧
      (∫ y in (0 : ℝ)..1, (clampedTaylorKernel y) ^ 2) = 1 / 105) ∧
    (∀ (v : ℝ → ℝ),
      ContDiff ℝ 2 v → v 0 = 0 → v 1 = 0 → deriv v 0 = 0 → deriv v 1 = 0 →
      (∫ z in (0 : ℝ)..1, (v z) ^ 2) ≤
        (1 / 420) * ∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2) ∧
    (∀ (v : ℝ → ℝ),
      ContDiff ℝ 4 v → v 0 = 0 → v 1 = 0 → deriv v 0 = 0 → deriv v 1 = 0 →
      let A : ℝ := Real.sqrt (∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2)
      let F : ℝ := Real.sqrt (∫ z in (0 : ℝ)..1, (iteratedDeriv 4 v z) ^ 2)
      Real.sqrt 420 * A ≤ F ∧
      ∀ z ∈ Set.Icc (0 : ℝ) 1,
        |deriv (deriv v) z| ≤
          Real.sqrt 2 * (1 + 2 / Real.sqrt 105) * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ)) ∧
    (∀ (k R e_k : ℝ) (v θ : ℝ → ℝ),
      0 < k → 0 < R → 0 ≤ e_k → ContDiff ℝ 4 v → Continuous θ →
      v 0 = 0 → v 1 = 0 → deriv v 0 = 0 → deriv v 1 = 0 →
      (∀ z ∈ Set.Icc (0 : ℝ) 1,
        iteratedDeriv 4 v z - 2 * k ^ 2 * deriv (deriv v) z + k ^ 4 * v z = R * k ^ 2 * θ z) →
      let A : ℝ := Real.sqrt (∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2)
      let F : ℝ := Real.sqrt (∫ z in (0 : ℝ)..1, (iteratedDeriv 4 v z) ^ 2)
      let M_k : ℝ := R * Real.sqrt (∫ z in (0 : ℝ)..1, (θ z) ^ 2)
      let H_k : ℝ := k ^ 2 * ∫ z in (0 : ℝ)..1, (θ z) ^ 2
      A ≤ M_k / 2 ∧ F ≤ 3 * k ^ 2 * M_k ∧
      (A ≤ k * Real.sqrt e_k →
        let Bnd : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + 2 / Real.sqrt 105) *
          e_k ^ (1 / 8 : ℝ) * R ^ (3 / 4 : ℝ) * H_k ^ (3 / 8 : ℝ)
        ∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv v) z| ≤ Bnd ∧ |v z| ≤ (z ^ 2 / 2) * Bnd)) :=
  ⟨clamped_poly_integrals, clamped_poincare, clamped_c4_interpolation, clamped_stokes_ode_bounds⟩

end GoluskinBottomHeatLoss
