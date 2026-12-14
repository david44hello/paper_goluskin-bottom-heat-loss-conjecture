/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import GoluskinBottomHeatLoss.Core

/-!
# Certified Degree-7 Chebyshev Wall-Weight Prefactors (Section 6.2, Theorem 3, Table 3)

In-kernel exact rational certification of `thm3_certified_chebyshev_prefactors` for all 10
integer-coefficient degree-7 Chebyshev witnesses in `sfMeanWitnesses` (`weights.json` / Table 3):
1. Generic polynomial integration theorems equating `∫_0^1 aeval x P`, `weightMoment1`,
   `weightMoment2`, and `weightMoment3` to `polyIntegral01` and `polyPrimitive0`;
2. Exact computable `List ℤ` polynomial reflection (`polyOfIntList`, `intListCheb`,
   `intListShape`, `intListScaledInt`) avoiding rational `gcd` overhead during polynomial
   convolutions;
3. Unified soundness theorem `checkWitnessCert_sound` connecting pure-`ℤ`/`ℚ` rational
   upper-envelope certificates to strict positivity of `sfMeanResidual` for all `R ≥ R₀`
   (and at `δ = 0` for the two asymptotic witnesses), discharged across all 10 witnesses by
   pure kernel `decide` (zero external floating-point or interval oracle).
-/

@[expose] public section

namespace GoluskinBottomHeatLoss

open scoped BigOperators
open MeasureTheory

/-! ### Part 1: Generic Rational Polynomial Integration Identities -/

private lemma polyIntegral01_eq_sum_of_le {P : Polynomial ℚ} {N : ℕ} (hN : P.natDegree < N) :
    polyIntegral01 P = ∑ i ∈ Finset.range N, P.coeff i / (i + 1 : ℚ) := by
  unfold polyIntegral01
  have hle : P.natDegree + 1 ≤ N := hN
  apply Finset.sum_subset (Finset.range_mono hle)
  intro i _ hi
  rw [Finset.mem_range] at hi
  push Not at hi
  have hgt : P.natDegree < i := Nat.lt_of_succ_le hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_div]

private lemma polyIntegral01_C_mul (c : ℚ) (P : Polynomial ℚ) :
    polyIntegral01 (Polynomial.C c * P) = c * polyIntegral01 P := by
  have hdeg : (Polynomial.C c * P).natDegree < P.natDegree + 1 := by
    have h1 := Polynomial.natDegree_C_mul_le c P
    omega
  rw [polyIntegral01_eq_sum_of_le hdeg]
  unfold polyIntegral01
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, mul_div_assoc]

private lemma polyPrimitive0_eq_sum_of_le {P : Polynomial ℚ} {N : ℕ} (hN : P.natDegree < N) :
    polyPrimitive0 P =
      ∑ i ∈ Finset.range N, Polynomial.monomial (i + 1) (P.coeff i / (i + 1 : ℚ)) := by
  unfold polyPrimitive0
  have hle : P.natDegree + 1 ≤ N := hN
  apply Finset.sum_subset (Finset.range_mono hle)
  intro i _ hi
  rw [Finset.mem_range] at hi
  push Not at hi
  have hgt : P.natDegree < i := Nat.lt_of_succ_le hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_div, Polynomial.monomial_zero_right]

private lemma polyPrimitive0_C_mul (c : ℚ) (P : Polynomial ℚ) :
    polyPrimitive0 (Polynomial.C c * P) = Polynomial.C c * polyPrimitive0 P := by
  have hdeg : (Polynomial.C c * P).natDegree < P.natDegree + 1 := by
    have h1 := Polynomial.natDegree_C_mul_le c P
    omega
  rw [polyPrimitive0_eq_sum_of_le hdeg]
  unfold polyPrimitive0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, mul_div_assoc, Polynomial.C_mul_monomial]

private lemma integral_aeval_poly_Icc (P : Polynomial ℚ) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, Polynomial.aeval t P) = Polynomial.aeval x (polyPrimitive0 P) := by
  have hexp : ∀ t : ℝ, Polynomial.aeval t P =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * t ^ i := by
    intro t
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Algebra.smul_def]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · unfold polyPrimitive0
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero i), sub_zero,
      Polynomial.aeval_monomial]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    ring
  · intro i _
    exact (continuous_const.mul (continuous_pow i)).intervalIntegrable 0 x

private lemma integral_aeval_poly01 (P : Polynomial ℚ) :
    (∫ x in (0 : ℝ)..1, Polynomial.aeval x P) = (polyIntegral01 P : ℝ) := by
  rw [integral_aeval_poly_Icc]
  unfold polyPrimitive0 polyIntegral01
  rw [map_sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.aeval_monomial, one_pow, mul_one]
  simp

private lemma weight_moments_from_poly (coeffs : List ℤ)
    (hI_pos : 0 < polyIntegral01 ((chebShapePoly coeffs) ^ 2)) :
    let P := chebWeightPoly coeffs
    let f : ℝ → ℝ := fun x => Polynomial.aeval x P
    (∀ x : ℝ, 0 ≤ f x) ∧
    (∫ x in (0 : ℝ)..1, f x) = 1 ∧
    weightMoment1 f = (polyIntegral01 (Polynomial.X * P) : ℝ) ∧
    weightMoment2 f = (polyIntegral01 (P ^ 2) : ℝ) ∧
    weightMoment3 f =
      (polyIntegral01
        ((Polynomial.C (polyIntegral01 (Polynomial.X * P)) -
          polyPrimitive0 (Polynomial.X * P)) ^ 2) : ℝ) := by
  intro P f
  have hI_ne : polyIntegral01 ((chebShapePoly coeffs) ^ 2) ≠ 0 := ne_of_gt hI_pos
  have hI_real_pos : (0 : ℝ) < (polyIntegral01 ((chebShapePoly coeffs) ^ 2) : ℝ) := by
    exact_mod_cast hI_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [f, P, chebWeightPoly]
    rw [map_mul, Polynomial.aeval_C, map_pow]
    simp only [eq_ratCast, Rat.cast_inv]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hI_real_pos)) (sq_nonneg _)
  · dsimp only [f]
    rw [integral_aeval_poly01]
    dsimp only [P, chebWeightPoly]
    rw [polyIntegral01_C_mul, inv_mul_cancel₀ hI_ne, Rat.cast_one]
  · unfold weightMoment1
    have heq : (fun x : ℝ => x * f x) = fun x : ℝ => Polynomial.aeval x (Polynomial.X * P) := by
      ext x; dsimp only [f]; rw [map_mul, Polynomial.aeval_X]
    rw [heq, integral_aeval_poly01]
  · unfold weightMoment2
    have heq : (fun x : ℝ => (f x) ^ 2) = fun x : ℝ => Polynomial.aeval x (P ^ 2) := by
      ext x; dsimp only [f]; rw [map_pow]
    rw [heq, integral_aeval_poly01]
  · unfold weightMoment3
    have hinner : ∀ x : ℝ, (∫ y in x..1, y * f y) =
        Polynomial.aeval x
          (Polynomial.C (polyIntegral01 (Polynomial.X * P)) - polyPrimitive0 (Polynomial.X * P)) := by
      intro x
      have hcont : Continuous (fun y : ℝ => y * f y) := by
        have : (fun y : ℝ => y * f y) =
            fun y => Polynomial.eval y (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.X * P)) := by
          ext y
          dsimp only [f]
          rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, map_mul, Polynomial.aeval_X]
        rw [this]
        exact (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.X * P)).continuous
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)
      have h01 : (∫ y in (0 : ℝ)..1, y * f y) = (polyIntegral01 (Polynomial.X * P) : ℝ) := by
        have : (fun y : ℝ => y * f y) = fun y => Polynomial.aeval y (Polynomial.X * P) := by
          ext y; dsimp only [f]; rw [map_mul, Polynomial.aeval_X]
        rw [this, integral_aeval_poly01]
      have h0x : (∫ y in (0 : ℝ)..x, y * f y) = Polynomial.aeval x (polyPrimitive0 (Polynomial.X * P)) := by
        have : (fun y : ℝ => y * f y) = fun y => Polynomial.aeval y (Polynomial.X * P) := by
          ext y; dsimp only [f]; rw [map_mul, Polynomial.aeval_X]
        rw [this, integral_aeval_poly_Icc]
      rw [map_sub, Polynomial.aeval_C]
      simp only [eq_ratCast]
      linarith
    simp_rw [hinner]
    have hsq : (fun x : ℝ =>
        (Polynomial.aeval x
          (Polynomial.C (polyIntegral01 (Polynomial.X * P)) - polyPrimitive0 (Polynomial.X * P))) ^ 2) =
        fun x : ℝ => Polynomial.aeval x
          ((Polynomial.C (polyIntegral01 (Polynomial.X * P)) - polyPrimitive0 (Polynomial.X * P)) ^ 2) := by
      ext x; rw [map_pow]
    rw [hsq, integral_aeval_poly01]

/-! ### Part 2: Computable `List ℤ` Polynomial Reflection -/

private noncomputable def polyOfIntList : List ℤ → Polynomial ℚ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℚ) + Polynomial.X * polyOfIntList cs

private def intListAdd : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: intListAdd as bs

private def intListNeg : List ℤ → List ℤ
  | [] => []
  | a :: as => (-a) :: intListNeg as

private def intListSub (as bs : List ℤ) : List ℤ :=
  intListAdd as (intListNeg bs)

private def intListScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (c * a) :: intListScale c as

private def intListMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => intListAdd (intListScale a bs) (0 :: intListMul as bs)

private def intListCheb : ℕ → List ℤ
  | 0 => [1]
  | 1 => [-1, 2]
  | n + 2 => intListSub (intListMul [-2, 4] (intListCheb (n + 1))) (intListCheb n)

private def intListShape (coeffs : List ℤ) : List ℤ :=
  (coeffs.zipIdx).foldl (fun acc (b, j) => intListAdd acc (intListScale b (intListCheb j))) []

private lemma polyOfIntList_add (as bs : List ℤ) :
    polyOfIntList (intListAdd as bs) = polyOfIntList as + polyOfIntList bs := by
  induction as generalizing bs with
  | nil => simp [intListAdd, polyOfIntList]
  | cons a as ih =>
    cases bs with
    | nil => simp [intListAdd, polyOfIntList]
    | cons b bs =>
      simp only [intListAdd, polyOfIntList, ih, Int.cast_add, map_add]
      ring

private lemma polyOfIntList_neg (as : List ℤ) :
    polyOfIntList (intListNeg as) = -polyOfIntList as := by
  induction as with
  | nil => simp [intListNeg, polyOfIntList]
  | cons a as ih =>
    simp only [intListNeg, polyOfIntList, ih, Int.cast_neg, map_neg]
    ring

private lemma polyOfIntList_sub (as bs : List ℤ) :
    polyOfIntList (intListSub as bs) = polyOfIntList as - polyOfIntList bs := by
  rw [intListSub, polyOfIntList_add, polyOfIntList_neg, sub_eq_add_neg]

private lemma polyOfIntList_scale (c : ℤ) (as : List ℤ) :
    polyOfIntList (intListScale c as) = Polynomial.C (c : ℚ) * polyOfIntList as := by
  induction as with
  | nil => simp [intListScale, polyOfIntList]
  | cons a as ih =>
    simp only [intListScale, polyOfIntList, ih, Int.cast_mul, map_mul]
    ring

private lemma polyOfIntList_mul (as bs : List ℤ) :
    polyOfIntList (intListMul as bs) = polyOfIntList as * polyOfIntList bs := by
  induction as with
  | nil => simp [intListMul, polyOfIntList]
  | cons a as ih =>
    simp only [intListMul, polyOfIntList_add, polyOfIntList_scale, polyOfIntList, ih,
      Int.cast_zero, map_zero, zero_add]
    ring

private lemma polyOfIntList_cheb (n : ℕ) :
    polyOfIntList (intListCheb n) = shiftedChebPoly n := by
  match n with
  | 0 => simp [intListCheb, shiftedChebPoly, polyOfIntList]
  | 1 =>
    simp only [intListCheb, shiftedChebPoly, polyOfIntList, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, mul_zero, add_zero, map_neg, map_one]
    ring
  | n + 2 =>
    simp only [intListCheb, shiftedChebPoly, polyOfIntList_sub, polyOfIntList_mul,
      polyOfIntList_cheb (n + 1), polyOfIntList_cheb n]
    have hlin : polyOfIntList [-2, 4] = Polynomial.C 2 * (Polynomial.C 2 * Polynomial.X - 1) := by
      simp only [polyOfIntList, Int.cast_neg, Int.cast_ofNat, mul_zero, add_zero, map_neg]
      have h4 : (4 : ℚ) = 2 * 2 := by norm_num
      rw [h4, map_mul]
      ring
    rw [hlin]

private lemma polyOfIntList_shape (coeffs : List ℤ) :
    polyOfIntList (intListShape coeffs) = chebShapePoly coeffs := by
  unfold intListShape chebShapePoly
  suffices ∀ (xs : List (ℤ × ℕ)) (acc : List ℤ),
      polyOfIntList (xs.foldl (fun a (b, j) => intListAdd a (intListScale b (intListCheb j))) acc) =
      xs.foldl (fun a (b, j) => a + Polynomial.C (b : ℚ) * shiftedChebPoly j) (polyOfIntList acc) by
    simpa [polyOfIntList] using this coeffs.zipIdx []
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    rcases x with ⟨b, j⟩
    simp only [List.foldl_cons]
    rw [ih, polyOfIntList_add, polyOfIntList_scale, polyOfIntList_cheb]

private lemma polyOfIntList_coeff (cs : List ℤ) (i : ℕ) :
    (polyOfIntList cs).coeff i = ((cs.getD i 0 : ℤ) : ℚ) := by
  induction cs generalizing i with
  | nil => simp [polyOfIntList]
  | cons c cs ih =>
    cases i with
    | zero => simp [polyOfIntList]
    | succ i =>
      simp only [polyOfIntList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

private lemma polyOfIntList_natDegree_lt (cs : List ℤ) (hcs : cs ≠ []) :
    (polyOfIntList cs).natDegree < cs.length := by
  by_cases h0 : polyOfIntList cs = 0
  · rw [h0, Polynomial.natDegree_zero]
    exact List.length_pos_of_ne_nil hcs
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [polyOfIntList_coeff]
    have hget : cs.getD m 0 = 0 := by
      simp [List.getD, List.getElem?_eq_none hm]
    rw [hget]
    norm_num

/-- Common denominators `L16 = lcm(1..16) = 720720` and `L33 = lcm(1..33) = 144403552893600`. -/
private def L16 : ℕ := 720720
private def L33 : ℕ := 144403552893600

private lemma dvd_L16 {i : ℕ} (hi : i < 16) : (i + 1) ∣ L16 := by
  interval_cases i <;> decide

private lemma dvd_L33 {i : ℕ} (hi : i < 33) : (i + 1) ∣ L33 := by
  interval_cases i <;> decide

private def intListScaledIntAux (L : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | i, c :: cs => c * ((L / (i + 1) : ℕ) : ℤ) + intListScaledIntAux L (i + 1) cs

private def intListScaledInt (L : ℕ) (cs : List ℤ) : ℤ :=
  intListScaledIntAux L 0 cs

private lemma intListScaledIntAux_eq (L : ℕ) (cs : List ℤ) (k : ℕ) :
    intListScaledIntAux L k cs =
      ∑ j ∈ Finset.range cs.length, (cs.getD j 0) * ((L / (k + j + 1) : ℕ) : ℤ) := by
  induction cs generalizing k with
  | nil => simp [intListScaledIntAux]
  | cons c cs ih =>
    simp only [intListScaledIntAux, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, add_zero, ih]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have : k + 1 + j + 1 = k + (j + 1) + 1 := by omega
    rw [this]

private lemma polyIntegral01_of_intList_L33 (cs : List ℤ) (hlen : cs.length ≤ 33) :
    polyIntegral01 (polyOfIntList cs) = (intListScaledInt L33 cs : ℚ) / (L33 : ℚ) := by
  by_cases hnil : cs = []
  · subst hnil; simp [polyOfIntList, polyIntegral01, intListScaledInt, intListScaledIntAux]
  · have hdeg := polyOfIntList_natDegree_lt cs hnil
    rw [polyIntegral01_eq_sum_of_le hdeg, intListScaledInt, intListScaledIntAux_eq]
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [polyOfIntList_coeff, zero_add]
    have hdvd : (i + 1) ∣ L33 := dvd_L33 (lt_of_lt_of_le hi hlen)
    have hmul : ((L33 / (i + 1) : ℕ) : ℚ) * (i + 1 : ℚ) = (L33 : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hLne : (L33 : ℚ) ≠ 0 := by decide
    have hine : (i + 1 : ℚ) ≠ 0 := by positivity
    rw [Int.cast_mul, Int.cast_natCast, div_eq_div_iff hine hLne]
    linear_combination ((cs.getD i 0 : ℤ) : ℚ) * hmul.symm

private lemma polyIntegral01_of_intList_L16 (cs : List ℤ) (hlen : cs.length ≤ 16) :
    polyIntegral01 (polyOfIntList cs) = (intListScaledInt L16 cs : ℚ) / (L16 : ℚ) := by
  by_cases hnil : cs = []
  · subst hnil; simp [polyOfIntList, polyIntegral01, intListScaledInt, intListScaledIntAux]
  · have hdeg := polyOfIntList_natDegree_lt cs hnil
    rw [polyIntegral01_eq_sum_of_le hdeg, intListScaledInt, intListScaledIntAux_eq]
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [polyOfIntList_coeff, zero_add]
    have hdvd : (i + 1) ∣ L16 := dvd_L16 (lt_of_lt_of_le hi hlen)
    have hmul : ((L16 / (i + 1) : ℕ) : ℚ) * (i + 1 : ℚ) = (L16 : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hLne : (L16 : ℚ) ≠ 0 := by decide
    have hine : (i + 1 : ℚ) ≠ 0 := by positivity
    rw [Int.cast_mul, Int.cast_natCast, div_eq_div_iff hine hLne]
    linear_combination ((cs.getD i 0 : ℤ) : ℚ) * hmul.symm

private def intListNegScaledPrimAux (L : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, c :: cs => (-c * ((L / (i + 1) : ℕ) : ℤ)) :: intListNegScaledPrimAux L (i + 1) cs

private lemma intListNegScaledPrimAux_getD (L : ℕ) (cs : List ℤ) (k j : ℕ) :
    (intListNegScaledPrimAux L k cs).getD j 0 =
      -(cs.getD j 0) * ((L / (k + j + 1) : ℕ) : ℤ) := by
  induction cs generalizing k j with
  | nil => simp [intListNegScaledPrimAux]
  | cons c cs ih =>
    cases j with
    | zero => simp [intListNegScaledPrimAux]
    | succ j =>
      simp only [intListNegScaledPrimAux, List.getD_cons_succ, ih]
      have : k + 1 + j + 1 = k + (j + 1) + 1 := by omega
      rw [this]

private lemma intListNegScaledPrimAux_length (L : ℕ) (cs : List ℤ) (k : ℕ) :
    (intListNegScaledPrimAux L k cs).length = cs.length := by
  induction cs generalizing k with
  | nil => rfl
  | cons _ _ ih => simp [intListNegScaledPrimAux, ih]

private def intListTailDiffL16 (xg2 : List ℤ) : List ℤ :=
  intListScaledInt L16 xg2 :: intListNegScaledPrimAux L16 0 xg2

private lemma polyOfIntList_tailDiffL16 (xg2 : List ℤ) (hlen : xg2.length ≤ 16) :
    polyOfIntList (intListTailDiffL16 xg2) =
      Polynomial.C (L16 : ℚ) *
        (Polynomial.C (polyIntegral01 (polyOfIntList xg2)) -
          polyPrimitive0 (polyOfIntList xg2)) := by
  ext n
  cases n with
  | zero =>
    rw [polyOfIntList_coeff, intListTailDiffL16, List.getD_cons_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_zero]
    have hp0 : (polyPrimitive0 (polyOfIntList xg2)).coeff 0 = 0 := by
      unfold polyPrimitive0
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      rw [Polynomial.coeff_monomial]
      simp
    rw [hp0, sub_zero, polyIntegral01_of_intList_L16 xg2 hlen]
    have hLne : (L16 : ℚ) ≠ 0 := by decide
    field_simp
  | succ i =>
    rw [polyOfIntList_coeff, intListTailDiffL16, List.getD_cons_succ,
      intListNegScaledPrimAux_getD, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_succ, zero_sub, mul_neg]
    have hprim_coeff :
        (polyPrimitive0 (polyOfIntList xg2)).coeff (i + 1) =
          (polyOfIntList xg2).coeff i / (i + 1 : ℚ) := by
      unfold polyPrimitive0
      rw [Polynomial.finsetSum_coeff]
      by_cases hi : i < (polyOfIntList xg2).natDegree + 1
      · rw [Finset.sum_eq_single i]
        · rw [Polynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        · intro j _ hji
          rw [Polynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd (by omega) hji)]
        · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
      · push Not at hi
        have hsum0 : (∑ j ∈ Finset.range ((polyOfIntList xg2).natDegree + 1),
            (Polynomial.monomial (j + 1) ((polyOfIntList xg2).coeff j / (j + 1 : ℚ))).coeff (i + 1)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          rw [Polynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => by omega)]
        rw [hsum0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
    rw [hprim_coeff, polyOfIntList_coeff]
    by_cases hilt : i < xg2.length
    · have hdvd : (i + 1) ∣ L16 := dvd_L16 (lt_of_lt_of_le hilt hlen)
      have hmul : ((L16 / (i + 1) : ℕ) : ℚ) * (i + 1 : ℚ) = (L16 : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hine : (i + 1 : ℚ) ≠ 0 := by positivity
      rw [Int.cast_mul, Int.cast_neg, Int.cast_natCast, neg_mul, neg_inj,
        mul_div_assoc', eq_div_iff hine]
      linear_combination ((xg2.getD i 0 : ℤ) : ℚ) * hmul
    · push Not at hilt
      have h0 : xg2.getD i 0 = 0 := by simp [List.getD, List.getElem?_eq_none hilt]
      rw [h0]
      simp

/-! ### Part 3: Computable Integer Moment Checker & Rational Envelope Soundness -/

private structure WitnessCert where
  a1n : ℤ
  a1d : ℤ
  a2n : ℤ
  a2d : ℤ
  a3n : ℤ
  a3d : ℤ
  d_hi : ℚ
  c54_hi : ℚ
  q_hi : ℚ

private def WitnessCert.a1_hi (c : WitnessCert) : ℚ := (c.a1n : ℚ) / (c.a1d : ℚ)
private def WitnessCert.a2_hi (c : WitnessCert) : ℚ := (c.a2n : ℚ) / (c.a2d : ℚ)
private def WitnessCert.a3_hi (c : WitnessCert) : ℚ := (c.a3n : ℚ) / (c.a3d : ℚ)

private def s3_lo : ℚ := 519615242 / 100000000

private lemma s3_lo_le_three_sqrt_three : (s3_lo : ℝ) ≤ 3 * Real.sqrt 3 := by
  have hsq : ((s3_lo : ℝ)) ^ 2 ≤ (3 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    dsimp only [s3_lo]
    norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- Pure-integer computable moment certificate check (zero `ℚ` / `Rat.div` in kernel `decide`). -/
private def checkIntMoments (cheb : List ℤ) (cert : WitnessCert) : Bool :=
  let g := intListShape cheb
  let g2 := intListMul g g
  let xg2 := 0 :: g2
  let g4 := intListMul g2 g2
  let hInt := intListTailDiffL16 xg2
  let h2 := intListMul hInt hInt
  let nI := intListScaledInt L33 g2
  let n1 := intListScaledInt L33 xg2
  let n2 := intListScaledInt L33 g4
  let n3 := intListScaledInt L33 h2
  decide (g2.length ≤ 33 ∧ xg2.length ≤ 16 ∧ g4.length ≤ 33 ∧ h2.length ≤ 33 ∧
    0 < nI ∧ 0 ≤ n1 ∧ 0 ≤ n2 ∧ 0 ≤ n3 ∧
    0 < cert.a1d ∧ 0 < cert.a2d ∧ 0 < cert.a3d ∧
    n1 * cert.a1d ≤ cert.a1n * nI ∧
    n2 * (L33 : ℤ) * cert.a2d ≤ cert.a2n * nI ^ 2 ∧
    n3 * (L33 : ℤ) * cert.a3d ≤ cert.a3n * (L16 : ℤ) ^ 2 * nI ^ 2)

/-- Rational algebraic envelope conditions for one witness (verified via `norm_num`). -/
private def CertRatCond (w : SFMeanWitness) (cert : WitnessCert) : Prop :=
  let a1 := cert.a1_hi
  let a2 := cert.a2_hi
  let a3 := cert.a3_hi
  let K_hi : ℚ := a3 * w.h ^ 3 * cert.c54_hi / s3_lo
  0 < w.h ∧ 0 < w.c ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧
  0 ≤ cert.d_hi ∧ 0 < cert.c54_hi ∧ 0 < cert.q_hi ∧
  w.c ^ 5 ≤ cert.c54_hi ^ 4 ∧
  (if w.R0 = 0 then cert.d_hi = 0
   else w.h ^ 17 ≤ cert.d_hi ^ 17 * (w.R0 : ℚ) ^ 5 ∧
     cert.d_hi < (if w.ih = .IH1 then (1 / 2 : ℚ) else 1)) ∧
  (match w.ih with
   | .IH1 =>
       3 * K_hi ≤ 16 * cert.q_hi ^ 5 ∧
       cert.q_hi ^ 4 ≤ (1 / 2 : ℚ) ∧
       cert.d_hi * a1 ≤ (1 / 2 : ℚ) ∧
       0 < 2 * ((1 / 2 : ℚ) - cert.d_hi * a1) ^ 2 -
             w.c * a2 / w.h - (10 / 3 : ℚ) * cert.q_hi ^ 8
   | .IH3 =>
       (1 : ℚ) ≤ 8 * cert.q_hi ^ 4 ∧
       cert.d_hi * a1 ≤ 1 ∧
       0 < (1 - cert.d_hi * a1) ^ 2 -
             w.c * a2 / w.h - K_hi * cert.q_hi)

private lemma rat_le_of_int_cross {n d a b : ℤ} (hd : 0 < d) (hb : 0 < b)
    (h : n * b ≤ a * d) : (n : ℚ) / (d : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ hdq hbq]
  exact_mod_cast h

private lemma checkWitnessCert_sound (w : SFMeanWitness) (cert : WitnessCert)
    (hint : checkIntMoments w.cheb cert = true) (hrat : CertRatCond w cert) :
    let P := chebWeightPoly w.cheb
    let f : ℝ → ℝ := fun x => Polynomial.aeval x P
    0 < polyIntegral01 ((chebShapePoly w.cheb) ^ 2) ∧
    (∀ x : ℝ, 0 ≤ f x) ∧
    (∫ x in (0 : ℝ)..1, f x) = 1 ∧
    weightMoment1 f = (polyIntegral01 (Polynomial.X * P) : ℝ) ∧
    weightMoment2 f = (polyIntegral01 (P ^ 2) : ℝ) ∧
    weightMoment3 f =
      (polyIntegral01
        ((Polynomial.C (polyIntegral01 (Polynomial.X * P)) -
          polyPrimitive0 (Polynomial.X * P)) ^ 2) : ℝ) ∧
    (0 < w.R0 →
      ∀ R : ℝ, (w.R0 : ℝ) ≤ R →
        let δ : ℝ := (w.h : ℝ) * R ^ (-(5 / 17 : ℝ))
        δ < (if w.ih = .IH1 then (1 / 2 : ℝ) else 1) ∧
        0 < sfMeanResidual w.ih (weightMoment1 f) (weightMoment2 f) (weightMoment3 f)
          (w.h : ℝ) (w.c : ℝ) δ) ∧
    (w.R0 = 0 →
      0 < sfMeanResidual w.ih (weightMoment1 f) (weightMoment2 f) (weightMoment3 f)
        (w.h : ℝ) (w.c : ℝ) 0) := by
  dsimp only [checkIntMoments] at hint
  have ⟨hg2_len, hxg2_len, hg4_len, hh2_len, hnI_pos, hn1_nn, _hn2_nn, _hn3_nn,
      ha1d_pos, ha2d_pos, ha3d_pos, hm1_int, hm2_int, hm3_int⟩ := of_decide_eq_true hint
  dsimp only [CertRatCond] at hrat
  rcases hrat with ⟨hh_pos, hc_pos, _ha1_nn, _ha2_nn, _ha3_nn, hd_nn, hc54_pos, hq_pos,
    hc54_rat, hdCond, hresCond⟩
  set g := intListShape w.cheb
  set g2 := intListMul g g
  set xg2 := 0 :: g2
  set g4 := intListMul g2 g2
  set hInt := intListTailDiffL16 xg2
  set h2 := intListMul hInt hInt
  set nI := intListScaledInt L33 g2
  set n1 := intListScaledInt L33 xg2
  set n2 := intListScaledInt L33 g4
  set n3 := intListScaledInt L33 h2
  -- Relate Polynomial ℚ expressions to List ℤ reflections
  have hg2_poly : (chebShapePoly w.cheb) ^ 2 = polyOfIntList g2 := by
    rw [sq, ← polyOfIntList_shape, ← polyOfIntList_mul]
  have hxg2_poly : Polynomial.X * (chebShapePoly w.cheb) ^ 2 = polyOfIntList xg2 := by
    rw [hg2_poly]; simp [xg2, polyOfIntList]
  have hg4_poly : ((chebShapePoly w.cheb) ^ 2) ^ 2 = polyOfIntList g4 := by
    rw [sq, hg2_poly, ← polyOfIntList_mul]
  have hI_eq : polyIntegral01 ((chebShapePoly w.cheb) ^ 2) = (nI : ℚ) / (L33 : ℚ) := by
    rw [hg2_poly, polyIntegral01_of_intList_L33 g2 hg2_len]
  have hL33_pos : (0 : ℚ) < (L33 : ℚ) := by decide
  have hL16_pos : (0 : ℚ) < (L16 : ℚ) := by decide
  have hI_pos : 0 < polyIntegral01 ((chebShapePoly w.cheb) ^ 2) := by
    rw [hI_eq]
    exact div_pos (by exact_mod_cast hnI_pos) hL33_pos
  -- First 6 conjuncts from generic polynomial integration
  obtain ⟨hf_nn, hf_int1, hm1_eq, hm2_eq, hm3_eq⟩ := weight_moments_from_poly w.cheb hI_pos
  intro P f
  -- Rational upper bounds on exact moments a1, a2, a3
  have ha1_eq : polyIntegral01 (Polynomial.X * P) = (n1 : ℚ) / (nI : ℚ) := by
    dsimp only [P, chebWeightPoly]
    rw [show Polynomial.X * (Polynomial.C (polyIntegral01 ((chebShapePoly w.cheb) ^ 2))⁻¹ *
          (chebShapePoly w.cheb) ^ 2) =
        Polynomial.C (polyIntegral01 ((chebShapePoly w.cheb) ^ 2))⁻¹ *
          (Polynomial.X * (chebShapePoly w.cheb) ^ 2) by ring]
    rw [polyIntegral01_C_mul, hxg2_poly, polyIntegral01_of_intList_L33 xg2 (by omega), hI_eq]
    have hLne : (L33 : ℚ) ≠ 0 := ne_of_gt hL33_pos
    have hnIne : (nI : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hnI_pos
    field_simp; rfl
  have ha1_rat : polyIntegral01 (Polynomial.X * P) ≤ cert.a1_hi := by
    rw [ha1_eq, WitnessCert.a1_hi]
    exact rat_le_of_int_cross hnI_pos ha1d_pos hm1_int
  have ha1_nonneg : 0 ≤ polyIntegral01 (Polynomial.X * P) := by
    rw [ha1_eq]
    exact div_nonneg (by exact_mod_cast hn1_nn) (le_of_lt (by exact_mod_cast hnI_pos))
  have ha2_rat : polyIntegral01 (P ^ 2) ≤ cert.a2_hi := by
    have heq : polyIntegral01 (P ^ 2) = ((n2 * (L33 : ℤ) : ℤ) : ℚ) / ((nI ^ 2 : ℤ) : ℚ) := by
      dsimp only [P, chebWeightPoly]
      rw [mul_pow, ← map_pow, polyIntegral01_C_mul, hg4_poly,
        polyIntegral01_of_intList_L33 g4 hg4_len, hI_eq]
      have hLne : (L33 : ℚ) ≠ 0 := ne_of_gt hL33_pos
      have hnIne : (nI : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hnI_pos
      push_cast; field_simp; rfl
    rw [heq, WitnessCert.a2_hi]
    exact rat_le_of_int_cross (sq_pos_of_pos hnI_pos) ha2d_pos hm2_int
  have ha3_rat :
      polyIntegral01
        ((Polynomial.C (polyIntegral01 (Polynomial.X * P)) -
          polyPrimitive0 (Polynomial.X * P)) ^ 2) ≤ cert.a3_hi := by
    have hscale_diff :
        Polynomial.C (polyIntegral01 (Polynomial.X * P)) - polyPrimitive0 (Polynomial.X * P) =
        Polynomial.C ((polyIntegral01 ((chebShapePoly w.cheb) ^ 2) * (L16 : ℚ))⁻¹) *
          polyOfIntList hInt := by
      have hXP : Polynomial.X * P =
          Polynomial.C (polyIntegral01 ((chebShapePoly w.cheb) ^ 2))⁻¹ * polyOfIntList xg2 := by
        dsimp only [P, chebWeightPoly]; rw [← hxg2_poly]; ring
      rw [hXP, polyIntegral01_C_mul, polyPrimitive0_C_mul, map_mul, ← mul_sub,
        polyOfIntList_tailDiffL16 xg2 hxg2_len, ← mul_assoc, ← map_mul]
      have hL16_ne : (L16 : ℚ) ≠ 0 := ne_of_gt hL16_pos
      have hinv : (polyIntegral01 ((chebShapePoly w.cheb) ^ 2) * (L16 : ℚ))⁻¹ * (L16 : ℚ) =
          (polyIntegral01 ((chebShapePoly w.cheb) ^ 2))⁻¹ := by
        field_simp
      rw [hinv]
    have heq :
        polyIntegral01
          ((Polynomial.C (polyIntegral01 (Polynomial.X * P)) -
            polyPrimitive0 (Polynomial.X * P)) ^ 2) =
        ((n3 * (L33 : ℤ) : ℤ) : ℚ) / (((L16 : ℤ) ^ 2 * nI ^ 2 : ℤ) : ℚ) := by
      have hh2_poly : (polyOfIntList hInt) ^ 2 = polyOfIntList h2 := by
        rw [sq, ← polyOfIntList_mul]
      rw [hscale_diff, mul_pow, ← map_pow, polyIntegral01_C_mul, hh2_poly,
        polyIntegral01_of_intList_L33 h2 hh2_len, hI_eq]
      have hL33_ne : (L33 : ℚ) ≠ 0 := ne_of_gt hL33_pos
      have hL16_ne : (L16 : ℚ) ≠ 0 := ne_of_gt hL16_pos
      have hnIne : (nI : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hnI_pos
      push_cast; field_simp; rfl
    rw [heq, WitnessCert.a3_hi]
    have hden_pos : (0 : ℤ) < (L16 : ℤ) ^ 2 * nI ^ 2 := by
      have h1 : (0 : ℤ) < (L16 : ℤ) := by decide
      positivity
    have hm3' : n3 * (L33 : ℤ) * cert.a3d ≤ cert.a3n * ((L16 : ℤ) ^ 2 * nI ^ 2) := by linarith
    exact rat_le_of_int_cross hden_pos ha3d_pos hm3'
  -- Lift bounds to ℝ
  have ha1_le : weightMoment1 f ≤ (cert.a1_hi : ℝ) := by rw [hm1_eq]; exact_mod_cast ha1_rat
  have ha1_nnR : 0 ≤ weightMoment1 f := by rw [hm1_eq]; exact_mod_cast ha1_nonneg
  have ha2_le : weightMoment2 f ≤ (cert.a2_hi : ℝ) := by rw [hm2_eq]; exact_mod_cast ha2_rat
  have ha3_le : weightMoment3 f ≤ (cert.a3_hi : ℝ) := by rw [hm3_eq]; exact_mod_cast ha3_rat
  have ha3_nnR : 0 ≤ weightMoment3 f := by
    unfold weightMoment3
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hh_posR : (0 : ℝ) < (w.h : ℝ) := by exact_mod_cast hh_pos
  have hc_posR : (0 : ℝ) < (w.c : ℝ) := by exact_mod_cast hc_pos
  have hc54_posR : (0 : ℝ) < (cert.c54_hi : ℝ) := by exact_mod_cast hc54_pos
  have hq_posR : (0 : ℝ) < (cert.q_hi : ℝ) := by exact_mod_cast hq_pos
  have hc54_real : (w.c : ℝ) ^ (5 / 4 : ℝ) ≤ (cert.c54_hi : ℝ) := by
    have h4 : ((w.c : ℝ) ^ (5 / 4 : ℝ)) ^ 4 ≤ (cert.c54_hi : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc_posR)]
      norm_num
      exact_mod_cast hc54_rat
    by_contra hlt
    push Not at hlt
    have : (cert.c54_hi : ℝ) ^ 4 < ((w.c : ℝ) ^ (5 / 4 : ℝ)) ^ 4 :=
      pow_lt_pow_left₀ hlt (le_of_lt hc54_posR) (by norm_num)
    linarith
  set K : ℝ := weightMoment3 f * (w.h : ℝ) ^ 3 * (w.c : ℝ) ^ (5 / 4 : ℝ) / (3 * Real.sqrt 3)
  set K_hi : ℚ := cert.a3_hi * w.h ^ 3 * cert.c54_hi / s3_lo
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hK_le : K ≤ (K_hi : ℝ) := by
    dsimp only [K, K_hi]
    push_cast
    have hnum : weightMoment3 f * (w.h : ℝ) ^ 3 * (w.c : ℝ) ^ (5 / 4 : ℝ) ≤
        (cert.a3_hi : ℝ) * (w.h : ℝ) ^ 3 * (cert.c54_hi : ℝ) := by
      have h1 : weightMoment3 f * (w.h : ℝ) ^ 3 ≤ (cert.a3_hi : ℝ) * (w.h : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right ha3_le (by positivity)
      exact mul_le_mul h1 hc54_real (Real.rpow_nonneg (le_of_lt hc_posR) _) (by positivity)
    have hs3_pos : (0 : ℝ) < (s3_lo : ℝ) := by dsimp only [s3_lo]; norm_num
    exact div_le_div₀ (by positivity) hnum hs3_pos s3_lo_le_three_sqrt_three
  -- Master helper: for ANY δ with 0 ≤ δ ≤ cert.d_hi, 0 < sfMeanResidual ... δ
  have hres_of_delta : ∀ δ : ℝ, 0 ≤ δ → δ ≤ (cert.d_hi : ℝ) →
      0 < sfMeanResidual w.ih (weightMoment1 f) (weightMoment2 f) (weightMoment3 f)
        (w.h : ℝ) (w.c : ℝ) δ := by
    intro δ hδ_nn hδ_le
    unfold sfMeanResidual
    cases hih : w.ih
    · -- IH1
      rw [hih] at hresCond
      rcases hresCond with ⟨hq5, hq4, hda1, hpos_res⟩
      dsimp only
      set q : ℝ := (3 * K / 16) ^ (1 / 5 : ℝ)
      have hq_nn : 0 ≤ q := Real.rpow_nonneg (by positivity) _
      have hq_le : q ≤ (cert.q_hi : ℝ) := by
        have h5 : q ^ 5 ≤ (cert.q_hi : ℝ) ^ 5 := by
          dsimp only [q]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
          have hq5R : 3 * (K_hi : ℝ) ≤ 16 * (cert.q_hi : ℝ) ^ 5 := by
            have h := (Rat.cast_le (K := ℝ)).mpr hq5
            push_cast at h; exact h
          linarith
        by_contra hlt
        push Not at hlt
        have : (cert.q_hi : ℝ) ^ 5 < q ^ 5 :=
          pow_lt_pow_left₀ hlt (le_of_lt hq_posR) (by norm_num)
        linarith
      have hQ0_eq : min (1 / 2 : ℝ) ((3 * K / 16) ^ (4 / 5 : ℝ)) = q ^ 4 := by
        have h4 : (3 * K / 16) ^ (4 / 5 : ℝ) = q ^ 4 := by
          dsimp only [q]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h4, min_eq_right]
        have hq4R : (cert.q_hi : ℝ) ^ 4 ≤ 1 / 2 := by
          have h := (Rat.cast_le (K := ℝ)).mpr hq4
          push_cast at h; exact h
        exact le_trans (pow_le_pow_left₀ hq_nn hq_le 4) hq4R
      have hq5_eq : q ^ 5 = 3 * K / 16 := by
        dsimp only [q]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hq4_34 : (q ^ 4) ^ (3 / 4 : ℝ) = q ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nn]
        norm_num
      have hQ_term : 2 * (min (1 / 2 : ℝ) ((3 * K / 16) ^ (4 / 5 : ℝ))) ^ 2 -
          K * (min (1 / 2 : ℝ) ((3 * K / 16) ^ (4 / 5 : ℝ))) ^ (3 / 4 : ℝ) ≥
          -(10 / 3 : ℝ) * (cert.q_hi : ℝ) ^ 8 := by
        rw [hQ0_eq, hq4_34]
        have hK_q : K = (16 / 3 : ℝ) * q ^ 5 := by linarith
        have hident : 2 * (q ^ 4) ^ 2 - K * q ^ 3 = -(10 / 3 : ℝ) * q ^ 8 := by
          rw [hK_q]; ring
        rw [hident]
        have hq8 : q ^ 8 ≤ (cert.q_hi : ℝ) ^ 8 := pow_le_pow_left₀ hq_nn hq_le 8
        linarith
      have hda_le : δ * weightMoment1 f ≤ (cert.d_hi : ℝ) * (cert.a1_hi : ℝ) :=
        mul_le_mul hδ_le ha1_le ha1_nnR (by exact_mod_cast hd_nn)
      have hda_half : (cert.d_hi : ℝ) * (cert.a1_hi : ℝ) ≤ 1 / 2 := by
        have h := (Rat.cast_le (K := ℝ)).mpr hda1
        push_cast at h; exact h
      have hsq_term : ((1 / 2 : ℝ) - (cert.d_hi : ℝ) * (cert.a1_hi : ℝ)) ^ 2 ≤
          ((1 / 2 : ℝ) - δ * weightMoment1 f) ^ 2 := by
        have h1 : 0 ≤ (1 / 2 : ℝ) - (cert.d_hi : ℝ) * (cert.a1_hi : ℝ) := by linarith
        have h2 : (1 / 2 : ℝ) - (cert.d_hi : ℝ) * (cert.a1_hi : ℝ) ≤
            (1 / 2 : ℝ) - δ * weightMoment1 f := by linarith
        nlinarith
      have ha2_term : (w.c : ℝ) * weightMoment2 f / (w.h : ℝ) ≤
          (w.c : ℝ) * (cert.a2_hi : ℝ) / (w.h : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_le (le_of_lt hc_posR))
          (le_of_lt hh_posR)
      have hposR : (0 : ℝ) <
          2 * ((1 / 2 : ℝ) - (cert.d_hi : ℝ) * (cert.a1_hi : ℝ)) ^ 2 -
            (w.c : ℝ) * (cert.a2_hi : ℝ) / (w.h : ℝ) -
            (10 / 3 : ℝ) * (cert.q_hi : ℝ) ^ 8 := by
        have h := (Rat.cast_lt (K := ℝ)).mpr hpos_res
        push_cast at h; exact h
      linarith
    · -- IH3
      rw [hih] at hresCond
      rcases hresCond with ⟨hq4, hda1, hpos_res⟩
      dsimp only
      have hhalf34 : ((1 / 2 : ℝ)) ^ (3 / 4 : ℝ) ≤ (cert.q_hi : ℝ) := by
        have h4 : (((1 / 2 : ℝ)) ^ (3 / 4 : ℝ)) ^ 4 ≤ (cert.q_hi : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
          have hq4R : (1 : ℝ) ≤ 8 * (cert.q_hi : ℝ) ^ 4 := by
            have h := (Rat.cast_le (K := ℝ)).mpr hq4
            push_cast at h; exact h
          linarith
        by_contra hlt
        push Not at hlt
        have : (cert.q_hi : ℝ) ^ 4 < (((1 / 2 : ℝ)) ^ (3 / 4 : ℝ)) ^ 4 :=
          pow_lt_pow_left₀ hlt (le_of_lt hq_posR) (by norm_num)
        linarith
      have hK_term : K * ((1 / 2 : ℝ)) ^ (3 / 4 : ℝ) ≤ (K_hi : ℝ) * (cert.q_hi : ℝ) :=
        mul_le_mul hK_le hhalf34 (by positivity) (by
          have : (0 : ℝ) ≤ K := hK_nn; linarith)
      have hda_le : δ * weightMoment1 f ≤ (cert.d_hi : ℝ) * (cert.a1_hi : ℝ) :=
        mul_le_mul hδ_le ha1_le ha1_nnR (by exact_mod_cast hd_nn)
      have hda_one : (cert.d_hi : ℝ) * (cert.a1_hi : ℝ) ≤ 1 := by
        have h := (Rat.cast_le (K := ℝ)).mpr hda1
        push_cast at h; exact h
      have hsq_term : (1 - (cert.d_hi : ℝ) * (cert.a1_hi : ℝ)) ^ 2 ≤
          (1 - δ * weightMoment1 f) ^ 2 := by
        have h1 : 0 ≤ 1 - (cert.d_hi : ℝ) * (cert.a1_hi : ℝ) := by linarith
        have h2 : 1 - (cert.d_hi : ℝ) * (cert.a1_hi : ℝ) ≤ 1 - δ * weightMoment1 f := by linarith
        nlinarith
      have ha2_term : (w.c : ℝ) * weightMoment2 f / (w.h : ℝ) ≤
          (w.c : ℝ) * (cert.a2_hi : ℝ) / (w.h : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_le (le_of_lt hc_posR))
          (le_of_lt hh_posR)
      have hposR : (0 : ℝ) <
          (1 - (cert.d_hi : ℝ) * (cert.a1_hi : ℝ)) ^ 2 -
            (w.c : ℝ) * (cert.a2_hi : ℝ) / (w.h : ℝ) -
            (K_hi : ℝ) * (cert.q_hi : ℝ) := by
        have h := (Rat.cast_lt (K := ℝ)).mpr hpos_res
        push_cast at h; exact h
      linarith
  refine ⟨hI_pos, hf_nn, hf_int1, hm1_eq, hm2_eq, hm3_eq, ?_, ?_⟩
  -- Goal 7: 0 < w.R0
  · intro hR0_pos R hR_ge
    have hR0_ne : w.R0 ≠ 0 := Nat.ne_of_gt hR0_pos
    rw [ite_eq_right_iff.mpr (fun h => absurd h hR0_ne)] at hdCond
    rcases hdCond with ⟨hd17, hd_lt⟩
    have hR0_posR : (0 : ℝ) < (w.R0 : ℝ) := by exact_mod_cast hR0_pos
    have hR_posR : (0 : ℝ) < R := lt_of_lt_of_le hR0_posR hR_ge
    set δ : ℝ := (w.h : ℝ) * R ^ (-(5 / 17 : ℝ))
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
    have hδ_le_dhi : δ ≤ (cert.d_hi : ℝ) := by
      have hR_mono : R ^ (-(5 / 17 : ℝ)) ≤ (w.R0 : ℝ) ^ (-(5 / 17 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hR0_posR hR_ge (by norm_num)
      have hδ_le0 : δ ≤ (w.h : ℝ) * (w.R0 : ℝ) ^ (-(5 / 17 : ℝ)) :=
        mul_le_mul_of_nonneg_left hR_mono (le_of_lt hh_posR)
      have h0_le : (w.h : ℝ) * (w.R0 : ℝ) ^ (-(5 / 17 : ℝ)) ≤ (cert.d_hi : ℝ) := by
        have h17 : ((w.h : ℝ) * (w.R0 : ℝ) ^ (-(5 / 17 : ℝ))) ^ 17 ≤ (cert.d_hi : ℝ) ^ 17 := by
          rw [mul_pow, ← Real.rpow_natCast ((w.R0 : ℝ) ^ (-(5 / 17 : ℝ))) 17,
            ← Real.rpow_mul (le_of_lt hR0_posR)]
          norm_num
          rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hR0_posR 5)]
          have h := (Rat.cast_le (K := ℝ)).mpr hd17
          push_cast at h; exact h
        by_contra hlt
        push Not at hlt
        have : (cert.d_hi : ℝ) ^ 17 < ((w.h : ℝ) * (w.R0 : ℝ) ^ (-(5 / 17 : ℝ))) ^ 17 :=
          pow_lt_pow_left₀ hlt (by exact_mod_cast hd_nn) (by norm_num)
        linarith
      exact le_trans hδ_le0 h0_le
    refine ⟨?_, hres_of_delta δ hδ_nn hδ_le_dhi⟩
    have hd_ltR : (cert.d_hi : ℝ) < (if w.ih = .IH1 then (1 / 2 : ℝ) else 1) := by
      split_ifs at hd_lt ⊢
      · have h := (Rat.cast_lt (K := ℝ)).mpr hd_lt
        push_cast at h; exact h
      · have h := (Rat.cast_lt (K := ℝ)).mpr hd_lt
        push_cast at h; exact h
    exact lt_of_le_of_lt hδ_le_dhi hd_ltR
  -- Goal 8: w.R0 = 0
  · intro _hR0_zero
    exact hres_of_delta 0 le_rfl (by exact_mod_cast hd_nn)

/-! ### Part 4: Certified Rational Envelopes for All 10 Table 3 Witnesses -/

private def cert0 : WitnessCert :=
  { a1n := 1557233, a1d := 6250000, a2n := 22343679, a2d := 12500000
    a3n := 1062529, a3d := 62500000
    d_hi := 8531637 / 50000000, c54_hi := 101889199 / 100000000, q_hi := 12072633 / 20000000 }
private def cert1 : WitnessCert :=
  { a1n := 623157, a1d := 2500000, a2n := 8938097, a2d := 5000000
    a3n := 16992023, a3d := 1000000000
    d_hi := 8746283 / 100000000, c54_hi := 3511221 / 3125000, q_hi := 3094013 / 5000000 }
private def cert2 : WitnessCert :=
  { a1n := 498631, a1d := 2000000, a2n := 178771789, a2d := 100000000
    a3n := 16988013, a3d := 1000000000
    d_hi := 4459101 / 100000000, c54_hi := 58934473 / 50000000, q_hi := 7825727 / 12500000 }
private def cert3 : WitnessCert :=
  { a1n := 3116267, a1d := 12500000, a2n := 89403397, a2d := 50000000
    a3n := 3395547, a3d := 200000000
    d_hi := 567321 / 25000000, c54_hi := 15089451 / 12500000, q_hi := 62963711 / 100000000 }
private def cert4 : WitnessCert :=
  { a1n := 29797423, a1d := 100000000, a2n := 29916363, a2d := 20000000
    a3n := 28981261, a3d := 1000000000
    d_hi := 0, c54_hi := 123711121 / 100000000, q_hi := 15831529 / 25000000 }
private def cert5 : WitnessCert :=
  { a1n := 9519419, a1d := 50000000, a2n := 7320227, a2d := 3125000
    a3n := 7565321, a3d := 1000000000
    d_hi := 2199059 / 12500000, c54_hi := 5583251 / 3125000, q_hi := 14865089 / 25000000 }
private def cert6 : WitnessCert :=
  { a1n := 24938793, a1d := 100000000, a2n := 178727507, a2d := 100000000
    a3n := 1062533, a3d := 62500000
    d_hi := 688973 / 10000000, c54_hi := 186078253 / 100000000, q_hi := 14865089 / 25000000 }
private def cert7 : WitnessCert :=
  { a1n := 19046067, a1d := 100000000, a2n := 234237399, a2d := 100000000
    a3n := 3782907, a3d := 500000000
    d_hi := 230377 / 5000000, c54_hi := 189778181 / 100000000, q_hi := 14865089 / 25000000 }
private def cert8 : WitnessCert :=
  { a1n := 19044507, a1d := 100000000, a2n := 234270759, a2d := 100000000
    a3n := 3781279, a3d := 500000000
    d_hi := 293343 / 12500000, c54_hi := 3834657 / 2000000, q_hi := 14865089 / 25000000 }
private def cert9 : WitnessCert :=
  { a1n := 19044089, a1d := 100000000, a2n := 117145349, a2d := 50000000
    a3n := 7560619, a3d := 1000000000
    d_hi := 0, c54_hi := 193767441 / 100000000, q_hi := 14865089 / 25000000 }

private lemma intOk0 : checkIntMoments
    [100000000, -112240163, -7285276, 15403340, 7821948, 1042634, -2328727, -2453214] cert0 = true := by decide
private lemma intOk1 : checkIntMoments
    [100000000, -112191600, -7576693, 15882280, 7586055, 986311, -2298723, -2425029] cert1 = true := by decide
private lemma intOk2 : checkIntMoments
    [100000000, -112165738, -7721469, 16119349, 7468007, 960268, -2283091, -2410695] cert2 = true := by decide
private lemma intOk3 : checkIntMoments
    [100000000, -112172488, -7780455, 16249382, 7406005, 938393, -2283285, -2406612] cert3 = true := by decide
private lemma intOk4 : checkIntMoments
    [100000000, -90002275, -20237522, 1527618, 1968179, 3136330, 2401533, 1242927] cert4 = true := by decide
private lemma intOk5 : checkIntMoments
    [100000000, -135259287, 20545505, 25983596, -6390428, -7792922, -701059, 3620411] cert5 = true := by decide
private lemma intOk6 : checkIntMoments
    [100000000, -112130143, -7765540, 16138568, 7453788, 970613, -2268050, -2403617] cert6 = true := by decide
private lemma intOk7 : checkIntMoments
    [100000000, -135225465, 20400048, 26256539, -6643177, -7707238, -661738, 3590069] cert7 = true := by decide
private lemma intOk8 : checkIntMoments
    [100000000, -135229244, 20392840, 26304497, -6696511, -7692455, -648337, 3588848] cert8 = true := by decide
private lemma intOk9 : checkIntMoments
    [100000000, -135228837, 20377821, 26353793, -6747472, -7677027, -637394, 3585970] cert9 = true := by decide

private lemma ratOk0 : CertRatCond
    { ih := .IH1, R0 := 100000
      cheb := [100000000, -112240163, -7285276, 15403340, 7821948, 1042634, -2328727, -2453214]
      h := 5042553937 / 1000000000, c := 101508524 / 100000000 } cert0 := by
  dsimp only [CertRatCond, WitnessCert.a1_hi, WitnessCert.a2_hi, WitnessCert.a3_hi, cert0, s3_lo]; norm_num
private lemma ratOk1 : CertRatCond
    { ih := .IH1, R0 := 1000000
      cheb := [100000000, -112191600, -7576693, 15882280, 7586055, 986311, -2298723, -2425029]
      h := 5087791755 / 1000000000, c := 109770719 / 100000000 } cert1 := by
  dsimp only [CertRatCond, WitnessCert.a1_hi, WitnessCert.a2_hi, WitnessCert.a3_hi, cert1, s3_lo]; norm_num
private lemma ratOk2 : CertRatCond
    { ih := .IH1, R0 := 10000000
      cheb := [100000000, -112165738, -7721469, 16119349, 7468007, 960268, -2283091, -2410695]
      h := 5105880604 / 1000000000, c := 114056362 / 100000000 } cert2 := by
  dsimp only [CertRatCond, WitnessCert.a1_hi, WitnessCert.a2_hi, WitnessCert.a3_hi, cert2, s3_lo]; norm_num
private lemma ratOk3 : CertRatCond
    { ih := .IH1, R0 := 100000000
      cheb := [100000000, -112172488, -7780455, 16249382, 7406005, 938393, -2283285, -2406612]
      h := 5114811738 / 1000000000, c := 116254758 / 100000000 } cert3 := by
  dsimp only [CertRatCond, WitnessCert.a1_hi, WitnessCert.a2_hi, WitnessCert.a3_hi, cert3, s3_lo]; norm_num
private lemma ratOk4 : CertRatCond
    { ih := .IH1, R0 := 0
      cheb := [100000000, -90002275, -20237522, 1527618, 1968179, 3136330, 2401533, 1242927]
      h := 4285711449 / 1000000000, c := 118556942 / 100000000 } cert4 := by
  dsimp only [CertRatCond, WitnessCert.a1_hi, WitnessCert.a2_hi, WitnessCert.a3_hi, cert4, s3_lo]; norm_num
private lemma ratOk5 : CertRatCond
    { ih := .IH3, R0 := 100000
      cheb := [100000000, -135259287, 20545505, 25983596, -6390428, -7792922, -701059, 3620411]
      h := 5198943171 / 1000000000, c := 159085172 / 100000000 } cert5 := by
  dsimp only [CertRatCond, WitnessCert.a1_hi, WitnessCert.a2_hi, WitnessCert.a3_hi, cert5, s3_lo]; norm_num
private lemma ratOk6 : CertRatCond
    { ih := .IH3, R0 := 1000000
      cheb := [100000000, -112130143, -7765540, 16138568, 7453788, 970613, -2268050, -2403617]
      h := 4007817902 / 1000000000, c := 164344999 / 100000000 } cert6 := by
  dsimp only [CertRatCond, WitnessCert.a1_hi, WitnessCert.a2_hi, WitnessCert.a3_hi, cert6, s3_lo]; norm_num
private lemma ratOk7 : CertRatCond
    { ih := .IH3, R0 := 10000000
      cheb := [100000000, -135225465, 20400048, 26256539, -6643177, -7707238, -661738, 3590069]
      h := 5275850753 / 1000000000, c := 166954074 / 100000000 } cert7 := by
  dsimp only [CertRatCond, WitnessCert.a1_hi, WitnessCert.a2_hi, WitnessCert.a3_hi, cert7, s3_lo]; norm_num
private lemma ratOk8 : CertRatCond
    { ih := .IH3, R0 := 100000000
      cheb := [100000000, -135229244, 20392840, 26304497, -6696511, -7692455, -648337, 3588848]
      h := 5289402461 / 1000000000, c := 168328332 / 100000000 } cert8 := by
  dsimp only [CertRatCond, WitnessCert.a1_hi, WitnessCert.a2_hi, WitnessCert.a3_hi, cert8, s3_lo]; norm_num
private lemma ratOk9 : CertRatCond
    { ih := .IH3, R0 := 0
      cheb := [100000000, -135228837, 20377821, 26353793, -6747472, -7677027, -637394, 3585970]
      h := 5302964003 / 1000000000, c := 169755807 / 100000000 } cert9 := by
  dsimp only [CertRatCond, WitnessCert.a1_hi, WitnessCert.a2_hi, WitnessCert.a3_hi, cert9, s3_lo]; norm_num

/-! ### Main Theorem -/

/-- Theorem 3 Certified Prefactors (Table 3 and all 10 Integer-Coefficient Degree-7 Chebyshev
Witnesses in `weights.json`). -/
theorem thm3_certified_chebyshev_prefactors :
    ∀ w ∈ sfMeanWitnesses,
      let P := chebWeightPoly w.cheb
      let f : ℝ → ℝ := fun x => Polynomial.aeval x P
      0 < polyIntegral01 ((chebShapePoly w.cheb) ^ 2) ∧
      (∀ x : ℝ, 0 ≤ f x) ∧
      (∫ x in (0 : ℝ)..1, f x) = 1 ∧
      weightMoment1 f = (polyIntegral01 (Polynomial.X * P) : ℝ) ∧
      weightMoment2 f = (polyIntegral01 (P ^ 2) : ℝ) ∧
      weightMoment3 f =
        (polyIntegral01
          ((Polynomial.C (polyIntegral01 (Polynomial.X * P)) -
            polyPrimitive0 (Polynomial.X * P)) ^ 2) : ℝ) ∧
      (0 < w.R0 →
        ∀ R : ℝ, (w.R0 : ℝ) ≤ R →
          let δ : ℝ := (w.h : ℝ) * R ^ (-(5 / 17 : ℝ))
          δ < (if w.ih = .IH1 then (1 / 2 : ℝ) else 1) ∧
          0 < sfMeanResidual w.ih (weightMoment1 f) (weightMoment2 f) (weightMoment3 f)
            (w.h : ℝ) (w.c : ℝ) δ) ∧
      (w.R0 = 0 →
        0 < sfMeanResidual w.ih (weightMoment1 f) (weightMoment2 f) (weightMoment3 f)
          (w.h : ℝ) (w.c : ℝ) 0) := by
  intro w hw
  simp only [sfMeanWitnesses, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkWitnessCert_sound _ cert0 intOk0 ratOk0
  · exact checkWitnessCert_sound _ cert1 intOk1 ratOk1
  · exact checkWitnessCert_sound _ cert2 intOk2 ratOk2
  · exact checkWitnessCert_sound _ cert3 intOk3 ratOk3
  · exact checkWitnessCert_sound _ cert4 intOk4 ratOk4
  · exact checkWitnessCert_sound _ cert5 intOk5 ratOk5
  · exact checkWitnessCert_sound _ cert6 intOk6 ratOk6
  · exact checkWitnessCert_sound _ cert7 intOk7 ratOk7
  · exact checkWitnessCert_sound _ cert8 intOk8 ratOk8
  · exact checkWitnessCert_sound _ cert9 intOk9 ratOk9

end GoluskinBottomHeatLoss
