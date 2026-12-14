/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import GoluskinBottomHeatLoss.Core
public import GoluskinBottomHeatLoss.ConcaveAndThinLayer

/-!
# Theorem 1 Certified Bottom Heat-Loss and Floor-Temperature Prefactors (Tables 1 and 2)

Proves `thm1_certified_bottom_bounds`: directly inside the Lean 4 kernel (exact rational
power arithmetic, zero floating-point trust), for every regime `reg ∈ {universal, stressFree,
rigidBottom, rigidBoth}`, every configuration `ih ∈ {IH1, IH3}`, and every `R ≥ 10⁵`,
the optimal thin-layer thickness `masterLayerOptDelta` is strictly interior (`δ_* < 1`) and
the optimized master thin-layer bound obeys all eight certified lower bounds of Table 2:
- Universal: `1.7306 R^{-1/3}` (IH1), `2.3044 R^{-2/3}` (IH3);
- Stress-free: `2.0316 R^{-5/16}` (IH1), `3.9049 R^{-5/8}` (IH3);
- Rigid bottom: `1.6518 R^{-3/10}` (IH1), `2.8138 R^{-3/5}` (IH3);
- Rigid both (nonrotating): `1.4197 R^{-7/24}` (IH1), `2.1630 R^{-7/12}` (IH3).
-/

@[expose] public section

namespace GoluskinBottomHeatLoss

/-! ## 1. Velocity-Scaling Decomposition `velCoeff reg ih R = velCoeff reg ih 1 * R^α` -/

private noncomputable def velGrowthExp : VelRegime → ℝ
  | .universal => 1 / 2
  | .stressFree => 5 / 8
  | .rigidBottom => 3 / 4
  | .rigidBoth => 7 / 8

private lemma velCoeff_pos (reg : VelRegime) (ih : IHConfig) {R : ℝ} (hR : 0 < R) :
    0 < velCoeff reg ih R := by
  have hE0 : 0 < globalE0 R := by unfold globalE0; positivity
  have hH0 : 0 < globalH0 ih := by
    unfold globalH0
    have : (0 : ℝ) < (ihMass ih : ℝ) := by cases ih <;> simp [ihMass]
    positivity
  cases reg <;> simp only [velCoeff] <;> positivity

private lemma masterLayerCoeff_pos' (ih : IHConfig) (reg : VelRegime) :
    0 < masterLayerCoeff ih (velBeta reg) := by
  unfold masterLayerCoeff
  have hm : (0 : ℝ) < (ihMass ih : ℝ) := by cases ih <;> simp [ihMass]
  have hβ : 0 ≤ velBeta reg := by cases reg <;> (simp [velBeta]; try norm_num)
  have h1 : 0 < velBeta reg + 3 - (ihSigma ih : ℝ) := by cases ih <;> simp [ihSigma] <;> linarith
  have h2 : 0 < 2 * velBeta reg + 3 := by linarith
  positivity

private lemma velCoeff_scale (reg : VelRegime) (ih : IHConfig) {R : ℝ} (hR : 0 < R) :
    velCoeff reg ih R = velCoeff reg ih 1 * R ^ (velGrowthExp reg) := by
  have hH0 : 0 < globalH0 ih := by
    unfold globalH0
    have : (0 : ℝ) < (ihMass ih : ℝ) := by cases ih <;> simp [ihMass]
    positivity
  cases reg with
  | universal =>
    simp only [velCoeff, globalE0, velGrowthExp]
    rw [show R / 2 / 2 = (1 / 2 / 2) * R by ring, Real.sqrt_mul (by norm_num)]
    simp_rw [Real.sqrt_eq_rpow]
  | stressFree =>
    simp only [velCoeff, globalE0, velGrowthExp]
    rw [show R / 2 = (1 / 2 : ℝ) * R by ring, Real.mul_rpow (by norm_num) hR.le, Real.one_rpow]
    have hR54 : R ^ (1 / 2 : ℝ) * R ^ (3 / 4 : ℝ) = R ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add hR]; congr 1; norm_num
    rw [show R ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (3 / 4 : ℝ) * R ^ (3 / 4 : ℝ)) *
        (globalH0 ih) ^ (1 / 4 : ℝ) / (3 * Real.sqrt 3) =
        (1 * (1 / 2 : ℝ) ^ (3 / 4 : ℝ) * (globalH0 ih) ^ (1 / 4 : ℝ) / (3 * Real.sqrt 3)) *
          (R ^ (1 / 2 : ℝ) * R ^ (3 / 4 : ℝ)) by ring,
      hR54, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (R ^ (5 / 4 : ℝ)),
      ← Real.rpow_mul hR.le]
    congr 2; norm_num
  | rigidBottom =>
    simp only [velCoeff, globalE0, velGrowthExp]
    rw [show R / 2 * globalH0 ih = R * (1 / 2 * globalH0 ih) by ring,
      Real.mul_rpow hR.le (by positivity), Real.one_rpow]
    have hR34 : R ^ (1 / 2 : ℝ) * R ^ (1 / 4 : ℝ) = R ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hR]; congr 1; norm_num
    calc R ^ (1 / 2 : ℝ) * (R ^ (1 / 4 : ℝ) * (1 / 2 * globalH0 ih) ^ (1 / 4 : ℝ)) / Real.sqrt 3
        = (1 * (1 / 2 * globalH0 ih) ^ (1 / 4 : ℝ) / Real.sqrt 3) * (R ^ (1 / 2 : ℝ) * R ^ (1 / 4 : ℝ)) := by ring
      _ = (1 * (1 / 2 * globalH0 ih) ^ (1 / 4 : ℝ) / Real.sqrt 3) * R ^ (3 / 4 : ℝ) := by rw [hR34]
  | rigidBoth =>
    simp only [velCoeff, globalE0, velGrowthExp]
    rw [show R / 2 = (1 / 2 : ℝ) * R by ring,
      Real.mul_rpow (by norm_num) hR.le,
      Real.mul_rpow hR.le (Real.sqrt_nonneg _), one_mul]
    have hR78 : R ^ (1 / 8 : ℝ) * R ^ (3 / 4 : ℝ) = R ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add hR]; congr 1; norm_num
    calc (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + 2 / Real.sqrt 105) *
            ((1 / 2 : ℝ) ^ (1 / 8 : ℝ) * R ^ (1 / 8 : ℝ)) *
            (R ^ (3 / 4 : ℝ) * (Real.sqrt (globalH0 ih)) ^ (3 / 4 : ℝ))
        = ((1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + 2 / Real.sqrt 105) *
            (1 / 2 : ℝ) ^ (1 / 8 : ℝ) * (Real.sqrt (globalH0 ih)) ^ (3 / 4 : ℝ)) *
            (R ^ (1 / 8 : ℝ) * R ^ (3 / 4 : ℝ)) := by ring
      _ = ((1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + 2 / Real.sqrt 105) *
            (1 / 2 : ℝ) ^ (1 / 8 : ℝ) * (Real.sqrt (globalH0 ih)) ^ (3 / 4 : ℝ)) *
            R ^ (7 / 8 : ℝ) := by rw [hR78]

/-! ## 2. Reduction of Each Case to Two Pure `R = 1` Constant Inequalities -/

private lemma reduce_to_unit_R (reg : VelRegime) (ih : IHConfig) (R : ℝ)
    (hR : (100000 : ℝ) ≤ R)
    (hexp : (ihSigma ih : ℝ) * (velGrowthExp reg / (velBeta reg + 1)) = thm1DecayExponent reg ih)
    (hA1_lt : (ihSigma ih : ℝ) /
        (2 * ((ihSigma ih : ℝ) + velBeta reg + 1) * masterLayerCoeff ih (velBeta reg) *
          velCoeff reg ih 1) < (100000 : ℝ) ^ (velGrowthExp reg))
    (hpref : thm1Prefactor reg ih ≤
        ((velBeta reg + 1) / (2 * ((ihSigma ih : ℝ) + velBeta reg + 1))) *
          ((ihSigma ih : ℝ) /
            (2 * ((ihSigma ih : ℝ) + velBeta reg + 1) * masterLayerCoeff ih (velBeta reg) *
              velCoeff reg ih 1)) ^ ((ihSigma ih : ℝ) / (velBeta reg + 1))) :
    masterLayerOptDelta ih (velBeta reg) (velCoeff reg ih R) < 1 ∧
    thm1Prefactor reg ih * R ^ (-(thm1DecayExponent reg ih)) ≤
      masterLayerBound ih (velBeta reg) (velCoeff reg ih R)
        (masterLayerOptDelta ih (velBeta reg) (velCoeff reg ih R)) := by
  have hR_pos : 0 < R := by linarith
  have hβ_nn : 0 ≤ velBeta reg := by cases reg <;> (simp [velBeta]; try norm_num)
  have hβ1_pos : 0 < velBeta reg + 1 := by linarith
  have hα_pos : 0 < velGrowthExp reg := by cases reg <;> simp [velGrowthExp]
  have hL1_pos : 0 < velCoeff reg ih 1 := velCoeff_pos reg ih zero_lt_one
  have hLR_pos : 0 < velCoeff reg ih R := velCoeff_pos reg ih hR_pos
  have hcσ_pos : 0 < masterLayerCoeff ih (velBeta reg) := masterLayerCoeff_pos' ih reg
  have hσ_pos : (0 : ℝ) < (ihSigma ih : ℝ) := by cases ih <;> simp [ihSigma]
  set A1 : ℝ := (ihSigma ih : ℝ) /
    (2 * ((ihSigma ih : ℝ) + velBeta reg + 1) * masterLayerCoeff ih (velBeta reg) * velCoeff reg ih 1)
  have hA1_pos : 0 < A1 := by positivity
  set AR : ℝ := (ihSigma ih : ℝ) /
    (2 * ((ihSigma ih : ℝ) + velBeta reg + 1) * masterLayerCoeff ih (velBeta reg) * velCoeff reg ih R)
  have hAR_eq : AR = A1 * R ^ (-(velGrowthExp reg)) := by
    dsimp only [AR, A1]
    rw [velCoeff_scale reg ih hR_pos, Real.rpow_neg hR_pos.le]
    have h1 : 2 * ((ihSigma ih : ℝ) + velBeta reg + 1) * masterLayerCoeff ih (velBeta reg) *
        velCoeff reg ih 1 ≠ 0 := by positivity
    have h2 : R ^ (velGrowthExp reg) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hR_pos _)
    field_simp [h1, h2]
  have hAR_pos : 0 < AR := by positivity
  have hAR_lt1 : AR < 1 := by
    rw [hAR_eq, Real.rpow_neg hR_pos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hR_pos _)]
    calc A1 < (100000 : ℝ) ^ (velGrowthExp reg) := hA1_lt
      _ ≤ R ^ (velGrowthExp reg) := Real.rpow_le_rpow (by norm_num) hR hα_pos.le
  have hδc_lt1 : AR ^ ((velBeta reg + 1)⁻¹) < 1 :=
    Real.rpow_lt_one hAR_pos.le hAR_lt1 (inv_pos.mpr hβ1_pos)
  have hopt_eq : masterLayerOptDelta ih (velBeta reg) (velCoeff reg ih R) =
      AR ^ ((velBeta reg + 1)⁻¹) := by
    unfold masterLayerOptDelta
    rw [ite_eq_right (not_le.mpr hLR_pos)]
    exact min_eq_right hδc_lt1.le
  have hopt_lt1 : masterLayerOptDelta ih (velBeta reg) (velCoeff reg ih R) < 1 := by
    rw [hopt_eq]; exact hδc_lt1
  refine ⟨hopt_lt1, ?_⟩
  have hval := (thm1_concave_and_thin_layer_master.2.2 ih (velBeta reg) (velCoeff reg ih R)
    hβ_nn hLR_pos.le).2.2.2 hLR_pos hopt_lt1
  rw [hval, hopt_eq]
  have hpow_σ : (AR ^ ((velBeta reg + 1)⁻¹)) ^ (ihSigma ih) =
      A1 ^ ((ihSigma ih : ℝ) / (velBeta reg + 1)) * R ^ (-(thm1DecayExponent reg ih)) := by
    rw [← Real.rpow_natCast (AR ^ ((velBeta reg + 1)⁻¹)) (ihSigma ih),
      ← Real.rpow_mul hAR_pos.le, hAR_eq,
      Real.mul_rpow hA1_pos.le (Real.rpow_nonneg hR_pos.le _),
      ← Real.rpow_mul hR_pos.le]
    have he1 : (velBeta reg + 1)⁻¹ * (ihSigma ih : ℝ) = (ihSigma ih : ℝ) / (velBeta reg + 1) := by
      rw [div_eq_inv_mul]
    rw [he1]
    have he2 : -(velGrowthExp reg) * ((ihSigma ih : ℝ) / (velBeta reg + 1)) =
        -(thm1DecayExponent reg ih) := by
      rw [← hexp]; ring
    rw [he2]
  rw [hpow_σ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg hR_pos.le _)

/-! ## 3. Elementary Rational Power Helpers -/

private lemma rpow_le_of_pow_le {a b : ℝ} {n : ℕ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n)
    (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hgt; push Not at hgt
  exact not_le_of_gt (pow_lt_pow_left₀ hgt hb (Nat.ne_of_gt hn)) h

private lemma rpow_lt_of_pow_lt {a b : ℝ} {n : ℕ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (_hn : 0 < n)
    (h : a ^ n < b ^ n) : a < b := by
  by_contra hge; push Not at hge
  exact not_lt_of_ge (pow_le_pow_left₀ hb hge n) h

private lemma rpow_pow_nat {x p : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ p) ^ n = x ^ (p * (n : ℝ)) := by
  rw [← Real.rpow_natCast (x ^ p) n, ← Real.rpow_mul hx]

private lemma sqrt_105_gt : (1024695 / 100000 : ℝ) < Real.sqrt 105 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-! ## 4. In-Kernel Certification of All 8 Table 2 Cases -/

private lemma cert_universal (ih : IHConfig) (R : ℝ) (hR : (100000 : ℝ) ≤ R) :
    masterLayerOptDelta ih (velBeta .universal) (velCoeff .universal ih R) < 1 ∧
    thm1Prefactor .universal ih * R ^ (-(thm1DecayExponent .universal ih)) ≤
      masterLayerBound ih (velBeta .universal) (velCoeff .universal ih R)
        (masterLayerOptDelta ih (velBeta .universal) (velCoeff .universal ih R)) := by
  have hL : ∀ ih' : IHConfig, velCoeff .universal ih' 1 = 1 / 2 := by
    intro ih'
    simp only [velCoeff, globalE0]
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  have hA1_IH1 : (ihSigma .IH1 : ℝ) /
      (2 * ((ihSigma .IH1 : ℝ) + velBeta .universal + 1) * masterLayerCoeff .IH1 (velBeta .universal) *
        velCoeff .universal .IH1 1) = 8 * Real.sqrt 3 := by
    rw [hL .IH1]
    simp only [ihSigma, velBeta, masterLayerCoeff, ihMass, Nat.cast_one, Nat.cast_ofNat]
    have hsq : Real.sqrt (4 * (12 : ℝ) * (2 * (1 / 2 : ℝ) + 3)) = 8 * Real.sqrt 3 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    rw [hsq]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]; ring
  have hA1_IH3 : (ihSigma .IH3 : ℝ) /
      (2 * ((ihSigma .IH3 : ℝ) + velBeta .universal + 1) * masterLayerCoeff .IH3 (velBeta .universal) *
        velCoeff .universal .IH3 1) = 24 / 7 * Real.sqrt 3 := by
    rw [hL .IH3]
    simp only [ihSigma, velBeta, masterLayerCoeff, ihMass, Nat.cast_ofNat]
    have hsq : Real.sqrt (4 * (3 : ℝ) * (2 * (1 / 2 : ℝ) + 3)) = 4 * Real.sqrt 3 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    rw [hsq]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]; ring
  refine reduce_to_unit_R .universal ih R hR
    (by cases ih <;> simp [ihSigma, velGrowthExp, velBeta, thm1DecayExponent] <;> norm_num) ?_ ?_
  · cases ih with
    | IH1 =>
      rw [hA1_IH1]; simp only [velGrowthExp]
      refine rpow_lt_of_pow_lt (by positivity) (by positivity) (n := 2) (by norm_num) ?_
      rw [rpow_pow_nat (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    | IH3 =>
      rw [hA1_IH3]; simp only [velGrowthExp]
      refine rpow_lt_of_pow_lt (by positivity) (by positivity) (n := 2) (by norm_num) ?_
      rw [rpow_pow_nat (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · cases ih with
    | IH1 =>
      rw [hA1_IH1]; simp only [thm1Prefactor, velBeta, ihSigma, Nat.cast_one]
      refine rpow_le_of_pow_le (by norm_num) (by positivity) (n := 6) (by norm_num) ?_
      rw [mul_pow, rpow_pow_nat (by positivity)]
      have hexp : (1 : ℝ) / (1 / 2 + 1) * (6 : ℕ) = (4 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast, mul_pow, show (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    | IH3 =>
      rw [hA1_IH3]; simp only [thm1Prefactor, velBeta, ihSigma, Nat.cast_ofNat]
      refine rpow_le_of_pow_le (by norm_num) (by positivity) (n := 3) (by norm_num) ?_
      rw [mul_pow, rpow_pow_nat (by positivity)]
      have hexp : (2 : ℝ) / (1 / 2 + 1) * (3 : ℕ) = (4 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast, mul_pow, show (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num

private lemma cert_stressFree (ih : IHConfig) (R : ℝ) (hR : (100000 : ℝ) ≤ R) :
    masterLayerOptDelta ih (velBeta .stressFree) (velCoeff .stressFree ih R) < 1 ∧
    thm1Prefactor .stressFree ih * R ^ (-(thm1DecayExponent .stressFree ih)) ≤
      masterLayerBound ih (velBeta .stressFree) (velCoeff .stressFree ih R)
        (masterLayerOptDelta ih (velBeta .stressFree) (velCoeff .stressFree ih R)) := by
  have hL1_pow8 : ∀ ih' : IHConfig, (velCoeff .stressFree ih' 1) ^ 8 =
      (1 / 2 : ℝ) ^ 3 * (globalH0 ih') / 729 := by
    intro ih'
    simp only [velCoeff, globalE0]
    have hH0 : 0 < globalH0 ih' := by
      unfold globalH0; have : (0 : ℝ) < (ihMass ih' : ℝ) := by cases ih' <;> simp [ihMass]
      positivity
    rw [Real.one_rpow, one_mul,
      show (Real.sqrt ((1 / 2 : ℝ) ^ (3 / 4 : ℝ) * (globalH0 ih') ^ (1 / 4 : ℝ) / (3 * Real.sqrt 3))) ^ 8 =
        ((Real.sqrt ((1 / 2 : ℝ) ^ (3 / 4 : ℝ) * (globalH0 ih') ^ (1 / 4 : ℝ) / (3 * Real.sqrt 3))) ^ 2) ^ 4 by ring,
      Real.sq_sqrt (by positivity), div_pow, mul_pow,
      rpow_pow_nat (by norm_num), rpow_pow_nat hH0.le]
    have h34 : (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) := by norm_num
    have h14 : (1 / 4 : ℝ) * (4 : ℕ) = (1 : ℕ) := by norm_num
    rw [h34, h14, Real.rpow_natCast, Real.rpow_natCast, pow_one, mul_pow,
      show (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have hA_pow8_IH1 : ((ihSigma .IH1 : ℝ) /
      (2 * ((ihSigma .IH1 : ℝ) + velBeta .stressFree + 1) * masterLayerCoeff .IH1 (velBeta .stressFree) *
        velCoeff .stressFree .IH1 1)) ^ 8 =
      1 / ((2 * (1 + 1 + 1 : ℝ)) ^ 8 * ((1 + 3 - 1 : ℝ) ^ 8 * (4 * 12 * (2 * 1 + 3) : ℝ) ^ 4)⁻¹ *
        ((1 / 2 : ℝ) ^ 3 * (4 * 12 : ℝ)⁻¹ / 729)) := by
    rw [div_pow, mul_pow, mul_pow, hL1_pow8 .IH1]
    simp only [ihSigma, velBeta, masterLayerCoeff, ihMass, globalH0, Nat.cast_one, Nat.cast_ofNat,
      one_pow, inv_pow, mul_pow]
    rw [show (Real.sqrt (4 * (12 : ℝ) * (2 * 1 + 3))) ^ 8 =
        ((Real.sqrt (4 * (12 : ℝ) * (2 * 1 + 3))) ^ 2) ^ 4 by ring,
      Real.sq_sqrt (by norm_num)]
    ring
  have hA_pow8_IH3 : ((ihSigma .IH3 : ℝ) /
      (2 * ((ihSigma .IH3 : ℝ) + velBeta .stressFree + 1) * masterLayerCoeff .IH3 (velBeta .stressFree) *
        velCoeff .stressFree .IH3 1)) ^ 8 =
      (2 : ℝ) ^ 8 / ((2 * (2 + 1 + 1 : ℝ)) ^ 8 * ((1 + 3 - 2 : ℝ) ^ 8 * (4 * 3 * (2 * 1 + 3) : ℝ) ^ 4)⁻¹ *
        ((1 / 2 : ℝ) ^ 3 * (4 * 3 : ℝ)⁻¹ / 729)) := by
    rw [div_pow, mul_pow, mul_pow, hL1_pow8 .IH3]
    simp only [ihSigma, velBeta, masterLayerCoeff, ihMass, globalH0, Nat.cast_ofNat, inv_pow, mul_pow]
    rw [show (Real.sqrt (4 * (3 : ℝ) * (2 * 1 + 3))) ^ 8 =
        ((Real.sqrt (4 * (3 : ℝ) * (2 * 1 + 3))) ^ 2) ^ 4 by ring,
      Real.sq_sqrt (by norm_num)]
    ring
  have hL1_pos := velCoeff_pos .stressFree ih zero_lt_one
  have hc_pos := masterLayerCoeff_pos' ih .stressFree
  have hσ_pos : (0 : ℝ) < (ihSigma ih : ℝ) := by cases ih <;> simp [ihSigma]
  have hβ_pos : (0 : ℝ) < velBeta .stressFree := by simp [velBeta]
  refine reduce_to_unit_R .stressFree ih R hR
    (by cases ih <;> simp [ihSigma, velGrowthExp, velBeta, thm1DecayExponent] <;> norm_num) ?_ ?_
  · refine rpow_lt_of_pow_lt (by positivity) (by positivity) (n := 8) (by norm_num) ?_
    rw [rpow_pow_nat (by norm_num),
      show velGrowthExp .stressFree * (8 : ℕ) = (5 : ℕ) by simp [velGrowthExp],
      Real.rpow_natCast]
    cases ih with
    | IH1 => rw [hA_pow8_IH1]; norm_num
    | IH3 => rw [hA_pow8_IH3]; norm_num
  · cases ih with
    | IH1 =>
      refine rpow_le_of_pow_le (by simp [thm1Prefactor]; norm_num) (by positivity) (n := 16) (by norm_num) ?_
      rw [mul_pow, rpow_pow_nat (by positivity)]
      have hexp : (ihSigma .IH1 : ℝ) / (velBeta .stressFree + 1) * (16 : ℕ) = (8 : ℕ) := by
        simp [ihSigma, velBeta]; norm_num
      rw [hexp, Real.rpow_natCast, hA_pow8_IH1]
      simp only [thm1Prefactor, velBeta, ihSigma, Nat.cast_one]; norm_num
    | IH3 =>
      refine rpow_le_of_pow_le (by simp [thm1Prefactor]; norm_num) (by positivity) (n := 8) (by norm_num) ?_
      rw [mul_pow, rpow_pow_nat (by positivity)]
      have hexp : (ihSigma .IH3 : ℝ) / (velBeta .stressFree + 1) * (8 : ℕ) = (8 : ℕ) := by
        simp [ihSigma, velBeta]; norm_num
      rw [hexp, Real.rpow_natCast, hA_pow8_IH3]
      simp only [thm1Prefactor, velBeta, ihSigma, Nat.cast_ofNat]; norm_num

private lemma cert_rigidBottom (ih : IHConfig) (R : ℝ) (hR : (100000 : ℝ) ≤ R) :
    masterLayerOptDelta ih (velBeta .rigidBottom) (velCoeff .rigidBottom ih R) < 1 ∧
    thm1Prefactor .rigidBottom ih * R ^ (-(thm1DecayExponent .rigidBottom ih)) ≤
      masterLayerBound ih (velBeta .rigidBottom) (velCoeff .rigidBottom ih R)
        (masterLayerOptDelta ih (velBeta .rigidBottom) (velCoeff .rigidBottom ih R)) := by
  have hL1_pow4 : ∀ ih' : IHConfig, (velCoeff .rigidBottom ih' 1) ^ 4 =
      (1 / 2 : ℝ) * (globalH0 ih') / 9 := by
    intro ih'
    simp only [velCoeff, globalE0]
    have hH0 : 0 < globalH0 ih' := by
      unfold globalH0; have : (0 : ℝ) < (ihMass ih' : ℝ) := by cases ih' <;> simp [ihMass]
      positivity
    rw [Real.one_rpow, one_mul, div_pow, rpow_pow_nat (by positivity)]
    have h14 : (1 / 4 : ℝ) * (4 : ℕ) = (1 : ℕ) := by norm_num
    rw [h14, Real.rpow_natCast, pow_one,
      show (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have hA_pow4_IH1 : ((ihSigma .IH1 : ℝ) /
      (2 * ((ihSigma .IH1 : ℝ) + velBeta .rigidBottom + 1) * masterLayerCoeff .IH1 (velBeta .rigidBottom) *
        velCoeff .rigidBottom .IH1 1)) ^ 4 =
      1 / ((2 * (1 + (3 / 2 : ℝ) + 1)) ^ 4 * (((3 / 2 : ℝ) + 3 - 1) ^ 4 * (4 * 12 * (2 * (3 / 2 : ℝ) + 3)) ^ 2)⁻¹ *
        ((1 / 2 : ℝ) * (4 * 12 : ℝ)⁻¹ / 9)) := by
    rw [div_pow, mul_pow, mul_pow, hL1_pow4 .IH1]
    simp only [ihSigma, velBeta, masterLayerCoeff, ihMass, globalH0, Nat.cast_one, Nat.cast_ofNat,
      one_pow, inv_pow, mul_pow]
    rw [show (Real.sqrt (4 * (12 : ℝ) * (2 * (3 / 2 : ℝ) + 3))) ^ 4 =
        ((Real.sqrt (4 * (12 : ℝ) * (2 * (3 / 2 : ℝ) + 3))) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]
    ring
  have hA_pow4_IH3 : ((ihSigma .IH3 : ℝ) /
      (2 * ((ihSigma .IH3 : ℝ) + velBeta .rigidBottom + 1) * masterLayerCoeff .IH3 (velBeta .rigidBottom) *
        velCoeff .rigidBottom .IH3 1)) ^ 4 =
      (2 : ℝ) ^ 4 / ((2 * (2 + (3 / 2 : ℝ) + 1)) ^ 4 * (((3 / 2 : ℝ) + 3 - 2) ^ 4 * (4 * 3 * (2 * (3 / 2 : ℝ) + 3)) ^ 2)⁻¹ *
        ((1 / 2 : ℝ) * (4 * 3 : ℝ)⁻¹ / 9)) := by
    rw [div_pow, mul_pow, mul_pow, hL1_pow4 .IH3]
    simp only [ihSigma, velBeta, masterLayerCoeff, ihMass, globalH0, Nat.cast_ofNat, inv_pow, mul_pow]
    rw [show (Real.sqrt (4 * (3 : ℝ) * (2 * (3 / 2 : ℝ) + 3))) ^ 4 =
        ((Real.sqrt (4 * (3 : ℝ) * (2 * (3 / 2 : ℝ) + 3))) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]
    ring
  have hL1_pos := velCoeff_pos .rigidBottom ih zero_lt_one
  have hc_pos := masterLayerCoeff_pos' ih .rigidBottom
  have hσ_pos : (0 : ℝ) < (ihSigma ih : ℝ) := by cases ih <;> simp [ihSigma]
  have hβ_pos : (0 : ℝ) < velBeta .rigidBottom := by simp [velBeta]
  refine reduce_to_unit_R .rigidBottom ih R hR
    (by cases ih <;> simp [ihSigma, velGrowthExp, velBeta, thm1DecayExponent] <;> norm_num) ?_ ?_
  · refine rpow_lt_of_pow_lt (by positivity) (by positivity) (n := 4) (by norm_num) ?_
    rw [rpow_pow_nat (by norm_num),
      show velGrowthExp .rigidBottom * (4 : ℕ) = (3 : ℕ) by simp [velGrowthExp],
      Real.rpow_natCast]
    cases ih with
    | IH1 => rw [hA_pow4_IH1]; norm_num
    | IH3 => rw [hA_pow4_IH3]; norm_num
  · cases ih with
    | IH1 =>
      refine rpow_le_of_pow_le (by simp [thm1Prefactor]; norm_num) (by positivity) (n := 10) (by norm_num) ?_
      rw [mul_pow, rpow_pow_nat (by positivity)]
      have hexp : (ihSigma .IH1 : ℝ) / (velBeta .rigidBottom + 1) * (10 : ℕ) = (4 : ℕ) := by
        simp [ihSigma, velBeta]; norm_num
      rw [hexp, Real.rpow_natCast, hA_pow4_IH1]
      simp only [thm1Prefactor, velBeta, ihSigma, Nat.cast_one]; norm_num
    | IH3 =>
      refine rpow_le_of_pow_le (by simp [thm1Prefactor]; norm_num) (by positivity) (n := 5) (by norm_num) ?_
      rw [mul_pow, rpow_pow_nat (by positivity)]
      have hexp : (ihSigma .IH3 : ℝ) / (velBeta .rigidBottom + 1) * (5 : ℕ) = (4 : ℕ) := by
        simp [ihSigma, velBeta]; norm_num
      rw [hexp, Real.rpow_natCast, hA_pow4_IH3]
      simp only [thm1Prefactor, velBeta, ihSigma, Nat.cast_ofNat]; norm_num

private lemma cert_rigidBoth (ih : IHConfig) (R : ℝ) (hR : (100000 : ℝ) ≤ R) :
    masterLayerOptDelta ih (velBeta .rigidBoth) (velCoeff .rigidBoth ih R) < 1 ∧
    thm1Prefactor .rigidBoth ih * R ^ (-(thm1DecayExponent .rigidBoth ih)) ≤
      masterLayerBound ih (velBeta .rigidBoth) (velCoeff .rigidBoth ih R)
        (masterLayerOptDelta ih (velBeta .rigidBoth) (velCoeff .rigidBoth ih R)) := by
  have hfac_lo : (1 : ℝ) < 1 + 2 / Real.sqrt 105 := by
    have : 0 < 2 / Real.sqrt 105 := by positivity
    linarith
  have hfac_hi : 1 + 2 / Real.sqrt 105 < 1224695 / 1024695 := by
    have h1 : 2 / Real.sqrt 105 < 2 / (1024695 / 100000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) sqrt_105_gt
    linarith [show (1 : ℝ) + 2 / (1024695 / 100000 : ℝ) = 1224695 / 1024695 by norm_num]
  have h8_ge : (1 : ℝ) ≤ (1 + 2 / Real.sqrt 105) ^ 8 := by
    have : (1 : ℝ) ^ 8 ≤ (1 + 2 / Real.sqrt 105) ^ 8 := pow_le_pow_left₀ zero_le_one hfac_lo.le 8
    simpa using this
  have h8_le : (1 + 2 / Real.sqrt 105) ^ 8 ≤ (1224695 / 1024695 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (by positivity) hfac_hi.le 8
  have hL1_pow8_eq : ∀ ih' : IHConfig, (velCoeff .rigidBoth ih' 1) ^ 8 =
      (1 / 2 : ℝ) ^ 9 * 9 * (1 + 2 / Real.sqrt 105) ^ 8 * (globalH0 ih') ^ 3 := by
    intro ih'
    simp only [velCoeff, globalE0]
    have hH0 : 0 < globalH0 ih' := by
      unfold globalH0; have : (0 : ℝ) < (ihMass ih' : ℝ) := by cases ih' <;> simp [ihMass]
      positivity
    rw [one_mul, mul_pow, mul_pow, mul_pow, mul_pow,
      rpow_pow_nat (by norm_num), rpow_pow_nat (by norm_num), rpow_pow_nat (Real.sqrt_nonneg _)]
    have h14 : (1 / 4 : ℝ) * (8 : ℕ) = (2 : ℕ) := by norm_num
    have h18 : (1 / 8 : ℝ) * (8 : ℕ) = (1 : ℕ) := by norm_num
    have h34 : (3 / 4 : ℝ) * (8 : ℕ) = (6 : ℕ) := by norm_num
    rw [h14, h18, h34, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, pow_one,
      show (Real.sqrt (globalH0 ih')) ^ 6 = ((Real.sqrt (globalH0 ih')) ^ 2) ^ 3 by ring,
      Real.sq_sqrt hH0.le]
    ring
  have hA_pow8_IH1 : ((ihSigma .IH1 : ℝ) /
      (2 * ((ihSigma .IH1 : ℝ) + velBeta .rigidBoth + 1) * masterLayerCoeff .IH1 (velBeta .rigidBoth) *
        velCoeff .rigidBoth .IH1 1)) ^ 8 =
      1 / ((2 * (1 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 1 : ℝ) ^ 8 * (4 * 12 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
        ((1 / 2 : ℝ) ^ 9 * 9 * (1 + 2 / Real.sqrt 105) ^ 8 * ((4 * 12 : ℝ)⁻¹) ^ 3)) := by
    rw [div_pow, mul_pow, mul_pow, hL1_pow8_eq .IH1]
    simp only [ihSigma, velBeta, masterLayerCoeff, ihMass, globalH0, Nat.cast_one, Nat.cast_ofNat,
      one_pow, inv_pow, mul_pow]
    rw [show (Real.sqrt (4 * (12 : ℝ) * (2 * 2 + 3))) ^ 8 =
        ((Real.sqrt (4 * (12 : ℝ) * (2 * 2 + 3))) ^ 2) ^ 4 by ring,
      Real.sq_sqrt (by norm_num)]
    ring
  have hA_pow8_IH3 : ((ihSigma .IH3 : ℝ) /
      (2 * ((ihSigma .IH3 : ℝ) + velBeta .rigidBoth + 1) * masterLayerCoeff .IH3 (velBeta .rigidBoth) *
        velCoeff .rigidBoth .IH3 1)) ^ 8 =
      (2 : ℝ) ^ 8 / ((2 * (2 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 2 : ℝ) ^ 8 * (4 * 3 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
        ((1 / 2 : ℝ) ^ 9 * 9 * (1 + 2 / Real.sqrt 105) ^ 8 * ((4 * 3 : ℝ)⁻¹) ^ 3)) := by
    rw [div_pow, mul_pow, mul_pow, hL1_pow8_eq .IH3]
    simp only [ihSigma, velBeta, masterLayerCoeff, ihMass, globalH0, Nat.cast_ofNat, inv_pow, mul_pow]
    rw [show (Real.sqrt (4 * (3 : ℝ) * (2 * 2 + 3))) ^ 8 =
        ((Real.sqrt (4 * (3 : ℝ) * (2 * 2 + 3))) ^ 2) ^ 4 by ring,
      Real.sq_sqrt (by norm_num)]
    ring
  have hL1_pos := velCoeff_pos .rigidBoth ih zero_lt_one
  have hc_pos := masterLayerCoeff_pos' ih .rigidBoth
  have hσ_pos : (0 : ℝ) < (ihSigma ih : ℝ) := by cases ih <;> simp [ihSigma]
  have hβ_pos : (0 : ℝ) < velBeta .rigidBoth := by simp [velBeta]
  refine reduce_to_unit_R .rigidBoth ih R hR
    (by cases ih <;> simp [ihSigma, velGrowthExp, velBeta, thm1DecayExponent] <;> norm_num) ?_ ?_
  · refine rpow_lt_of_pow_lt (by positivity) (by positivity) (n := 8) (by norm_num) ?_
    rw [rpow_pow_nat (by norm_num),
      show velGrowthExp .rigidBoth * (8 : ℕ) = (7 : ℕ) by simp [velGrowthExp],
      Real.rpow_natCast]
    cases ih with
    | IH1 =>
      rw [hA_pow8_IH1]
      have hden_ge : (2 * (1 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 1 : ℝ) ^ 8 * (4 * 12 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
          ((1 / 2 : ℝ) ^ 9 * 9 * 1 * ((4 * 12 : ℝ)⁻¹) ^ 3) ≤
          (2 * (1 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 1 : ℝ) ^ 8 * (4 * 12 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
          ((1 / 2 : ℝ) ^ 9 * 9 * (1 + 2 / Real.sqrt 105) ^ 8 * ((4 * 12 : ℝ)⁻¹) ^ 3) := by gcongr
      calc 1 / ((2 * (1 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 1 : ℝ) ^ 8 * (4 * 12 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
              ((1 / 2 : ℝ) ^ 9 * 9 * (1 + 2 / Real.sqrt 105) ^ 8 * ((4 * 12 : ℝ)⁻¹) ^ 3))
          ≤ 1 / ((2 * (1 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 1 : ℝ) ^ 8 * (4 * 12 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
              ((1 / 2 : ℝ) ^ 9 * 9 * 1 * ((4 * 12 : ℝ)⁻¹) ^ 3)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
        _ < (100000 : ℝ) ^ 7 := by norm_num
    | IH3 =>
      rw [hA_pow8_IH3]
      have hden_ge : (2 * (2 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 2 : ℝ) ^ 8 * (4 * 3 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
          ((1 / 2 : ℝ) ^ 9 * 9 * 1 * ((4 * 3 : ℝ)⁻¹) ^ 3) ≤
          (2 * (2 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 2 : ℝ) ^ 8 * (4 * 3 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
          ((1 / 2 : ℝ) ^ 9 * 9 * (1 + 2 / Real.sqrt 105) ^ 8 * ((4 * 3 : ℝ)⁻¹) ^ 3) := by gcongr
      calc (2 : ℝ) ^ 8 / ((2 * (2 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 2 : ℝ) ^ 8 * (4 * 3 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
              ((1 / 2 : ℝ) ^ 9 * 9 * (1 + 2 / Real.sqrt 105) ^ 8 * ((4 * 3 : ℝ)⁻¹) ^ 3))
          ≤ (2 : ℝ) ^ 8 / ((2 * (2 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 2 : ℝ) ^ 8 * (4 * 3 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
              ((1 / 2 : ℝ) ^ 9 * 9 * 1 * ((4 * 3 : ℝ)⁻¹) ^ 3)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
        _ < (100000 : ℝ) ^ 7 := by norm_num
  · cases ih with
    | IH1 =>
      refine rpow_le_of_pow_le (by simp [thm1Prefactor]; norm_num) (by positivity) (n := 24) (by norm_num) ?_
      rw [mul_pow, rpow_pow_nat (by positivity)]
      have hexp : (ihSigma .IH1 : ℝ) / (velBeta .rigidBoth + 1) * (24 : ℕ) = (8 : ℕ) := by
        simp [ihSigma, velBeta]; norm_num
      rw [hexp, Real.rpow_natCast, hA_pow8_IH1]
      simp only [thm1Prefactor, velBeta, ihSigma, Nat.cast_one]
      have hden_le : (2 * (1 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 1 : ℝ) ^ 8 * (4 * 12 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
          ((1 / 2 : ℝ) ^ 9 * 9 * (1 + 2 / Real.sqrt 105) ^ 8 * ((4 * 12 : ℝ)⁻¹) ^ 3) ≤
          (2 * (1 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 1 : ℝ) ^ 8 * (4 * 12 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
          ((1 / 2 : ℝ) ^ 9 * 9 * (1224695 / 1024695 : ℝ) ^ 8 * ((4 * 12 : ℝ)⁻¹) ^ 3) := by gcongr
      calc ((14197 / 10000 : ℝ)) ^ 24
          ≤ ((2 + 1) / (2 * (1 + 2 + 1))) ^ 24 *
              (1 / ((2 * (1 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 1 : ℝ) ^ 8 * (4 * 12 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
                ((1 / 2 : ℝ) ^ 9 * 9 * (1224695 / 1024695 : ℝ) ^ 8 * ((4 * 12 : ℝ)⁻¹) ^ 3))) := by norm_num
        _ ≤ ((2 + 1) / (2 * (1 + 2 + 1))) ^ 24 *
              (1 / ((2 * (1 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 1 : ℝ) ^ 8 * (4 * 12 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
                ((1 / 2 : ℝ) ^ 9 * 9 * (1 + 2 / Real.sqrt 105) ^ 8 * ((4 * 12 : ℝ)⁻¹) ^ 3))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le) (by positivity)
    | IH3 =>
      refine rpow_le_of_pow_le (by simp [thm1Prefactor]; norm_num) (by positivity) (n := 12) (by norm_num) ?_
      rw [mul_pow, rpow_pow_nat (by positivity)]
      have hexp : (ihSigma .IH3 : ℝ) / (velBeta .rigidBoth + 1) * (12 : ℕ) = (8 : ℕ) := by
        simp [ihSigma, velBeta]; norm_num
      rw [hexp, Real.rpow_natCast, hA_pow8_IH3]
      simp only [thm1Prefactor, velBeta, ihSigma, Nat.cast_ofNat]
      have hden_le : (2 * (2 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 2 : ℝ) ^ 8 * (4 * 3 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
          ((1 / 2 : ℝ) ^ 9 * 9 * (1 + 2 / Real.sqrt 105) ^ 8 * ((4 * 3 : ℝ)⁻¹) ^ 3) ≤
          (2 * (2 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 2 : ℝ) ^ 8 * (4 * 3 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
          ((1 / 2 : ℝ) ^ 9 * 9 * (1224695 / 1024695 : ℝ) ^ 8 * ((4 * 3 : ℝ)⁻¹) ^ 3) := by gcongr
      calc ((21630 / 10000 : ℝ)) ^ 12
          ≤ ((2 + 1) / (2 * (2 + 2 + 1))) ^ 12 *
              ((2 : ℝ) ^ 8 / ((2 * (2 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 2 : ℝ) ^ 8 * (4 * 3 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
                ((1 / 2 : ℝ) ^ 9 * 9 * (1224695 / 1024695 : ℝ) ^ 8 * ((4 * 3 : ℝ)⁻¹) ^ 3))) := by norm_num
        _ ≤ ((2 + 1) / (2 * (2 + 2 + 1))) ^ 12 *
              ((2 : ℝ) ^ 8 / ((2 * (2 + 2 + 1 : ℝ)) ^ 8 * ((2 + 3 - 2 : ℝ) ^ 8 * (4 * 3 * (2 * 2 + 3) : ℝ) ^ 4)⁻¹ *
                ((1 / 2 : ℝ) ^ 9 * 9 * (1 + 2 / Real.sqrt 105) ^ 8 * ((4 * 3 : ℝ)⁻¹) ^ 3))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le) (by positivity)

/-- Theorem 1 Certified Bounds (Tables 1 and 2). -/
theorem thm1_certified_bottom_bounds :
    ∀ (reg : VelRegime) (ih : IHConfig) (R : ℝ),
      (100000 : ℝ) ≤ R →
      masterLayerOptDelta ih (velBeta reg) (velCoeff reg ih R) < 1 ∧
      thm1Prefactor reg ih * R ^ (-(thm1DecayExponent reg ih)) ≤
        masterLayerBound ih (velBeta reg) (velCoeff reg ih R)
          (masterLayerOptDelta ih (velBeta reg) (velCoeff reg ih R)) := by
  intro reg ih R hR
  cases reg with
  | universal => exact cert_universal ih R hR
  | stressFree => exact cert_stressFree ih R hR
  | rigidBottom => exact cert_rigidBottom ih R hR
  | rigidBoth => exact cert_rigidBoth ih R hR

end GoluskinBottomHeatLoss
