/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
import GoluskinBottomHeatLoss

/-!
# Solution Module for `GoluskinBottomHeatLossTarget`

Complete proof of `GoluskinBottomHeatLossTarget.goluskin_bottom_heat_loss_core_theorems` from the
unconditional pure-Mathlib `GoluskinBottomHeatLoss` library (zero custom axioms, zero open proofs).
-/

@[expose] public section

namespace GoluskinBottomHeatLossTarget

open scoped BigOperators
open MeasureTheory

theorem goluskin_bottom_heat_loss_core_theorems :
    let expTest : ℝ → ℝ → ℝ := fun lam0 τ => lam0 * (1 - Real.exp (-τ / lam0))
    let quadTest : ℝ → ℝ → ℝ := fun lam0 τ => lam0 * (1 - (max 0 (1 - τ / (2 * lam0))) ^ 2)
    let cutoffChi : ℝ → ℝ → ℝ := fun δ z => (max 0 (1 - z / δ)) ^ 2
    let masterCoeff : ℕ → ℕ → ℝ → ℝ := fun m σ β =>
      ((β + 3 - (σ : ℝ)) * Real.sqrt (4 * (m : ℝ) * (2 * β + 3)))⁻¹
    let masterBound : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ := fun m σ β L δ =>
      δ ^ σ * (1 / 2 - masterCoeff m σ β * L * δ ^ (β + 1))
    let masterOpt : ℕ → ℕ → ℝ → ℝ → ℝ := fun m σ β L =>
      if L ≤ 0 then 1
      else min 1 (((σ : ℝ) / (2 * ((σ : ℝ) + β + 1) * masterCoeff m σ β * L)) ^ ((β + 1)⁻¹))
    let sfTraceFactor : ℝ → ℝ → ℝ := fun k lam => k / (2 * (k + Real.sqrt (k ^ 2 + lam ^ 2)) ^ 2)
    let sfHalfLineGreen : ℝ → ℝ → ℝ → ℝ := fun k lam y =>
      (Real.exp (-k * y) - Real.exp (-Real.sqrt (k ^ 2 + lam ^ 2) * y)) / lam ^ 2
    let rotAStar : ℝ := ((2 : ℝ) ^ (2 / 3 : ℝ) / 3) * Real.sqrt (36 / (5 * Real.pi))
    let rotCStar : ℝ := Real.sqrt (3 / 4) * rotAStar
    let rotMeanLower : ℝ → ℝ := fun ρ =>
      (83697 / 100000 : ℝ) * ρ ^ (-(3 / 4 : ℝ)) - (273646 / 100000 : ℝ) * ρ ^ (-(3 / 2 : ℝ))
    let wMom1 : (ℝ → ℝ) → ℝ := fun f => ∫ x in (0 : ℝ)..1, x * f x
    let wMom2 : (ℝ → ℝ) → ℝ := fun f => ∫ x in (0 : ℝ)..1, (f x) ^ 2
    let wMom3 : (ℝ → ℝ) → ℝ := fun f => ∫ x in (0 : ℝ)..1, (∫ y in x..1, y * f y) ^ 2
    let sfResIH1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a1 a2 a3 h c δ =>
      let K := a3 * h ^ 3 * c ^ (5 / 4 : ℝ) / (3 * Real.sqrt 3)
      let Q0 := min (1 / 2 : ℝ) ((3 * K / 16) ^ (4 / 5 : ℝ))
      2 * (1 / 2 - δ * a1) ^ 2 + 2 * Q0 ^ 2 - c * a2 / h - K * Q0 ^ (3 / 4 : ℝ)
    let sfResIH3 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a1 a2 a3 h c δ =>
      let K := a3 * h ^ 3 * c ^ (5 / 4 : ℝ) / (3 * Real.sqrt 3)
      (1 - δ * a1) ^ 2 - c * a2 / h - K * (1 / 2 : ℝ) ^ (3 / 4 : ℝ)
    let priorFunc : (ℝ → ℝ) → ℝ := fun μ0 =>
      (∫ z in (0 : ℝ)..1, z * Real.exp (-(∫ y in (0 : ℝ)..z, μ0 y))) /
        (∫ z in (0 : ℝ)..1, Real.exp (-(∫ y in (0 : ℝ)..z, μ0 y)))
    -- (1) Theorem 1: Concave test-function coercivity, IH1/IH3 Green-kernel pairing & double
    --     integrals, master layer optimization, and all 8 certified Table 3 lower bounds (R ≥ 10⁵)
    ((∀ δ : ℝ, 0 < δ → let lam0 : ℝ := δ ^ 2 / 2
        (∀ τ ≥ 0, 0 ≤ expTest lam0 τ ∧ expTest lam0 τ ≤ τ ∧ |expTest lam0 τ - lam0 / 2| ≤ lam0 / 2 ∧
          ∀ z ∈ Set.Icc (0 : ℝ) δ, cutoffChi δ z ≤ cutoffChi δ z * deriv (expTest lam0) τ + (2 / δ ^ 2) * expTest lam0 τ) ∧
        (∀ τ ≥ 0, 0 ≤ quadTest lam0 τ ∧ quadTest lam0 τ ≤ τ ∧ |quadTest lam0 τ - lam0 / 2| ≤ lam0 / 2 ∧
          ∀ z ∈ Set.Icc (0 : ℝ) δ,
            cutoffChi δ z ≤ cutoffChi δ z * max 0 (1 - τ / (2 * lam0)) + (2 / δ ^ 2) * quadTest lam0 τ)) ∧
     (∀ δ : ℝ, 0 < δ →
        (∀ (g w : ℝ → ℝ), ContDiff ℝ 2 g → Continuous w → g δ = 0 → g 0 = 0 →
          (∫ z in (0 : ℝ)..δ, w z * g z) ^ 2 ≤ (∫ z in (0 : ℝ)..δ, (deriv g z) ^ 2) *
            (∫ z in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, (min z y - z * y / δ) * w z * w y)) ∧
        (∀ (g w : ℝ → ℝ), ContDiff ℝ 2 g → Continuous w → g δ = 0 → deriv g 0 = 0 →
          (∫ z in (0 : ℝ)..δ, w z * g z) ^ 2 ≤ (∫ z in (0 : ℝ)..δ, (deriv g z) ^ 2) *
            (∫ z in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, (δ - max z y) * w z * w y)) ∧
        (∀ β ≥ 0,
          (∫ z in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, (min z y - z * y / δ) * z ^ β * y ^ β) =
            δ ^ (2 * β + 3) / ((β + 2) ^ 2 * (2 * β + 3)) ∧
          (∫ z in (0 : ℝ)..δ, ∫ y in (0 : ℝ)..δ, (δ - max z y) * z ^ β * y ^ β) =
            δ ^ (2 * β + 3) / ((β + 1) ^ 2 * (2 * β + 3)))) ∧
     (∀ (m σ : ℕ) (β L : ℝ), (m = 12 ∧ σ = 1 ∨ m = 3 ∧ σ = 2) → 0 ≤ β → 0 ≤ L →
        0 < masterOpt m σ β L ∧ masterOpt m σ β L ≤ 1 ∧
        (∀ δ ∈ Set.Ioc (0 : ℝ) 1, masterBound m σ β L δ ≤ masterBound m σ β L (masterOpt m σ β L))) ∧
     (∀ R : ℝ, (100000 : ℝ) ≤ R →
        let L_u : ℝ := Real.sqrt (R / 4)
        let L_sf1 : ℝ := Real.sqrt (R ^ (1 / 2 : ℝ) * (R / 2) ^ (3 / 4 : ℝ) * (48 : ℝ)⁻¹ ^ (1 / 4 : ℝ) / (3 * Real.sqrt 3))
        let L_sf3 : ℝ := Real.sqrt (R ^ (1 / 2 : ℝ) * (R / 2) ^ (3 / 4 : ℝ) * (12 : ℝ)⁻¹ ^ (1 / 4 : ℝ) / (3 * Real.sqrt 3))
        let L_rb1 : ℝ := R ^ (1 / 2 : ℝ) * ((R / 2) * (48 : ℝ)⁻¹) ^ (1 / 4 : ℝ) / Real.sqrt 3
        let L_rb3 : ℝ := R ^ (1 / 2 : ℝ) * ((R / 2) * (12 : ℝ)⁻¹) ^ (1 / 4 : ℝ) / Real.sqrt 3
        let L_b1 : ℝ := (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + 2 / Real.sqrt 105) *
          (R / 2) ^ (1 / 8 : ℝ) * (R * Real.sqrt (48 : ℝ)⁻¹) ^ (3 / 4 : ℝ)
        let L_b3 : ℝ := (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + 2 / Real.sqrt 105) *
          (R / 2) ^ (1 / 8 : ℝ) * (R * Real.sqrt (12 : ℝ)⁻¹) ^ (3 / 4 : ℝ)
        (17306 / 10000 : ℝ) * R ^ (-(1 / 3 : ℝ)) ≤ masterBound 12 1 (1 / 2) L_u (masterOpt 12 1 (1 / 2) L_u) ∧
        (23044 / 10000 : ℝ) * R ^ (-(2 / 3 : ℝ)) ≤ masterBound 3 2 (1 / 2) L_u (masterOpt 3 2 (1 / 2) L_u) ∧
        (20316 / 10000 : ℝ) * R ^ (-(5 / 16 : ℝ)) ≤ masterBound 12 1 1 L_sf1 (masterOpt 12 1 1 L_sf1) ∧
        (39049 / 10000 : ℝ) * R ^ (-(5 / 8 : ℝ)) ≤ masterBound 3 2 1 L_sf3 (masterOpt 3 2 1 L_sf3) ∧
        (16518 / 10000 : ℝ) * R ^ (-(3 / 10 : ℝ)) ≤ masterBound 12 1 (3 / 2) L_rb1 (masterOpt 12 1 (3 / 2) L_rb1) ∧
        (28138 / 10000 : ℝ) * R ^ (-(3 / 5 : ℝ)) ≤ masterBound 3 2 (3 / 2) L_rb3 (masterOpt 3 2 (3 / 2) L_rb3) ∧
        (14197 / 10000 : ℝ) * R ^ (-(7 / 24 : ℝ)) ≤ masterBound 12 1 2 L_b1 (masterOpt 12 1 2 L_b1) ∧
        (21630 / 10000 : ℝ) * R ^ (-(7 / 12 : ℝ)) ≤ masterBound 3 2 2 L_b3 (masterOpt 3 2 2 L_b3))) ∧
    -- (2) Lemma 3.1 & Section 3.4: Quantitative stress-free trace & clamped biharmonic interpolation
    ((∀ (k lam : ℝ), 0 < k → 0 < lam →
        let ω : ℝ := Real.sqrt (k ^ 2 + lam ^ 2)
        sfHalfLineGreen k lam 0 = 0 ∧
        (∀ y, -deriv (deriv (sfHalfLineGreen k lam)) y + ω ^ 2 * sfHalfLineGreen k lam y = Real.exp (-k * y)) ∧
        (∫ y in Set.Ioi (0 : ℝ), Real.exp (-k * y) * sfHalfLineGreen k lam y) = 1 / (2 * k * (k + ω) ^ 2) ∧
        sfTraceFactor k lam ≤ 1 / (6 * Real.sqrt 3 * lam) ∧
        sfTraceFactor (lam / Real.sqrt 3) lam = 1 / (6 * Real.sqrt 3 * lam) ∧
        (∀ (N : ℕ) (η : ℕ → ℂ) (z : ℝ), z ∈ Set.Icc (0 : ℝ) 1 →
          let wHat : ℂ := ∑ j ∈ Finset.Icc 1 N,
            (-(Complex.I * (k : ℂ)) * η j / (((k ^ 2 + ((j : ℝ) * Real.pi) ^ 2 : ℝ)) : ℂ)) *
              ((Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * z) : ℝ) : ℂ)
          ‖wHat‖ ^ 2 ≤ (min z (1 - z)) ^ 2 * sfTraceFactor k lam *
            ∑ j ∈ Finset.Icc 1 N, (((j : ℝ) * Real.pi) ^ 2 + k ^ 2 + lam ^ 2) * ‖η j‖ ^ 2)) ∧
     (∀ (v : ℝ → ℝ), ContDiff ℝ 2 v → v 0 = 0 → v 1 = 0 → deriv v 0 = 0 → deriv v 1 = 0 →
        (∫ z in (0 : ℝ)..1, (v z) ^ 2) ≤ (1 / 420) * ∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2) ∧
     (∀ (v : ℝ → ℝ), ContDiff ℝ 4 v → v 0 = 0 → v 1 = 0 → deriv v 0 = 0 → deriv v 1 = 0 →
        let A : ℝ := Real.sqrt (∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2)
        let F : ℝ := Real.sqrt (∫ z in (0 : ℝ)..1, (iteratedDeriv 4 v z) ^ 2)
        Real.sqrt 420 * A ≤ F ∧
        ∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv v) z| ≤ Real.sqrt 2 * (1 + 2 / Real.sqrt 105) * A ^ (3 / 4 : ℝ) * F ^ (1 / 4 : ℝ)) ∧
     (∀ (k R e_k : ℝ) (v θ : ℝ → ℝ), 0 < k → 0 < R → 0 ≤ e_k → ContDiff ℝ 4 v → Continuous θ →
        v 0 = 0 → v 1 = 0 → deriv v 0 = 0 → deriv v 1 = 0 →
        (∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 v z - 2 * k ^ 2 * deriv (deriv v) z + k ^ 4 * v z = R * k ^ 2 * θ z) →
        Real.sqrt (∫ z in (0 : ℝ)..1, (deriv (deriv v) z) ^ 2) ≤ k * Real.sqrt e_k →
        let H_k : ℝ := k ^ 2 * ∫ z in (0 : ℝ)..1, (θ z) ^ 2
        let Bnd : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + 2 / Real.sqrt 105) * e_k ^ (1 / 8 : ℝ) * R ^ (3 / 4 : ℝ) * H_k ^ (3 / 8 : ℝ)
        ∀ z ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv v) z| ≤ Bnd ∧ |v z| ≤ (z ^ 2 / 2) * Bnd)) ∧
    -- (3) Theorem 2: Rotating Pr = ∞ Stokes/NH-QG multipliers, series bound, bottom & mean bounds
    ((∀ (R Ω k ℓ : ℝ) (Upar Uperp phat W T : ℂ), 0 < k → 0 < ℓ → 0 < Ω →
        let μ : ℝ := k ^ 2 + ℓ ^ 2
        Complex.I * (k : ℂ) * Upar + (ℓ : ℂ) * W = 0 →
        (μ : ℂ) * Upar - (Ω : ℂ) * Uperp = -(Complex.I * (k : ℂ) * phat) →
        (μ : ℂ) * Uperp + (Ω : ℂ) * Upar = 0 →
        (μ : ℂ) * W = (ℓ : ℂ) * phat + (R : ℂ) * T →
        W = ((R * k ^ 2 * μ / (μ ^ 3 + Ω ^ 2 * ℓ ^ 2) : ℝ) : ℂ) * T) ∧
     (∀ (R Ω k ℓ : ℝ), 0 ≤ R → 0 < Ω → 0 < k → 0 < ℓ →
        (R * k ^ 2 * (k ^ 2 + ℓ ^ 2) / ((k ^ 2 + ℓ ^ 2) ^ 3 + Ω ^ 2 * ℓ ^ 2)) / k ≤
          ((2 : ℝ) ^ (2 / 3 : ℝ) / 3) * (R * Ω ^ (-(4 / 3 : ℝ))) * k * ℓ ^ (-(4 / 3 : ℝ))) ∧
     (∀ (ρ k ℓ : ℝ), 0 ≤ ρ → 0 < k → 0 < ℓ →
        (ρ * k ^ 4 / (k ^ 6 + ℓ ^ 2)) / k ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) / 3) * ρ * k * ℓ ^ (-(4 / 3 : ℝ))) ∧
     (∀ r : ℝ, 0 < r →
        2 * (∑' j : ℕ, min ((((j + 1 : ℕ) : ℝ) * Real.pi * r) ^ 2) 1 / (((j + 1 : ℕ) : ℝ) * Real.pi) ^ (8 / 3 : ℝ)) ≤
          (36 / (5 * Real.pi)) * r ^ (5 / 3 : ℝ)) ∧
     (∀ (ρ B D0 : ℝ), 0 < ρ →
        ((∀ δ ∈ Set.Ioc (0 : ℝ) 1, δ * (1 / 2 - (rotAStar * Real.sqrt (3 / 8) / 48) * ρ * δ ^ (5 / 6 : ℝ)) ≤ B) →
          min (5 / 22 : ℝ) ((116978 / 10000 : ℝ) * ρ ^ (-(6 / 5 : ℝ))) ≤ B) ∧
        ((∀ δ ∈ Set.Ioc (0 : ℝ) 1, δ ^ 2 * (1 / 2 - (rotAStar * Real.sqrt (3 / 8) / 12) * ρ * δ ^ (5 / 6 : ℝ)) ≤ D0) →
          min (5 / 34 : ℝ) ((259655 / 10000 : ℝ) * ρ ^ (-(12 / 5 : ℝ))) ≤ D0)) ∧
     (∀ (ρ Θ H : ℝ), (9081 / 1000 : ℝ) ≤ ρ → 0 ≤ H → H ≤ Θ →
        (∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), 1 - δ ≤ Real.sqrt (2 * (Θ - H) / δ) + rotCStar * ρ * δ ^ (1 / 3 : ℝ) * H) →
        rotMeanLower ρ ≤ Θ) ∧
     (∀ ρ : ℝ, (1918 / 100 : ℝ) ≤ ρ →
        (6599 / 10000 : ℝ) * ρ ^ (-(3 / 4 : ℝ)) - (1512 / 1000 : ℝ) * ρ ^ (-(3 / 2 : ℝ)) < rotMeanLower ρ) ∧
     (∀ ρ : ℝ, (1433 / 100 : ℝ) ≤ ρ →
        (1132 / 1000 : ℝ) * ρ ^ (-(6 / 7 : ℝ)) - (1606 / 1000 : ℝ) * ρ ^ (-(9 / 7 : ℝ)) < rotMeanLower ρ)) ∧
    -- (4) Theorem 3: Weighted wall inequality, scalar reduction, and all 10 Table 4 prefactors
    ((∀ (δ : ℝ) (f D : ℝ → ℝ), 0 < δ → Continuous f → Continuous D →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) → (∀ y ∈ Set.Icc (0 : ℝ) δ, 0 ≤ D y) →
        ((1 / δ) * ∫ r in (0 : ℝ)..δ, r * f (r / δ) * (∫ y in (0 : ℝ)..r, D y)) ^ 2 ≤
          δ ^ 3 * wMom3 f * ∫ y in (0 : ℝ)..δ, (D y) ^ 2) ∧
     (∀ (R a1 a2 a3 h c Θ Q : ℝ), 0 < R → 0 ≤ a1 → a1 ≤ 1 → 0 ≤ a2 → 0 ≤ a3 → 0 < h → 0 < c →
        0 ≤ Θ → 0 ≤ Q → Q ≤ 1 / 2 →
        let δ : ℝ := h * R ^ (-(5 / 17 : ℝ))
        let L2 : ℝ := R ^ (5 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) * Θ ^ (1 / 4 : ℝ) / (3 * Real.sqrt 3)
        (δ ≤ 1 / 2 → 2 * (1 / 2 - δ * a1) ^ 2 + 2 * Q ^ 2 ≤ Θ * (a2 / δ + a3 * L2 * δ ^ 3) →
          0 < sfResIH1 a1 a2 a3 h c δ → c * R ^ (-(5 / 17 : ℝ)) ≤ Θ) ∧
        (δ ≤ 1 → (1 - δ * a1) ^ 2 ≤ Θ * (a2 / δ + a3 * L2 * δ ^ 3) →
          0 < sfResIH3 a1 a2 a3 h c δ → c * R ^ (-(5 / 17 : ℝ)) ≤ Θ)) ∧
     (∀ spec ∈ ([(100000, (101508524 / 100000000 : ℝ)), (1000000, 109770719 / 100000000),
        (10000000, 114056362 / 100000000), (100000000, 116254758 / 100000000), (0, 118556942 / 100000000)] : List (ℕ × ℝ)),
        ∃ (f : ℝ → ℝ) (h : ℝ), Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x in (0 : ℝ)..1, f x) = 1 ∧ 0 < h ∧
          (0 < spec.1 → ∀ R : ℝ, (spec.1 : ℝ) ≤ R →
            h * R ^ (-(5 / 17 : ℝ)) < 1 / 2 ∧ 0 < sfResIH1 (wMom1 f) (wMom2 f) (wMom3 f) h spec.2 (h * R ^ (-(5 / 17 : ℝ)))) ∧
          (spec.1 = 0 → 0 < sfResIH1 (wMom1 f) (wMom2 f) (wMom3 f) h spec.2 0)) ∧
     (∀ spec ∈ ([(100000, (159085172 / 100000000 : ℝ)), (1000000, 164344999 / 100000000),
        (10000000, 166954074 / 100000000), (100000000, 168328332 / 100000000), (0, 169755807 / 100000000)] : List (ℕ × ℝ)),
        ∃ (f : ℝ → ℝ) (h : ℝ), Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x in (0 : ℝ)..1, f x) = 1 ∧ 0 < h ∧
          (0 < spec.1 → ∀ R : ℝ, (spec.1 : ℝ) ≤ R →
            h * R ^ (-(5 / 17 : ℝ)) < 1 ∧ 0 < sfResIH3 (wMom1 f) (wMom2 f) (wMom3 f) h spec.2 (h * R ^ (-(5 / 17 : ℝ)))) ∧
          (spec.1 = 0 → 0 < sfResIH3 (wMom1 f) (wMom2 f) (wMom3 f) h spec.2 0))) ∧
    -- (5) Section 7: Exact monotonicity and monotone-partition Riemann upper enclosure of 𝓑[μ₀]
    ((∀ (μ1 μ2 : ℝ → ℝ), Continuous μ1 → Continuous μ2 →
        (∀ z ∈ Set.Icc (0 : ℝ) 1, μ1 z ≤ μ2 z) → priorFunc μ2 ≤ priorFunc μ1) ∧
     (∀ (N : ℕ) (t : Fin (N + 1) → ℝ) (μ0 : ℝ → ℝ), 1 ≤ N → StrictMono t → t 0 = 0 → t (Fin.last N) = 1 →
        Continuous μ0 → (∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ μ0 z) →
        let w : ℝ → ℝ := fun z => Real.exp (-(∫ y in (0 : ℝ)..z, μ0 y))
        priorFunc μ0 ≤ (∑ j : Fin N, w (t j.castSucc) * ((t j.succ) ^ 2 - (t j.castSucc) ^ 2) / 2) /
          (∑ j : Fin N, w (t j.succ) * (t j.succ - t j.castSucc)))) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro δ hδ
    have h := GoluskinBottomHeatLoss.thm1_concave_and_thin_layer_master.1 δ hδ
    exact ⟨fun τ hτ => let h1 := h.1 τ hτ; ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2.2⟩, h.2.1⟩
  · intro δ hδ
    have h1 := GoluskinBottomHeatLoss.thm1_concave_and_thin_layer_master.2.1 .IH1 δ hδ
    have h3 := GoluskinBottomHeatLoss.thm1_concave_and_thin_layer_master.2.1 .IH3 δ hδ
    refine ⟨fun g w hg hw hgd hg0 => h1.2.1 g w hg hw hgd (fun _ => hg0) (fun h => by cases h),
      fun g w hg hw hgd hdg0 => h3.2.1 g w hg hw hgd (fun h => by cases h) (fun _ => hdg0),
      fun β hβ => ⟨?_, ?_⟩⟩
    · simpa [GoluskinBottomHeatLoss.greenKernel, GoluskinBottomHeatLoss.ihSigma,
        show β + 3 - (1 : ℝ) = β + 2 by ring] using h1.2.2 β hβ
    · simpa [GoluskinBottomHeatLoss.greenKernel, GoluskinBottomHeatLoss.ihSigma,
        show β + 3 - (2 : ℝ) = β + 1 by ring] using h3.2.2 β hβ
  · intro m σ β L hms hβ hL
    rcases hms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := GoluskinBottomHeatLoss.thm1_concave_and_thin_layer_master.2.2 .IH1 β L hβ hL
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · have h := GoluskinBottomHeatLoss.thm1_concave_and_thin_layer_master.2.2 .IH3 β L hβ hL
      exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro R hR
    have h1 := (GoluskinBottomHeatLoss.thm1_certified_bottom_bounds .universal .IH1 R hR).2
    have h2 := (GoluskinBottomHeatLoss.thm1_certified_bottom_bounds .universal .IH3 R hR).2
    have h3 := (GoluskinBottomHeatLoss.thm1_certified_bottom_bounds .stressFree .IH1 R hR).2
    have h4 := (GoluskinBottomHeatLoss.thm1_certified_bottom_bounds .stressFree .IH3 R hR).2
    have h5 := (GoluskinBottomHeatLoss.thm1_certified_bottom_bounds .rigidBottom .IH1 R hR).2
    have h6 := (GoluskinBottomHeatLoss.thm1_certified_bottom_bounds .rigidBottom .IH3 R hR).2
    have h7 := (GoluskinBottomHeatLoss.thm1_certified_bottom_bounds .rigidBoth .IH1 R hR).2
    have h8 := (GoluskinBottomHeatLoss.thm1_certified_bottom_bounds .rigidBoth .IH3 R hR).2
    have hdiv : R / 2 / 2 = R / 4 := by ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [GoluskinBottomHeatLoss.thm1Prefactor, GoluskinBottomHeatLoss.thm1DecayExponent,
        GoluskinBottomHeatLoss.masterLayerBound, GoluskinBottomHeatLoss.masterLayerOptDelta,
        GoluskinBottomHeatLoss.masterLayerCoeff, GoluskinBottomHeatLoss.velBeta,
        GoluskinBottomHeatLoss.velCoeff, GoluskinBottomHeatLoss.globalE0,
        GoluskinBottomHeatLoss.globalH0, GoluskinBottomHeatLoss.ihMass,
        GoluskinBottomHeatLoss.ihSigma, hdiv] using h1
    · simpa [GoluskinBottomHeatLoss.thm1Prefactor, GoluskinBottomHeatLoss.thm1DecayExponent,
        GoluskinBottomHeatLoss.masterLayerBound, GoluskinBottomHeatLoss.masterLayerOptDelta,
        GoluskinBottomHeatLoss.masterLayerCoeff, GoluskinBottomHeatLoss.velBeta,
        GoluskinBottomHeatLoss.velCoeff, GoluskinBottomHeatLoss.globalE0,
        GoluskinBottomHeatLoss.globalH0, GoluskinBottomHeatLoss.ihMass,
        GoluskinBottomHeatLoss.ihSigma, hdiv] using h2
    · simpa [GoluskinBottomHeatLoss.thm1Prefactor, GoluskinBottomHeatLoss.thm1DecayExponent,
        GoluskinBottomHeatLoss.masterLayerBound, GoluskinBottomHeatLoss.masterLayerOptDelta,
        GoluskinBottomHeatLoss.masterLayerCoeff, GoluskinBottomHeatLoss.velBeta,
        GoluskinBottomHeatLoss.velCoeff, GoluskinBottomHeatLoss.globalE0,
        GoluskinBottomHeatLoss.globalH0, GoluskinBottomHeatLoss.ihMass,
        GoluskinBottomHeatLoss.ihSigma, show (4 * (12 : ℝ)) = 48 by norm_num] using h3
    · simpa [GoluskinBottomHeatLoss.thm1Prefactor, GoluskinBottomHeatLoss.thm1DecayExponent,
        GoluskinBottomHeatLoss.masterLayerBound, GoluskinBottomHeatLoss.masterLayerOptDelta,
        GoluskinBottomHeatLoss.masterLayerCoeff, GoluskinBottomHeatLoss.velBeta,
        GoluskinBottomHeatLoss.velCoeff, GoluskinBottomHeatLoss.globalE0,
        GoluskinBottomHeatLoss.globalH0, GoluskinBottomHeatLoss.ihMass,
        GoluskinBottomHeatLoss.ihSigma, show (4 * (3 : ℝ)) = 12 by norm_num] using h4
    · simpa [GoluskinBottomHeatLoss.thm1Prefactor, GoluskinBottomHeatLoss.thm1DecayExponent,
        GoluskinBottomHeatLoss.masterLayerBound, GoluskinBottomHeatLoss.masterLayerOptDelta,
        GoluskinBottomHeatLoss.masterLayerCoeff, GoluskinBottomHeatLoss.velBeta,
        GoluskinBottomHeatLoss.velCoeff, GoluskinBottomHeatLoss.globalE0,
        GoluskinBottomHeatLoss.globalH0, GoluskinBottomHeatLoss.ihMass,
        GoluskinBottomHeatLoss.ihSigma, show (4 * (12 : ℝ)) = 48 by norm_num] using h5
    · simpa [GoluskinBottomHeatLoss.thm1Prefactor, GoluskinBottomHeatLoss.thm1DecayExponent,
        GoluskinBottomHeatLoss.masterLayerBound, GoluskinBottomHeatLoss.masterLayerOptDelta,
        GoluskinBottomHeatLoss.masterLayerCoeff, GoluskinBottomHeatLoss.velBeta,
        GoluskinBottomHeatLoss.velCoeff, GoluskinBottomHeatLoss.globalE0,
        GoluskinBottomHeatLoss.globalH0, GoluskinBottomHeatLoss.ihMass,
        GoluskinBottomHeatLoss.ihSigma, show (4 * (3 : ℝ)) = 12 by norm_num] using h6
    · simpa [GoluskinBottomHeatLoss.thm1Prefactor, GoluskinBottomHeatLoss.thm1DecayExponent,
        GoluskinBottomHeatLoss.masterLayerBound, GoluskinBottomHeatLoss.masterLayerOptDelta,
        GoluskinBottomHeatLoss.masterLayerCoeff, GoluskinBottomHeatLoss.velBeta,
        GoluskinBottomHeatLoss.velCoeff, GoluskinBottomHeatLoss.globalE0,
        GoluskinBottomHeatLoss.globalH0, GoluskinBottomHeatLoss.ihMass,
        GoluskinBottomHeatLoss.ihSigma, show (4 * (12 : ℝ)) = 48 by norm_num] using h7
    · simpa [GoluskinBottomHeatLoss.thm1Prefactor, GoluskinBottomHeatLoss.thm1DecayExponent,
        GoluskinBottomHeatLoss.masterLayerBound, GoluskinBottomHeatLoss.masterLayerOptDelta,
        GoluskinBottomHeatLoss.masterLayerCoeff, GoluskinBottomHeatLoss.velBeta,
        GoluskinBottomHeatLoss.velCoeff, GoluskinBottomHeatLoss.globalE0,
        GoluskinBottomHeatLoss.globalH0, GoluskinBottomHeatLoss.ihMass,
        GoluskinBottomHeatLoss.ihSigma, show (4 * (3 : ℝ)) = 12 by norm_num] using h8
  · exact GoluskinBottomHeatLoss.sec3_wall_velocity_bounds_and_sf_trace.2.1
  · exact GoluskinBottomHeatLoss.sec3_4_clamped_biharmonic_interpolation.2.1
  · exact GoluskinBottomHeatLoss.sec3_4_clamped_biharmonic_interpolation.2.2.1
  · intro k R e_k v θ hk hR hek hv hθ hv0 hv1 hdv0 hdv1 hode hA
    exact (GoluskinBottomHeatLoss.sec3_4_clamped_biharmonic_interpolation.2.2.2
      k R e_k v θ hk hR hek hv hθ hv0 hv1 hdv0 hdv1 hode).2.2 hA
  · exact GoluskinBottomHeatLoss.thm2_rotating_bounds_and_nhqg_upgrade.1
  · exact GoluskinBottomHeatLoss.thm2_rotating_bounds_and_nhqg_upgrade.2.1
  · exact GoluskinBottomHeatLoss.thm2_rotating_bounds_and_nhqg_upgrade.2.2.1
  · exact GoluskinBottomHeatLoss.thm2_rotating_bounds_and_nhqg_upgrade.2.2.2.1
  · intro ρ B D0 hρ
    have h := GoluskinBottomHeatLoss.thm2_rotating_bounds_and_nhqg_upgrade.2.2.2.2.1 ρ B D0 hρ
    exact ⟨fun hb => (h.1 hb).2, fun hd => (h.2 hd).2⟩
  · exact GoluskinBottomHeatLoss.thm2_rotating_bounds_and_nhqg_upgrade.2.2.2.2.2.1
  · exact GoluskinBottomHeatLoss.thm2_rotating_bounds_and_nhqg_upgrade.2.2.2.2.2.2.1
  · exact GoluskinBottomHeatLoss.thm2_rotating_bounds_and_nhqg_upgrade.2.2.2.2.2.2.2
  · exact GoluskinBottomHeatLoss.thm3_weighted_wall_and_scalar_reduction.1
  · intro R a1 a2 a3 h c Θ Q hR ha10 ha11 ha2 ha3 hh hc hΘ hQ0 hQ1
    have h1 := (GoluskinBottomHeatLoss.thm3_weighted_wall_and_scalar_reduction.2.1
      .IH1 R a1 a2 a3 h c Θ Q hR ha10 ha11 ha2 ha3 hh hc hΘ hQ0 hQ1).1 rfl
    have h3 := (GoluskinBottomHeatLoss.thm3_weighted_wall_and_scalar_reduction.2.1
      .IH3 R a1 a2 a3 h c Θ Q hR ha10 ha11 ha2 ha3 hh hc hΘ hQ0 hQ1).2 rfl
    exact ⟨h1, h3⟩
  · intro spec hspec
    have cert : ∀ (R0 : ℕ) (c : ℝ) (w : GoluskinBottomHeatLoss.SFMeanWitness),
        w ∈ GoluskinBottomHeatLoss.sfMeanWitnesses → w.ih = .IH1 → w.R0 = R0 → (w.c : ℝ) = c → (0 : ℝ) < (w.h : ℝ) →
        ∃ (f : ℝ → ℝ) (h : ℝ), Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x in (0 : ℝ)..1, f x) = 1 ∧ 0 < h ∧
          (0 < R0 → ∀ R : ℝ, (R0 : ℝ) ≤ R →
            h * R ^ (-(5 / 17 : ℝ)) < 1 / 2 ∧
            0 < GoluskinBottomHeatLoss.sfMeanResidual .IH1
              (GoluskinBottomHeatLoss.weightMoment1 f) (GoluskinBottomHeatLoss.weightMoment2 f)
              (GoluskinBottomHeatLoss.weightMoment3 f) h c (h * R ^ (-(5 / 17 : ℝ)))) ∧
          (R0 = 0 →
            0 < GoluskinBottomHeatLoss.sfMeanResidual .IH1
              (GoluskinBottomHeatLoss.weightMoment1 f) (GoluskinBottomHeatLoss.weightMoment2 f)
              (GoluskinBottomHeatLoss.weightMoment3 f) h c 0) := by
      intro R0 c w hw hih hR0 hc_eq hpos
      subst hR0; subst hc_eq
      have hc := GoluskinBottomHeatLoss.thm3_certified_chebyshev_prefactors w hw
      refine ⟨fun x => Polynomial.aeval x (GoluskinBottomHeatLoss.chebWeightPoly w.cheb), (w.h : ℝ),
        Polynomial.continuous_aeval _, hc.2.1, hc.2.2.1, hpos, ?_, ?_⟩
      · intro hR0p R hR
        simpa [hih] using hc.2.2.2.2.2.2.1 hR0p R hR
      · intro hR0z
        simpa [hih] using hc.2.2.2.2.2.2.2 hR0z
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hspec
    rcases hspec with rfl | rfl | rfl | rfl | rfl
    · exact cert _ _ (GoluskinBottomHeatLoss.sfMeanWitnesses[0]'(by decide)) (List.getElem_mem _) rfl rfl (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses]) (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses])
    · exact cert _ _ (GoluskinBottomHeatLoss.sfMeanWitnesses[1]'(by decide)) (List.getElem_mem _) rfl rfl (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses]) (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses])
    · exact cert _ _ (GoluskinBottomHeatLoss.sfMeanWitnesses[2]'(by decide)) (List.getElem_mem _) rfl rfl (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses]) (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses])
    · exact cert _ _ (GoluskinBottomHeatLoss.sfMeanWitnesses[3]'(by decide)) (List.getElem_mem _) rfl rfl (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses]) (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses])
    · exact cert _ _ (GoluskinBottomHeatLoss.sfMeanWitnesses[4]'(by decide)) (List.getElem_mem _) rfl rfl (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses]) (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses])
  · intro spec hspec
    have cert : ∀ (R0 : ℕ) (c : ℝ) (w : GoluskinBottomHeatLoss.SFMeanWitness),
        w ∈ GoluskinBottomHeatLoss.sfMeanWitnesses → w.ih = .IH3 → w.R0 = R0 → (w.c : ℝ) = c → (0 : ℝ) < (w.h : ℝ) →
        ∃ (f : ℝ → ℝ) (h : ℝ), Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x in (0 : ℝ)..1, f x) = 1 ∧ 0 < h ∧
          (0 < R0 → ∀ R : ℝ, (R0 : ℝ) ≤ R →
            h * R ^ (-(5 / 17 : ℝ)) < 1 ∧
            0 < GoluskinBottomHeatLoss.sfMeanResidual .IH3
              (GoluskinBottomHeatLoss.weightMoment1 f) (GoluskinBottomHeatLoss.weightMoment2 f)
              (GoluskinBottomHeatLoss.weightMoment3 f) h c (h * R ^ (-(5 / 17 : ℝ)))) ∧
          (R0 = 0 →
            0 < GoluskinBottomHeatLoss.sfMeanResidual .IH3
              (GoluskinBottomHeatLoss.weightMoment1 f) (GoluskinBottomHeatLoss.weightMoment2 f)
              (GoluskinBottomHeatLoss.weightMoment3 f) h c 0) := by
      intro R0 c w hw hih hR0 hc_eq hpos
      subst hR0; subst hc_eq
      have hc := GoluskinBottomHeatLoss.thm3_certified_chebyshev_prefactors w hw
      refine ⟨fun x => Polynomial.aeval x (GoluskinBottomHeatLoss.chebWeightPoly w.cheb), (w.h : ℝ),
        Polynomial.continuous_aeval _, hc.2.1, hc.2.2.1, hpos, ?_, ?_⟩
      · intro hR0p R hR
        simpa [hih] using hc.2.2.2.2.2.2.1 hR0p R hR
      · intro hR0z
        simpa [hih] using hc.2.2.2.2.2.2.2 hR0z
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hspec
    rcases hspec with rfl | rfl | rfl | rfl | rfl
    · exact cert _ _ (GoluskinBottomHeatLoss.sfMeanWitnesses[5]'(by decide)) (List.getElem_mem _) rfl rfl (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses]) (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses])
    · exact cert _ _ (GoluskinBottomHeatLoss.sfMeanWitnesses[6]'(by decide)) (List.getElem_mem _) rfl rfl (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses]) (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses])
    · exact cert _ _ (GoluskinBottomHeatLoss.sfMeanWitnesses[7]'(by decide)) (List.getElem_mem _) rfl rfl (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses]) (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses])
    · exact cert _ _ (GoluskinBottomHeatLoss.sfMeanWitnesses[8]'(by decide)) (List.getElem_mem _) rfl rfl (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses]) (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses])
    · exact cert _ _ (GoluskinBottomHeatLoss.sfMeanWitnesses[9]'(by decide)) (List.getElem_mem _) rfl rfl (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses]) (by norm_num [GoluskinBottomHeatLoss.sfMeanWitnesses])
  · exact GoluskinBottomHeatLoss.sec4_and_sec7_weak_transfer_and_comparison.2.1
  · exact GoluskinBottomHeatLoss.sec4_and_sec7_weak_transfer_and_comparison.2.2.2.2.1

end GoluskinBottomHeatLossTarget
