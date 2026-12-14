/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Core Definitions for `GoluskinBottomHeatLoss`

Shared definitions for the Lean 4 formalization of
*Goluskin's (2016) Bottom Heat-Loss Conjecture Is True: Algebraic Bounds in Internally Heated
Convection at All Prandtl Numbers* (`v1.05`):

- Section 2: Thermal boundary configurations `IHConfig` (`IH1` cold bottom, `IH3` insulated bottom),
  conductive profile `conductiveProfile`, conductive normalization `ihMass` (`m = 12, 3`) and
  response exponent `ihSigma` (`σ = 1, 2`), concave test functions `expConcaveTest` and
  `quadConcaveTest`, thin-layer Green kernels `greenKernel`, master layer coefficient
  `masterLayerCoeff`, optimal thickness `masterLayerOptDelta`, and the four wall-velocity regimes
  `VelRegime` (`velBeta`, `velCoeff`, `thm1Prefactor`, `thm1Exponent`);
- Section 3: Half-line stress-free trace Green function `sfHalfLineGreen`, stress-free spectral
  multiplier `sfTraceFactor`, clamped projection residual `clampedResidual`, and Taylor remainder
  kernel `clampedTaylorKernel`;
- Section 5: Rotating infinite-Prandtl constants `rotAStar`, `rotCStar`, `rotRho1`, `rotRho2`,
  rotating Stokes / NH-QG vertical-velocity multipliers, and Zhang et al. (2026) comparison branches;
- Section 6: Weighted wall-measurement moments `weightMoment1`, `weightMoment2`, `weightMoment3`,
  scalar residual `sfMeanResidual`, exact shifted Chebyshev polynomial witnesses
  `shiftedChebPoly`, `chebWeightPoly`, `sfMeanWitnesses` (all 10 witnesses of Table 3);
- Section 7: Prior functional `priorBoundFunctional` (`𝓑[μ₀]`) and Stokes-kernel probe polynomials.
-/

@[expose] public section

namespace GoluskinBottomHeatLoss

open scoped BigOperators
open MeasureTheory

/-! ## 1. Thermal Boundary Configurations and Conductive Profiles (Section 2.1) -/

/-- Internally heated convection thermal bottom-plate boundary configuration:
`IH1` has an isothermal cold bottom (`T(0) = 0`), while `IH3` has an insulated bottom
(`T_z(0) = 0`). Both configurations have a cold top plate (`T(1) = 0`). -/
inductive IHConfig : Type
  | IH1
  | IH3
  deriving DecidableEq, Repr

/-- Conductive normalization constant `m`: `12` in IH1 and `3` in IH3 (Eq. (3)). -/
def ihMass : IHConfig → ℕ
  | .IH1 => 12
  | .IH3 => 3

/-- Bottom response thickness exponent `σ`: `1` in IH1 (`Y = B`) and `2` in IH3 (`Y = D₀`). -/
def ihSigma : IHConfig → ℕ
  | .IH1 => 1
  | .IH3 => 2

/-- Static conductive temperature profile `C(z)` solving `-C'' = 1` with the thermal boundary
conditions of `ih` (Eq. (3)): `z(1 - z)/2` in IH1 and `(1 - z²)/2` in IH3. -/
noncomputable def conductiveProfile : IHConfig → ℝ → ℝ
  | .IH1, z => z * (1 - z) / 2
  | .IH3, z => (1 - z ^ 2) / 2

/-- Exact derivative `C'(z)` of the static conductive temperature profile. -/
noncomputable def conductiveProfileDeriv : IHConfig → ℝ → ℝ
  | .IH1, z => 1 / 2 - z
  | .IH3, z => -z

/-- Rescaled conductive profile `C_δ(z) = δ² C(z / δ)` on the thin sublayer `(0, δ)`. -/
noncomputable def sublayerConductive (ih : IHConfig) (δ z : ℝ) : ℝ :=
  δ ^ 2 * conductiveProfile ih (z / δ)

/-- Global dissipation cap `E₀ = R / 2` (Eq. (6)). -/
noncomputable def globalE0 (R : ℝ) : ℝ := R / 2

/-- Global horizontal thermal dissipation cap `H₀ = 1 / (4 m)` (Eq. (6)). -/
noncomputable def globalH0 (ih : IHConfig) : ℝ := (4 * (ihMass ih : ℝ))⁻¹

/-! ## 2. Concave Test Functions and Thin-Layer Green Kernels (Sections 2.2--2.4) -/

/-- Quadratic cutoff profile `χ(z) = (1 - z/δ)_+²` on `(0, δ)` (Section 2.3). -/
noncomputable def cutoffChi (δ z : ℝ) : ℝ :=
  (max 0 (1 - z / δ)) ^ 2

/-- Exponential bounded concave test function `φ(τ) = λ₀ (1 - exp(-τ / λ₀))` (Section 2.3). -/
noncomputable def expConcaveTest (lam0 τ : ℝ) : ℝ :=
  lam0 * (1 - Real.exp (-τ / lam0))

/-- Clipped quadratic bounded concave test function `φ(τ) = λ₀ (1 - (1 - τ / (2 λ₀))_+²)`
(Section 2.3). -/
noncomputable def quadConcaveTest (lam0 τ : ℝ) : ℝ :=
  lam0 * (1 - (max 0 (1 - τ / (2 * lam0))) ^ 2)

/-- Green kernel `K_δ(z, y)` of `-∂_{zz}` on `(0, δ)` with `K_δ = 0` at `z = δ` and the
homogeneous bottom boundary condition of `ih` at `z = 0` (Section 2.4). -/
noncomputable def greenKernel : IHConfig → ℝ → ℝ → ℝ → ℝ
  | .IH1, δ, z, y => min z y - z * y / δ
  | .IH3, δ, z, y => δ - max z y

/-- Master thin-layer penalty coefficient `c_σ = 1 / ((β + 3 - σ) √(4 m (2 β + 3)))` (Eq. (8)). -/
noncomputable def masterLayerCoeff (ih : IHConfig) (β : ℝ) : ℝ :=
  ((β + 3 - (ihSigma ih : ℝ)) * Real.sqrt (4 * (ihMass ih : ℝ) * (2 * β + 3)))⁻¹

/-- Master thin-layer lower-bound function `δ^σ (1/2 - c_σ L δ^{β+1})` (Eq. (8)). -/
noncomputable def masterLayerBound (ih : IHConfig) (β L δ : ℝ) : ℝ :=
  δ ^ (ihSigma ih) * (1 / 2 - masterLayerCoeff ih β * L * δ ^ (β + 1))

/-- Unique maximizing thickness `δ_* ∈ (0, 1]` in Eq. (9) (`δ_* = 1` when `L ≤ 0`). -/
noncomputable def masterLayerOptDelta (ih : IHConfig) (β L : ℝ) : ℝ :=
  if L ≤ 0 then 1
  else min 1
    (((ihSigma ih : ℝ) / (2 * ((ihSigma ih : ℝ) + β + 1) * masterLayerCoeff ih β * L)) ^
      ((β + 1)⁻¹))

/-- The four wall-velocity growth regimes of Theorem 1 (Tables 1 and 2). -/
inductive VelRegime : Type
  | universal
  | stressFree
  | rigidBottom
  | rigidBoth
  deriving DecidableEq, Repr

/-- Wall-velocity growth exponent `β` for each regime of Table 1. -/
noncomputable def velBeta : VelRegime → ℝ
  | .universal => 1 / 2
  | .stressFree => 1
  | .rigidBottom => 3 / 2
  | .rigidBoth => 2

/-- Admissible velocity coefficient `L(R)` from Table 1 (with `E₀ = R / 2`, `H₀ = 1 / (4 m)`). -/
noncomputable def velCoeff (reg : VelRegime) (ih : IHConfig) (R : ℝ) : ℝ :=
  match reg with
  | .universal => Real.sqrt (globalE0 R / 2)
  | .stressFree =>
      Real.sqrt (R ^ (1 / 2 : ℝ) * (globalE0 R) ^ (3 / 4 : ℝ) * (globalH0 ih) ^ (1 / 4 : ℝ) /
        (3 * Real.sqrt 3))
  | .rigidBottom =>
      R ^ (1 / 2 : ℝ) * (globalE0 R * globalH0 ih) ^ (1 / 4 : ℝ) / Real.sqrt 3
  | .rigidBoth =>
      (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + 2 / Real.sqrt 105) *
        (globalE0 R) ^ (1 / 8 : ℝ) * (R * Real.sqrt (globalH0 ih)) ^ (3 / 4 : ℝ)

/-- Certified conservatively rounded prefactor from Table 2 (Theorem 1, valid for `R ≥ 10⁵`). -/
noncomputable def thm1Prefactor : VelRegime → IHConfig → ℝ
  | .universal, .IH1 => 17306 / 10000
  | .universal, .IH3 => 23044 / 10000
  | .stressFree, .IH1 => 20316 / 10000
  | .stressFree, .IH3 => 39049 / 10000
  | .rigidBottom, .IH1 => 16518 / 10000
  | .rigidBottom, .IH3 => 28138 / 10000
  | .rigidBoth, .IH1 => 14197 / 10000
  | .rigidBoth, .IH3 => 21630 / 10000

/-- Decay exponent `γ > 0` in `Y ≥ c R^{-γ}` from Table 2 (Theorem 1). -/
noncomputable def thm1DecayExponent : VelRegime → IHConfig → ℝ
  | .universal, .IH1 => 1 / 3
  | .universal, .IH3 => 2 / 3
  | .stressFree, .IH1 => 5 / 16
  | .stressFree, .IH3 => 5 / 8
  | .rigidBottom, .IH1 => 3 / 10
  | .rigidBottom, .IH3 => 3 / 5
  | .rigidBoth, .IH1 => 7 / 24
  | .rigidBoth, .IH3 => 7 / 12

/-! ## 3. Stress-Free Trace and Clamped Biharmonic Operators (Section 3) -/

/-- Stress-free trace prefactor `k / (2 (k + √(k² + λ²))²)` in Lemma 3.1 (Eq. (14)). -/
noncomputable def sfTraceFactor (k lam : ℝ) : ℝ :=
  k / (2 * (k + Real.sqrt (k ^ 2 + lam ^ 2)) ^ 2)

/-- Half-line Green solution `φ₁(y) = (e^{-k y} - e^{-ω_k y}) / (ω_k² - k²)` with
`ω_k = √(k² + λ²)` in Lemma 3.1. -/
noncomputable def sfHalfLineGreen (k lam y : ℝ) : ℝ :=
  (Real.exp (-k * y) - Real.exp (-Real.sqrt (k ^ 2 + lam ^ 2) * y)) / lam ^ 2

/-- Clamped orthogonal-projection residual `z³ (1 - z)³ / 3` on `[0, 1]` (Section 3.4). -/
noncomputable def clampedResidual (z : ℝ) : ℝ :=
  z ^ 3 * (1 - z) ^ 3 / 3

/-- Taylor remainder kernel `K_T(y) = -y (1 - y)²` for the averaging weight `4 - 6 x`
(Section 3.4). -/
def clampedTaylorKernel (y : ℝ) : ℝ :=
  -y * (1 - y) ^ 2

/-! ## 4. Rotating Infinite-Prandtl Constants (Section 5, Theorem 2) -/

/-- Rotating multiplier constant `A_* = (2^{2/3} / 3) √(36 / (5 π))` (Eq. (19)). -/
noncomputable def rotAStar : ℝ :=
  ((2 : ℝ) ^ (2 / 3 : ℝ) / 3) * Real.sqrt (36 / (5 * Real.pi))

/-- Rotating mean-temperature constant `C_* = √(3/4) A_*` (Eq. (19)). -/
noncomputable def rotCStar : ℝ :=
  Real.sqrt (3 / 4) * rotAStar

/-- First rotation threshold `ρ₁ = 144 / (11 A_* √(3/8))` for IH1 (Section 5). -/
noncomputable def rotRho1 : ℝ :=
  144 / (11 * rotAStar * Real.sqrt (3 / 8))

/-- Second rotation threshold `ρ₂ = 72 / (17 A_* √(3/8))` for IH3 (Section 5). -/
noncomputable def rotRho2 : ℝ :=
  72 / (17 * rotAStar * Real.sqrt (3 / 8))

/-- Rotating Stokes vertical-velocity multiplier `R k² μ / (μ³ + Ω² ℓ²)` where `μ = k² + ℓ²`
(Eq. (20)). -/
noncomputable def rotStokesMultiplier (R Ω k ℓ : ℝ) : ℝ :=
  let μ := k ^ 2 + ℓ ^ 2
  R * k ^ 2 * μ / (μ ^ 3 + Ω ^ 2 * ℓ ^ 2)

/-- NH-QG vertical-velocity multiplier `ρ k⁴ / (k⁶ + ℓ²)` (Section 5.2). -/
noncomputable def nhqgMultiplier (ρ k ℓ : ℝ) : ℝ :=
  ρ * k ^ 4 / (k ^ 6 + ℓ ^ 2)

/-- Theorem 2 common rotating mean-temperature lower bound
`0.83697 ρ^{-3/4} - 2.73646 ρ^{-3/2}` (Eq. (18)). -/
noncomputable def rotMeanLower (ρ : ℝ) : ℝ :=
  (83697 / 100000 : ℝ) * ρ ^ (-(3 / 4 : ℝ)) - (273646 / 100000 : ℝ) * ρ ^ (-(3 / 2 : ℝ))

/-- Zhang et al. (2026) NH-QG intermediate branch `1.132 ρ^{-6/7} - 1.606 ρ^{-9/7}`. -/
noncomputable def zhangIntermediate (ρ : ℝ) : ℝ :=
  (1132 / 1000 : ℝ) * ρ ^ (-(6 / 7 : ℝ)) - (1606 / 1000 : ℝ) * ρ ^ (-(9 / 7 : ℝ))

/-- Zhang et al. (2026) NH-QG large-`ρ` branch `0.6599 ρ^{-3/4} - 1.512 ρ^{-3/2}`. -/
noncomputable def zhangLargeRho (ρ : ℝ) : ℝ :=
  (6599 / 10000 : ℝ) * ρ ^ (-(3 / 4 : ℝ)) - (1512 / 1000 : ℝ) * ρ ^ (-(3 / 2 : ℝ))

/-! ## 5. Weighted Wall Moments and Chebyshev Witnesses (Section 6, Theorem 3) -/

/-- First moment `a₁(f) = ∫_0^1 x f(x) dx` of a normalized wall weight `f` (Section 6.1). -/
noncomputable def weightMoment1 (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x * f x

/-- Second moment `a₂(f) = ∫_0^1 f(x)² dx` of a normalized wall weight `f` (Section 6.1). -/
noncomputable def weightMoment2 (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (f x) ^ 2

/-- Convective third moment `a₃(f) = ∫_0^1 (∫_x^1 y f(y) dy)² dx` of a normalized wall weight `f`
(Section 6.1). -/
noncomputable def weightMoment3 (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (∫ y in x..1, y * f y) ^ 2

/-- Scalar residual Eq. (24) certifying `Θ_* ≥ c R^{-5/17}` from weight moments `(a₁, a₂, a₃)`,
width parameter `h > 0`, layer thickness `δ ≥ 0`, and prefactor `c > 0`. -/
noncomputable def sfMeanResidual (ih : IHConfig) (a1 a2 a3 h c δ : ℝ) : ℝ :=
  let K := a3 * h ^ 3 * c ^ (5 / 4 : ℝ) / (3 * Real.sqrt 3)
  match ih with
  | .IH1 =>
      let Q0 := min (1 / 2 : ℝ) ((3 * K / 16) ^ (4 / 5 : ℝ))
      2 * (1 / 2 - δ * a1) ^ 2 + 2 * Q0 ^ 2 - c * a2 / h - K * Q0 ^ (3 / 4 : ℝ)
  | .IH3 =>
      let Q0 := (1 / 2 : ℝ)
      (1 - δ * a1) ^ 2 - c * a2 / h - K * Q0 ^ (3 / 4 : ℝ)

/-- Shifted Chebyshev polynomial of the first kind `T_j(2 X - 1)` in `ℚ[X]`. -/
noncomputable def shiftedChebPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => Polynomial.C 2 * Polynomial.X - 1
  | n + 2 =>
      Polynomial.C 2 * (Polynomial.C 2 * Polynomial.X - 1) * shiftedChebPoly (n + 1) -
        shiftedChebPoly n

/-- Exact definite integral `∫_0^1 P(x) dx ∈ ℚ` of a rational polynomial `P ∈ ℚ[X]`. -/
noncomputable def polyIntegral01 (P : Polynomial ℚ) : ℚ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i / (i + 1 : ℚ)

/-- Exact primitive `∫_0^X P(t) dt ∈ ℚ[X]` of a rational polynomial `P ∈ ℚ[X]`. -/
noncomputable def polyPrimitive0 (P : Polynomial ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.monomial (i + 1) (P.coeff i / (i + 1 : ℚ))

/-- Integer-coefficient Chebyshev shape polynomial `g(X) = ∑_j b_j T_j(2 X - 1) ∈ ℚ[X]`. -/
noncomputable def chebShapePoly (coeffs : List ℤ) : Polynomial ℚ :=
  (coeffs.zipIdx).foldl
    (fun acc (b, j) => acc + Polynomial.C (b : ℚ) * shiftedChebPoly j) 0

/-- Normalized nonnegative rational polynomial weight `f(X) = g(X)² / ∫_0^1 g²` in `ℚ[X]`. -/
noncomputable def chebWeightPoly (coeffs : List ℤ) : Polynomial ℚ :=
  let g2 := (chebShapePoly coeffs) ^ 2
  Polynomial.C (polyIntegral01 g2)⁻¹ * g2

/-- Record specifying one integer-coefficient Chebyshev witness from `weights.json` / Table 3.
`R0 = 0` encodes the asymptotic `δ = 0` limiting witness ("all sufficiently large `R`"). -/
structure SFMeanWitness where
  ih : IHConfig
  R0 : ℕ
  cheb : List ℤ
  h : ℚ
  c : ℚ

/-- Exact table of all 10 integer-coefficient degree-7 Chebyshev witnesses from Table 3 /
`weights.json`. -/
def sfMeanWitnesses : List SFMeanWitness :=
  [ { ih := .IH1, R0 := 100000
      cheb := [100000000, -112240163, -7285276, 15403340, 7821948, 1042634, -2328727, -2453214]
      h := 5042553937 / 1000000000, c := 101508524 / 100000000 },
    { ih := .IH1, R0 := 1000000
      cheb := [100000000, -112191600, -7576693, 15882280, 7586055, 986311, -2298723, -2425029]
      h := 5087791755 / 1000000000, c := 109770719 / 100000000 },
    { ih := .IH1, R0 := 10000000
      cheb := [100000000, -112165738, -7721469, 16119349, 7468007, 960268, -2283091, -2410695]
      h := 5105880604 / 1000000000, c := 114056362 / 100000000 },
    { ih := .IH1, R0 := 100000000
      cheb := [100000000, -112172488, -7780455, 16249382, 7406005, 938393, -2283285, -2406612]
      h := 5114811738 / 1000000000, c := 116254758 / 100000000 },
    { ih := .IH1, R0 := 0
      cheb := [100000000, -90002275, -20237522, 1527618, 1968179, 3136330, 2401533, 1242927]
      h := 4285711449 / 1000000000, c := 118556942 / 100000000 },
    { ih := .IH3, R0 := 100000
      cheb := [100000000, -135259287, 20545505, 25983596, -6390428, -7792922, -701059, 3620411]
      h := 5198943171 / 1000000000, c := 159085172 / 100000000 },
    { ih := .IH3, R0 := 1000000
      cheb := [100000000, -112130143, -7765540, 16138568, 7453788, 970613, -2268050, -2403617]
      h := 4007817902 / 1000000000, c := 164344999 / 100000000 },
    { ih := .IH3, R0 := 10000000
      cheb := [100000000, -135225465, 20400048, 26256539, -6643177, -7707238, -661738, 3590069]
      h := 5275850753 / 1000000000, c := 166954074 / 100000000 },
    { ih := .IH3, R0 := 100000000
      cheb := [100000000, -135229244, 20392840, 26304497, -6696511, -7692455, -648337, 3588848]
      h := 5289402461 / 1000000000, c := 168328332 / 100000000 },
    { ih := .IH3, R0 := 0
      cheb := [100000000, -135228837, 20377821, 26353793, -6747472, -7677027, -637394, 3585970]
      h := 5302964003 / 1000000000, c := 169755807 / 100000000 } ]

/-! ## 6. Prior Fixed-Period Functional (Section 7, Eq. (25)) -/

/-- Explicit integral functional `𝓑[μ₀] = (∫_0^1 z exp(-∫_0^z μ₀)) / (∫_0^1 exp(-∫_0^z μ₀))`
from Eq. (25) (Section 7). -/
noncomputable def priorBoundFunctional (μ0 : ℝ → ℝ) : ℝ :=
  (∫ z in (0 : ℝ)..1, z * Real.exp (-(∫ y in (0 : ℝ)..z, μ0 y))) /
    (∫ z in (0 : ℝ)..1, Real.exp (-(∫ y in (0 : ℝ)..z, μ0 y)))

/-- Clamped no-slip probe response `v(z) = p₀(z)² - p₀(z)³ / 2` with `p₀(z) = z (1 - z)`
(Section 7). -/
noncomputable def clampedProbeResponse (z : ℝ) : ℝ :=
  let p0 := z * (1 - z)
  p0 ^ 2 - p0 ^ 3 / 2

end GoluskinBottomHeatLoss
