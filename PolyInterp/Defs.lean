/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

J. Antezana, J. Marzo, J. Ortega-Cerdà, *Necessary conditions for interpolation by multivariate
polynomials*, Comput. Methods Funct. Theory **21** (2021), 831–849 (MR4348905).

This file imports only `Mathlib` and contains the definitions that appear in the main theorems.

## Conventions

* Polynomials have real coefficients and are functions on `ℝⁿ`: `polySpace n k` is the space `P_k`
  of the polynomials of total degree at most `k`, and `dimPoly n k` is its dimension.
* The reproducing kernel is not chosen: `IsKernel V μ K` says that `K` is the reproducing kernel of
  `V` in `L²(μ)`. It exists and is unique for the measures of the paper.
* The sequences of the paper are indexed by the degree `k ≥ 1`; balls of radius `1 / k` have no
  meaning for `k = 0`.
* The unit ball `𝔹` is closed, as in the paper.
* The equilibrium measure is a probability measure.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace ComplexOrder

@[expose] public noncomputable section

namespace PolyInterp

/-- The space `ℝⁿ` with its Euclidean norm. -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The space `ℂⁿ` with its Euclidean norm. -/
abbrev Cn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

/-! ## Polynomials and reproducing kernels -/

/-- The function on `ℝⁿ` defined by a polynomial, as a linear map. -/
def polyFun (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] (Rn n → ℝ) where
  toFun p x := MvPolynomial.eval (fun i ↦ x i) p
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp

/-- The space `P_k` of the polynomials of total degree at most `k` in `n` variables. -/
def polySpace (n k : ℕ) : Submodule ℝ (Rn n → ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin n) ℝ k).map (polyFun n)

/-- The dimension of `P_k`. -/
def dimPoly (n k : ℕ) : ℕ := Module.finrank ℝ (polySpace n k)

/-- `K` is the reproducing kernel of the space of functions `V` in `L²(μ)`. -/
structure IsKernel {X : Type*} [MeasurableSpace X] (V : Submodule ℝ (X → ℝ)) (μ : Measure X)
    (K : X → X → ℝ) : Prop where
  mem : ∀ x, K x ∈ V
  reproducing : ∀ f ∈ V, ∀ x, ∫ y, K x y * f y ∂μ = f x

/-- `K k` is the reproducing kernel of `P_k` with the norm of `L²(μ)`, for all `k`. Its value on
the diagonal is the function `β_k(μ, x)` of the paper. -/
def IsPolyKernel (μ : Measure (Rn n)) (K : ℕ → Rn n → Rn n → ℝ) : Prop :=
  ∀ k, IsKernel (polySpace n k) μ (K k)

/-- The normalized reproducing kernel `κ_x = K(x, ·) / √K(x, x)`. -/
def normalizedKernel {X : Type*} (K : X → X → ℝ) (x y : X) : ℝ := K x y / √(K x x)

/-! ## Interpolating and sampling sequences -/

/-- The Riesz–Fischer property: the left inequality of (1.1). -/
def IsRieszFischer (μ : Measure (Rn n)) (K : ℕ → Rn n → Rn n → ℝ) (Λ : ℕ → Finset (Rn n)) : Prop :=
  ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ c : Rn n → ℝ,
    C⁻¹ * ∑ a ∈ Λ k, c a ^ 2 ≤ ∫ x, (∑ a ∈ Λ k, c a * normalizedKernel (K k) a x) ^ 2 ∂μ

/-- `Λ` is interpolating (Definition 1): the normalized reproducing kernels are a Riesz sequence,
with a constant that does not depend on `k`. -/
def IsInterpolating (μ : Measure (Rn n)) (K : ℕ → Rn n → Rn n → ℝ) (Λ : ℕ → Finset (Rn n)) :
    Prop :=
  ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ c : Rn n → ℝ,
    C⁻¹ * ∑ a ∈ Λ k, c a ^ 2 ≤ ∫ x, (∑ a ∈ Λ k, c a * normalizedKernel (K k) a x) ^ 2 ∂μ ∧
      ∫ x, (∑ a ∈ Λ k, c a * normalizedKernel (K k) a x) ^ 2 ∂μ ≤ C * ∑ a ∈ Λ k, c a ^ 2

/-- `Λ` is sampling, or Marcinkiewicz–Zygmund (Definition 2): the normalized reproducing kernels are
a frame, with constants that do not depend on `k`. Here `⟨p, κ_a⟩ = p(a) / √K(a, a)`. -/
def IsSampling (μ : Measure (Rn n)) (K : ℕ → Rn n → Rn n → ℝ) (Λ : ℕ → Finset (Rn n)) : Prop :=
  ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k,
    C⁻¹ * ∑ a ∈ Λ k, p a ^ 2 / K k a a ≤ ∫ x, p x ^ 2 ∂μ ∧
      ∫ x, p x ^ 2 ∂μ ≤ C * ∑ a ∈ Λ k, p a ^ 2 / K k a a

/-- The measures `ν k` on the set `S` are Carleson measures for the spaces `P_k` with the norm of
`L²(μ)` (Definition 3). -/
def IsCarleson (S : Set (Rn n)) (μ : Measure (Rn n)) (ν : ℕ → Measure (Rn n)) : Prop :=
  ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k,
    ∫⁻ x in S, ENNReal.ofReal (p x ^ 2) ∂ν k ≤ C * ∫⁻ x, ENNReal.ofReal (p x ^ 2) ∂μ

/-- The functions `K(a, ·)`, `a ∈ Λ`, are pairwise orthogonal in `L²(μ)` and span `P_k`: they are an
orthogonal basis of reproducing kernels. The points of `Λ` can be anywhere in `ℝⁿ`. -/
structure IsOrthogonalKernelBasis (k : ℕ) (μ : Measure (Rn n)) (K : Rn n → Rn n → ℝ)
    (Λ : Set (Rn n)) : Prop where
  orthogonal : Λ.Pairwise fun a b ↦ ∫ x, K a x * K b x ∂μ = 0
  span_eq : Submodule.span ℝ (K '' Λ) = polySpace n k

/-! ## The ball -/

/-- The measure `dμ_a = (1 - |x|²)^{a - 1/2} χ_𝔹 dV`. -/
def ballMeasure (n : ℕ) (a : ℝ) : Measure (Rn n) :=
  (volume.restrict (closedBall 0 1)).withDensity
    fun x ↦ ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ (a - 1 / 2))

/-- The equilibrium measure of the unit ball: `dμ₀ = (1 - |x|²)^{-1/2} dV`, normalized. -/
def ballEquilibrium (n : ℕ) : Measure (Rn n) := (ballMeasure n 0 univ)⁻¹ • ballMeasure n 0

/-- The anisotropic distance `ρ(x, y) = arccos (⟨x, y⟩ + √(1 - |x|²) √(1 - |y|²))` of the unit
ball. -/
def ballDist (x y : Rn n) : ℝ := Real.arccos (⟪x, y⟫ + √(1 - ‖x‖ ^ 2) * √(1 - ‖y‖ ^ 2))

/-- The ball `B(x, r) = {y ∈ S : ρ(x, y) < r}` of a distance `ρ` on the set `S`. -/
def distBall (ρ : Rn n → Rn n → ℝ) (S : Set (Rn n)) (x : Rn n) (r : ℝ) : Set (Rn n) :=
  {y ∈ S | ρ x y < r}

/-! ## Convex domains -/

/-- `Ω` is a smooth bounded convex domain of `ℝⁿ`. -/
structure IsSmoothConvexDomain (Ω : Set (Rn n)) : Prop where
  convex : Convex ℝ Ω
  isBounded : Bornology.IsBounded Ω
  nonempty : Ω.Nonempty
  exists_defining : ∃ σ : Rn n → ℝ, ContDiff ℝ ∞ σ ∧ Ω = {x | σ x < 0} ∧
    ∀ x, σ x = 0 → fderiv ℝ σ x ≠ 0

/-- The distance `d(x, ∂Ω)`. -/
def bdDist (Ω : Set (Rn n)) (x : Rn n) : ℝ := infDist x (frontier Ω)

/-- The model of the anisotropic distances of `Ω`: `|x - y| + |√d(x, ∂Ω) - √d(y, ∂Ω)|`. -/
def modelDist (Ω : Set (Rn n)) (x y : Rn n) : ℝ := dist x y + |√(bdDist Ω x) - √(bdDist Ω y)|

/-- `ρ` is an anisotropic distance on `Ω`: it is comparable to `modelDist Ω`. The Riemannian
distances that the paper constructs in Section 2.2 have this property. -/
def IsAnisotropicDist (Ω : Set (Rn n)) (ρ : Rn n → Rn n → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ x ∈ Ω, ∀ y ∈ Ω,
    C⁻¹ * modelDist Ω x y ≤ ρ x y ∧ ρ x y ≤ C * modelDist Ω x y

/-- The square of the norm of the vector `v` at the point `x` in the metric of Section 2.2. The
first term is the pullback of the metric of the sphere of radius `r` in `ℝⁿ⁺¹` whose projection is
the ball of radius `r` in `Ω`, tangent to `∂Ω` at the point nearest to `x`; the second one is
the Euclidean metric; `χ` is the partition of unity. -/
def gluedMetric (Ω : Set (Rn n)) (r : ℝ) (χ : Rn n → ℝ) (x v : Rn n) : ℝ :=
  χ x * (‖v‖ ^ 2 + (r - bdDist Ω x) ^ 2 / (r ^ 2 - (r - bdDist Ω x) ^ 2) *
      (fderiv ℝ (bdDist Ω) x v) ^ 2) + (1 - χ x) * ‖v‖ ^ 2

/-- The distance of the metric `gluedMetric Ω r χ`: the infimum of the lengths of the `C¹` curves in
`Ω` from `x` to `y`. -/
def gluedDist (Ω : Set (Rn n)) (r : ℝ) (χ : Rn n → ℝ) (x y : Rn n) : ℝ :=
  sInf {L | ∃ γ : ℝ → Rn n, ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω) ∧
    L = ∫ t in (0 : ℝ)..1, √(gluedMetric Ω r χ (γ t) (deriv γ t))}

/-! ## The equilibrium measure -/

/-- The inclusion of `ℝⁿ` in `ℂⁿ`. -/
def toCn (x : Rn n) : Cn n := WithLp.toLp 2 fun i ↦ (x i : ℂ)

/-- The Siciak extremal function `G_L(z) = sup (log⁺ |p(z)| / deg p)` over the polynomials `p` with
`|p| ≤ 1` on `L`. It is finite if `L` is not pluripolar, for example if `L` has interior points. -/
def siciak (L : Set (Rn n)) (z : Cn n) : ℝ :=
  sSup {t | ∃ p : MvPolynomial (Fin n) ℂ, 1 ≤ p.totalDegree ∧
    (∀ x ∈ L, ‖MvPolynomial.eval (fun i ↦ toCn x i) p‖ ≤ 1) ∧
    t = Real.posLog ‖MvPolynomial.eval (fun i ↦ z i) p‖ / p.totalDegree}

/-- The pluricomplex Green function `G_L^*`, the upper semicontinuous regularization of `G_L`. -/
def pluriGreen (L : Set (Rn n)) (z : Cn n) : ℝ := limsup (siciak L) (𝓝 z)

/-- The complex Hessian `∂²u / ∂zᵢ∂z̄ⱼ`. -/
def complexHessian (u : Cn n → ℝ) (z : Cn n) : Matrix (Fin n) (Fin n) ℂ := fun i j ↦
  let D (v w : Cn n) : ℂ := (fderiv ℝ (fderiv ℝ u) z v w : ℝ)
  let e (i : Fin n) : Cn n := EuclideanSpace.single i 1
  (D (e i) (e j) + D (Complex.I • e i) (Complex.I • e j) +
    Complex.I * (D (e i) (Complex.I • e j) - D (Complex.I • e i) (e j))) / 4

/-- `μ` is the equilibrium measure of the compact set `L ⊆ ℝⁿ ⊆ ℂⁿ`, which must not be pluripolar
(it is enough that `L` has interior points): the Monge–Ampère measure `(dd^c G_L^*)ⁿ`, normalized to
be a probability measure. By the theorem of Bedford and Taylor the Monge–Ampère measure of a
locally bounded plurisubharmonic function `u` is the limit of the measures
`c det (∂²u_j / ∂zᵢ∂z̄ⱼ) dV` for every sequence of smooth plurisubharmonic functions `u_j` that
decreases to `u`, in any open set; this property determines it, because locally there are such
sequences, and it is used here as the definition. The smooth bounded convex domains have exactly one
equilibrium measure (`IsSmoothConvexDomain.exists_isEquilibriumMeasure`,
`IsSmoothConvexDomain.isEquilibriumMeasure_unique`). -/
structure IsEquilibriumMeasure (L : Set (Rn n)) (μ : Measure (Rn n)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  isMongeAmpere : ∃ c > (0 : ℝ), ∀ (W : Set (Cn n)) (u : ℕ → Cn n → ℝ), IsOpen W →
    (∀ j, ContDiffOn ℝ ∞ (u j) W ∧ ∀ z ∈ W, (complexHessian (u j) z).PosSemidef) →
    (∀ z ∈ W, Antitone fun j ↦ u j z) →
    (∀ z ∈ W, Tendsto (fun j ↦ u j z) atTop (𝓝 (pluriGreen L z))) →
    ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ W →
      Tendsto (fun j ↦ c * ∫ z, f z * (complexHessian (u j) z).det.re) atTop
        (𝓝 (∫ x, f (toCn x) ∂μ))

/-- The convergence `(dim P_k)⁻¹ β_k(μ, x) dμ(x) → μeq` in the weak-* topology. -/
def BergmanConvergence (μ : Measure (Rn n)) (K : ℕ → Rn n → Rn n → ℝ) (μeq : Measure (Rn n)) :
    Prop :=
  ∀ f : Rn n → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun k ↦ (dimPoly n k : ℝ)⁻¹ * ∫ x, f x * K k x x ∂μ) atTop (𝓝 (∫ x, f x ∂μeq))

/-- **Theorem of Berman, Boucksom and Witt Nyström** (Acta Math. 207 (2011), 1–27) for Lebesgue
measure on the domain `Ω`: if the measure has the Bernstein–Markov property (the first hypothesis),
the measures `(dim P_k)⁻¹ β_k(x) dV(x)` converge to the equilibrium measure. It is proved for the
smooth bounded convex domains in `IsSmoothConvexDomain.bermanBoucksomWittNystrom`. The
Bernstein–Markov property of these domains is proved too. -/
def BermanBoucksomWittNystrom (Ω : Set (Rn n)) : Prop :=
  ∀ (K : ℕ → Rn n → Rn n → ℝ) (μeq : Measure (Rn n)),
    (∃ C N : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ x ∈ Ω,
      p x ^ 2 ≤ C * (k : ℝ) ^ N * ∫ y in Ω, p y ^ 2) →
    IsPolyKernel (volume.restrict Ω) K → IsEquilibriumMeasure (closure Ω) μeq →
      BergmanConvergence (volume.restrict Ω) K μeq

/-! ## Weak limits -/

/-- The measure `N⁻¹ ∑_{a ∈ S} δ_a`. -/
def countingMeasure {X : Type*} [MeasurableSpace X] (N : ℕ) (S : Finset X) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ a ∈ S, Measure.dirac a

/-- `lim sup σ_k ≤ σ₀` in the weak topology. -/
def LimsupLE {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (σ : ℕ → Measure X)
    (σ₀ : Measure X) : Prop :=
  ∀ f : X → ℝ≥0, Continuous f → (∃ B, ∀ x, f x ≤ B) →
    limsup (fun k ↦ ∫⁻ x, f x ∂σ k) atTop ≤ ∫⁻ x, f x ∂σ₀

/-- `lim inf σ_k ≥ σ₀` in the weak topology. -/
def LiminfGE {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (σ : ℕ → Measure X)
    (σ₀ : Measure X) : Prop :=
  ∀ f : X → ℝ≥0, Continuous f → ∫⁻ x, f x ∂σ₀ ≤ liminf (fun k ↦ ∫⁻ x, f x ∂σ k) atTop

/-! ## Bessel functions -/

/-- The entire function `J*_ν(r) = r^{-ν} J_ν(r)`, where `J_ν` is the Bessel function. -/
def besselStar (ν r : ℝ) : ℝ :=
  2 ^ (-ν) * (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((r : ℂ) / 2) ^ 2)).re

end PolyInterp
