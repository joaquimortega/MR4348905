/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Orthogonal.Basis
public import PolyInterp.Examples.Line
public import PolyInterp.Examples.Sparse
public import PolyInterp.Domain.Riemannian

/-!
# The theorems of the paper

J. Antezana, J. Marzo, J. Ortega-Cerdà, *Necessary conditions for interpolation by multivariate
polynomials*, Comput. Methods Funct. Theory **21** (2021), 831–849 (MR4348905).

The results in the form of the paper. The hypothesis `BermanBoucksomWittNystrom Ω` in
`theorem1` is the only result of the literature that is not proved. See `README.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {Ω : Set (Rn n)} {K : ℕ → Rn n → Rn n → ℝ} {ρ : Rn n → Rn n → ℝ}
  {Λ : ℕ → Finset (Rn n)}

/-! ## The kernel on the diagonal -/

/-- **Theorem 3.** `β_k(x) ≃ min (kⁿ / √d(x, ∂Ω), kⁿ⁺¹)`. -/
theorem theorem3 (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω,
      C⁻¹ * min ((k : ℝ) ^ n / √(bdDist Ω x)) ((k : ℝ) ^ (n + 1)) ≤ K k x x ∧
        K k x x ≤ C * min ((k : ℝ) ^ n / √(bdDist Ω x)) ((k : ℝ) ^ (n + 1)) := by
  sorry

/-- **Proposition 4.** `β_k(μ_a, x) ≃ min (kⁿ / d(x, ∂𝔹)^a, k^{n + 2a})`, for `|x| < 1`. -/
theorem proposition4 (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ ball (0 : Rn n) 1,
      C⁻¹ * min ((k : ℝ) ^ n / (1 - ‖x‖) ^ a) ((k : ℝ) ^ (n + 2 * a)) ≤ K k x x ∧
        K k x x ≤ C * min ((k : ℝ) ^ n / (1 - ‖x‖) ^ a) ((k : ℝ) ^ (n + 2 * a)) := by
  sorry

/-- **Proposition 4** on the sphere: `β_k(μ_a, x) ≃ k^{n + 2a}`, for `|x| = 1`. -/
theorem proposition4_sphere (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ sphere (0 : Rn n) 1,
      C⁻¹ * (k : ℝ) ^ (n + 2 * a) ≤ K k x x ∧ K k x x ≤ C * (k : ℝ) ^ (n + 2 * a) := by
  sorry

/-! ## The kernels of Petrushev and Xu -/

/-- **Theorem A** (Petrushev and Xu), with the properties in the order of the paper. -/
theorem theoremA (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ L : ℕ → Rn n → Rn n → ℝ,
      (∀ k : ℕ, 1 ≤ k → ∀ y, (fun x ↦ L k x y) ∈ polySpace n (2 * k)) ∧
      (∀ k x y, L k x y = L k y x) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ y,
        p y = ((ballMeasure n a).real univ)⁻¹ * ∫ x, L k x y * p x ∂ballMeasure n a) ∧
      (∀ γ : ℝ, 0 < γ → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
        ∀ y ∈ closedBall (0 : Rn n) 1,
          |L k x y| ≤ c * √(K k x x * K k y y) / (1 + k * ballDist x y) ^ γ) ∧
      (∀ γ : ℝ, 0 < γ → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ w ∈ closedBall (0 : Rn n) 1,
        ∀ y ∈ closedBall (0 : Rn n) 1, ∀ x ∈ distBall ballDist (closedBall 0 1) y (1 / k),
          |L k w x - L k w y| ≤
            c * (k * ballDist x y * √(K k w w * K k y y)) / (1 + k * ballDist w y) ^ γ) ∧
      ∃ ε > (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ y ∈ closedBall (0 : Rn n) 1,
        ∀ x ∈ distBall ballDist (closedBall 0 1) y (ε / k),
          C⁻¹ * K k y y ≤ L k x y ∧ L k x y ≤ C * K k y y := by
  sorry

/-- **Lemma B** (Petrushev and Xu). -/
theorem lemmaB (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) {α : ℝ}
    (hα : 0 < α) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ≥ γ₀, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      ∫ y, K k y y ^ α / (1 + k * ballDist x y) ^ γ ∂ballMeasure n a ≤
        C / K k x x ^ (1 - α) := by
  sorry

/-! ## Separation and Carleson measures -/

/-- **Theorem 5.** -/
theorem theorem5 (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) (hρ : IsAnisotropicDist Ω ρ)
    (hK : IsPolyKernel (volume.restrict Ω) K) (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω)
    (hΛ : IsInterpolating (volume.restrict Ω) K Λ) :
    ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      ((Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / k ≤ ρ x y) ∧
        (Λ k : Set (Rn n)).PairwiseDisjoint fun x ↦ distBall ρ Ω x (ε / k) := by
  sorry

/-- **Theorem 6.** -/
theorem theorem6 (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) (hρ : IsAnisotropicDist Ω ρ)
    (ν : ℕ → Measure (Rn n)) :
    IsCarleson Ω (volume.restrict Ω) ν ↔
      ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω,
        ν k (distBall ρ Ω x (1 / k)) ≤ C * volume (distBall ρ Ω x (1 / k)) := by
  sorry

/-- **Theorem 7.** -/
theorem theorem7 (hn : 1 ≤ n) (ha : 0 ≤ a) (ν : ℕ → Measure (Rn n)) :
    IsCarleson (closedBall 0 1) (ballMeasure n a) ν ↔
      ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
        ν k (distBall ballDist (closedBall 0 1) x (1 / k)) ≤
          C * ballMeasure n a (distBall ballDist (closedBall 0 1) x (1 / k)) := by
  sorry

/-! ## Density -/

/-- **Theorem 1.** The hypothesis `hBBN` is the theorem of Berman, Boucksom and Witt Nyström. -/
theorem theorem1 (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) (hBBN : BermanBoucksomWittNystrom Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)}
    (hμeq : IsEquilibriumMeasure (closure Ω) μeq) (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω)
    (hΛ : IsInterpolating (volume.restrict Ω) K Λ) {x : Rn n} {r : ℝ} (hxr : ball x r ⊆ Ω) :
    limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ ball x r).ncard : ℝ≥0∞) / dimPoly n k) atTop ≤
      μeq (ball x r) := by
  sorry

/-- **Theorem 1** without results of the literature: `μeq` is any limit of the Bergman measures,
and the ball is replaced by any set with boundary of Lebesgue measure zero. -/
theorem theorem1_of_bergmanConvergence (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence (volume.restrict Ω) K μeq) (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω)
    (hΛ : IsInterpolating (volume.restrict Ω) K Λ) {A : Set (Rn n)}
    (hA : volume (frontier A) = 0) :
    limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ A).ncard : ℝ≥0∞) / dimPoly n k) atTop ≤ μeq A := by
  sorry

/-- **Theorem C** (Berman and Ortega-Cerdà), for all open sets. -/
theorem theoremC (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) (hBBN : BermanBoucksomWittNystrom Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)}
    (hμeq : IsEquilibriumMeasure (closure Ω) μeq) (hΛ : IsSampling (volume.restrict Ω) K Λ)
    {U : Set (Rn n)} (hU : IsOpen U) :
    μeq U ≤ liminf (fun k ↦ (((Λ k : Set (Rn n)) ∩ U).ncard : ℝ≥0∞) / dimPoly n k) atTop := by
  sorry

/-- **Theorem 8**, sampling sequences, for all open sets. -/
theorem theorem8_sampling (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    (hΛ : IsSampling (ballMeasure n a) K Λ) {U : Set (Rn n)} (hU : IsOpen U) :
    ballEquilibrium n U ≤
      liminf (fun k ↦ (((Λ k : Set (Rn n)) ∩ U).ncard : ℝ≥0∞) / dimPoly n k) atTop := by
  sorry

/-- **Theorem 8**, interpolating sequences, for the sets with boundary of measure zero. -/
theorem theorem8_interpolating (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1) (hΛ : IsInterpolating (ballMeasure n a) K Λ)
    {A : Set (Rn n)} (hA : volume (frontier A) = 0) :
    limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ A).ncard : ℝ≥0∞) / dimPoly n k) atTop ≤
      ballEquilibrium n A := by
  sorry

/-- **Theorem 8** for Euclidean balls, as in the paper. -/
theorem theorem8 (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1) (x : Rn n) (r : ℝ) :
    (IsSampling (ballMeasure n a) K Λ → ballEquilibrium n (ball x r) ≤
      liminf (fun k ↦ (((Λ k : Set (Rn n)) ∩ ball x r).ncard : ℝ≥0∞) / dimPoly n k) atTop) ∧
    (IsInterpolating (ballMeasure n a) K Λ →
      limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ ball x r).ncard : ℝ≥0∞) / dimPoly n k) atTop ≤
        ballEquilibrium n (ball x r)) := by
  sorry

/-- The Remark after Theorem 8, for the balls of the anisotropic distance. -/
theorem theorem8_distBall (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1) {x : Rn n} (hx : x ∈ closedBall 0 1) (r : ℝ) :
    (IsSampling (ballMeasure n a) K Λ →
      ballEquilibrium n (distBall ballDist (closedBall 0 1) x r) ≤
        liminf (fun k ↦ (((Λ k : Set (Rn n)) ∩ distBall ballDist (closedBall 0 1) x r).ncard :
          ℝ≥0∞) / dimPoly n k) atTop) ∧
    (IsInterpolating (ballMeasure n a) K Λ →
      limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ distBall ballDist (closedBall 0 1) x r).ncard :
          ℝ≥0∞) / dimPoly n k) atTop ≤
        ballEquilibrium n (distBall ballDist (closedBall 0 1) x r)) := by
  sorry

/-- The density of the complete interpolating sequences (Section 3.4). -/
theorem tendsto_of_isSampling_of_isInterpolating (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1)
    (hs : IsSampling (ballMeasure n a) K Λ) (hi : IsInterpolating (ballMeasure n a) K Λ)
    (x : Rn n) (r : ℝ) :
    Tendsto (fun k ↦ (((Λ k : Set (Rn n)) ∩ ball x r).ncard : ℝ≥0∞) / dimPoly n k) atTop
      (𝓝 (ballEquilibrium n (ball x r))) := by
  sorry

/-! ## Orthogonal bases -/

/-- **Theorem D** (Fuglede) for exponentials. -/
theorem theoremD (hn : 2 ≤ n) {S : Set (Rn n)}
    (h : S.Pairwise fun u v ↦ ∫ x in closedBall (0 : Rn n) 1,
      Complex.exp (Complex.I * (⟪x, u⟫ : ℝ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (⟪x, v⟫ : ℝ))) = 0) : S.Finite := by
  sorry

/-- **Theorem D** (Fuglede) for the zeros of the Bessel function `J_{n/2}`. -/
theorem theoremD_bessel (hn : 2 ≤ n) {S : Set (Rn n)}
    (h : S.Pairwise fun u v ↦ Complex.besselJ (n / 2) ‖u - v‖ = 0) : S.Finite := by
  sorry

/-- **Theorem 2.** -/
theorem theorem2 (hn : 1 < n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ¬ ∃ S : Set (Rn n),
      IsOrthogonalKernelBasis k (ballMeasure n a) (K k) S := by
  sorry

end PolyInterp
