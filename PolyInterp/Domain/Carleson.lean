/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Domain.Kernel

/-!
# Separation and Carleson measures in a convex domain

Theorems 5 and 6 of the paper, for every anisotropic distance. See `blueprint/E_domain.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)} {K : ℕ → Rn n → Rn n → ℝ} {ρ : Rn n → Rn n → ℝ}

/-- The polynomials vary slowly at the scale `1 / k` of the anisotropic distance. -/
theorem IsSmoothConvexDomain.exists_abs_sub_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ x ∈ Ω, ∀ y ∈ Ω,
      modelDist Ω x y ≤ δ / k → |p x - p y| ≤
        C * (k * modelDist Ω x y) * √(domainSize Ω k x) * √(∫ z in Ω, p z ^ 2) := by
  sorry

/-- **Theorem 5**: the points of `Λ k` are at distance at least `ε / k`. Only the Riesz–Fischer
property is needed. -/
theorem IsRieszFischer.exists_separated (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hρ : IsAnisotropicDist Ω ρ) (hK : IsPolyKernel (volume.restrict Ω) K)
    {Λ : ℕ → Finset (Rn n)} (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω)
    (hΛ : IsRieszFischer (volume.restrict Ω) K Λ) :
    ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → (Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / k ≤ ρ x y := by
  sorry

/-- **Theorem 5**: the balls `B(λ, ε / k)` are pairwise disjoint. -/
theorem IsRieszFischer.exists_pairwiseDisjoint (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hρ : IsAnisotropicDist Ω ρ) (hK : IsPolyKernel (volume.restrict Ω) K)
    {Λ : ℕ → Finset (Rn n)} (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω)
    (hΛ : IsRieszFischer (volume.restrict Ω) K Λ) :
    ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (Λ k : Set (Rn n)).PairwiseDisjoint fun x ↦ distBall ρ Ω x (ε / k) := by
  sorry

/-- **Theorem 6.** The measures `ν k` are Carleson measures for `(P_k, χ_Ω dV)` if and only if
`ν_k(B(x, 1 / k)) ≤ C V(B(x, 1 / k))`. -/
theorem IsSmoothConvexDomain.isCarleson_iff (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hρ : IsAnisotropicDist Ω ρ) (ν : ℕ → Measure (Rn n)) :
    IsCarleson Ω (volume.restrict Ω) ν ↔
      ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω,
        ν k (distBall ρ Ω x (1 / k)) ≤ C * volume (distBall ρ Ω x (1 / k)) := by
  sorry

/-- The Bessel inequality in degree `k + 1` for a separated sequence, used in the proof of
Theorem 1. -/
theorem IsSmoothConvexDomain.exists_sum_le_succ (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {Λ : ℕ → Finset (Rn n)}
    (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω)
    (hΛ : ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / k ≤ modelDist Ω x y) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n (k + 1),
      ∑ b ∈ Λ k, p b ^ 2 / K k b b ≤ C * ∫ x in Ω, p x ^ 2 := by
  sorry

end PolyInterp
