/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Orthogonal.Sampling
public import PolyInterp.Ball.Universality
public import PolyInterp.Fuglede.Orthogonal

/-!
# Orthogonal bases of reproducing kernels

Theorem 2 of the paper and the Remark after its proof. The points of the basis can be anywhere in
`ℝⁿ`: near the centre of the ball there are enough of them, because an orthogonal basis of
reproducing kernels gives a quadrature formula. See `blueprint/H_orthogonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ}

/-- The quadrature formula of an orthogonal basis of reproducing kernels. -/
theorem IsOrthogonalKernelBasis.integral_mul_eq (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {k : ℕ} {Λ : Set (Rn n)}
    (hΛ : IsOrthogonalKernelBasis k (ballMeasure n a) (K k) Λ) :
    ∃ S : Finset (Rn n), (S : Set (Rn n)) = Λ ∧ ∀ p ∈ polySpace n k, ∀ q ∈ polySpace n k,
      ∫ x, p x * q x ∂ballMeasure n a = ∑ b ∈ S, p b * q b / K k b b := by
  sorry

/-- An orthogonal basis of reproducing kernels has points in the balls `B(x₀, A / k)`. -/
theorem exists_mem_ball_of_isOrthogonalKernelBasis (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∀ Λ : Set (Rn n),
      IsOrthogonalKernelBasis k (ballMeasure n a) (K k) Λ → 4 * A ≤ k →
        ∀ x₀ : Rn n, ‖x₀‖ ≤ 1 / 4 → ∃ b ∈ Λ, dist b x₀ < A / k := by
  sorry

/-- **The Remark after Theorem 2.** For degrees `κ j → ∞`, sets of points whose reproducing kernels
are pairwise orthogonal cannot have more and more points in the balls `B(0, M / κ j)`. -/
theorem not_forall_exists_le_ncard (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    {Λ : ℕ → Set (Rn n)} (hΛ : ∀ j, (Λ j).Pairwise fun b c ↦
      ∫ x, K (κ j) b x * K (κ j) c x ∂ballMeasure n a = 0) :
    ¬ ∀ N : ℕ, ∃ M : ℝ, ∀ᶠ j in atTop, ∃ S : Finset (Rn n), N ≤ S.card ∧
      (S : Set (Rn n)) ⊆ Λ j ∩ ball 0 (M / κ j) := by
  sorry

/-- **Theorem 2.** -/
theorem exists_forall_not_isOrthogonalKernelBasis (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ¬ ∃ Λ : Set (Rn n),
      IsOrthogonalKernelBasis k (ballMeasure n a) (K k) Λ := by
  sorry

end PolyInterp
