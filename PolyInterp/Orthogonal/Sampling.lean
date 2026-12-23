/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Volume

/-!
# Sampling sequences near the centre of the ball

Propositions 9 and 10 of the paper: a separated sampling sequence has points in every ball
`B(x₀, A / k)`, `|x₀| < 1/4`, and about `Mⁿ` points in `B(0, M / k)`. See
`blueprint/H_orthogonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ}

/-- **Proposition 9.** The number `A` depends only on `C`, `ε`, `n` and `a`. -/
theorem exists_mem_distBall_of_sampling (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset (Rn n), (Λ : Set (Rn n)) ⊆ closedBall 0 1 →
      (∀ p ∈ polySpace n k, ∫ x, p x ^ 2 ∂ballMeasure n a ≤ C * ∑ b ∈ Λ, p b ^ 2 / K k b b) →
        ((Λ : Set (Rn n)).Pairwise fun b c ↦ ε / k ≤ ballDist b c) →
          ∀ x₀ : Rn n, ‖x₀‖ < 1 / 4 → ∃ b ∈ Λ, ballDist x₀ b < A / k := by
  sorry

/-- **Proposition 10.** -/
theorem IsSampling.exists_ncard_bounds (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {Λ : ℕ → Finset (Rn n)}
    (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1) (hΛ : IsSampling (ballMeasure n a) K Λ)
    (hsep : ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (Λ k : Set (Rn n)).Pairwise fun b c ↦ ε / k ≤ ballDist b c) :
    ∃ C M₀ : ℝ, 0 < C ∧ 0 < M₀ ∧ ∀ M > M₀, ∀ k : ℕ, 4 * M ≤ k →
      C⁻¹ * M ^ n ≤ ((Λ k : Set (Rn n)) ∩ ball 0 (M / k)).ncard ∧
        (((Λ k : Set (Rn n)) ∩ ball 0 (M / k)).ncard : ℝ) ≤ C * M ^ n := by
  sorry

end PolyInterp
