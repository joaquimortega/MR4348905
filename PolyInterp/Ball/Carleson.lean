/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Volume

/-!
# Separation and Carleson measures in the ball

The version of Theorem 5 for the measures `μ_a` (the observation after its proof), and Theorem 7.
See `blueprint/C_ball.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ}

/-- **Separation** in the ball with the measure `μ_a`. -/
theorem IsRieszFischer.exists_separated_ball (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {Λ : ℕ → Finset (Rn n)}
    (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1) (hΛ : IsRieszFischer (ballMeasure n a) K Λ) :
    ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → (Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / k ≤ ballDist x y := by
  sorry

/-- **Theorem 7.** The measures `ν k` are Carleson measures for `(P_k, μ_a)` if and only if
`ν_k(B(x, 1 / k)) ≤ C μ_a(B(x, 1 / k))`. -/
theorem isCarleson_ball_iff (hn : 1 ≤ n) (ha : 0 ≤ a) (ν : ℕ → Measure (Rn n)) :
    IsCarleson (closedBall 0 1) (ballMeasure n a) ν ↔
      ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
        ν k (distBall ballDist (closedBall 0 1) x (1 / k)) ≤
          C * ballMeasure n a (distBall ballDist (closedBall 0 1) x (1 / k)) := by
  sorry

/-- The Bessel inequality in degree `k + 1` for a separated sequence, used in the proof of the
density theorem. -/
theorem exists_sum_le_succ_ball (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    {Λ : ℕ → Finset (Rn n)} (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1)
    (hΛ : ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / k ≤ ballDist x y) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n (k + 1),
      ∑ b ∈ Λ k, p b ^ 2 / K k b b ≤ C * ∫ x, p x ^ 2 ∂ballMeasure n a := by
  sorry

end PolyInterp
