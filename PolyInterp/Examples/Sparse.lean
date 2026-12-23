/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Density.Ball

/-!
# Sparse sequences are interpolating, and a counterexample

A sequence with separation at least `A / k`, for a large constant `A`, is interpolating. Thus
the Remark after Theorem 8 is not correct for interpolating sequences and arbitrary open sets:
there is an open set `U` of small measure that contains all the points of an interpolating
sequence of positive density. See `blueprint/I_examples.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ}

/-- The sequences with large separation are interpolating. -/
theorem exists_isInterpolating_of_separated (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ A : ℝ, 0 < A ∧ ∀ Λ : ℕ → Finset (Rn n), (∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1) →
      (∀ k : ℕ, 1 ≤ k → (Λ k : Set (Rn n)).Pairwise fun b c ↦ A / k ≤ ballDist b c) →
        IsInterpolating (ballMeasure n a) K Λ := by
  sorry

/-- **The Remark after Theorem 8 fails for interpolating sequences and open sets.** -/
theorem exists_isOpen_lt_limsup (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ (Λ : ℕ → Finset (Rn n)) (U : Set (Rn n)), (∀ k, (Λ k : Set (Rn n)) ⊆ ball 0 1) ∧
      IsInterpolating (ballMeasure n a) K Λ ∧ IsOpen U ∧ U ⊆ ball 0 1 ∧
        ballEquilibrium n U <
          limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ U).ncard : ℝ≥0∞) / dimPoly n k) atTop := by
  sorry

end PolyInterp
