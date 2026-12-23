/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Density.Convex
public import PolyInterp.Ball.Asymptotics
public import PolyInterp.Ball.Carleson

/-!
# The density of sampling and interpolating sequences in the ball

Theorem 8 of the paper, and the Remark after it for the balls of the anisotropic distance. See
`blueprint/G_density.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ} {Λ : ℕ → Finset (Rn n)}

/-- **Theorem 8** for sampling sequences, in the weak form. -/
theorem IsSampling.liminfGE_ball (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    (hΛ : IsSampling (ballMeasure n a) K Λ) :
    LiminfGE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) (ballEquilibrium n) := by
  sorry

/-- **Theorem 8** for interpolating sequences, in the weak form. -/
theorem IsInterpolating.limsupLE_ball (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1)
    (hΛ : IsInterpolating (ballMeasure n a) K Λ) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) (ballEquilibrium n) := by
  sorry

/-- The equilibrium measure of the unit ball (Section 2.1 of the paper) is `ballEquilibrium n`. -/
theorem eq_ballEquilibrium (hn : 1 ≤ n) (hBBN : BermanBoucksomWittNystrom (ball (0 : Rn n) 1))
    {μeq : Measure (Rn n)} (hμeq : IsEquilibriumMeasure (closedBall 0 1) μeq) :
    μeq = ballEquilibrium n := by
  sorry

/-- The sets of Lebesgue measure zero have measure zero for the equilibrium measure. -/
theorem ballEquilibrium_absolutelyContinuous (n : ℕ) :
    ballEquilibrium n ≪ volume.restrict (closedBall 0 1) := by
  sorry

/-- The balls of the anisotropic distance are open in the closed unit ball: they are the
intersection with it of an open set. -/
theorem exists_isOpen_distBall_eq (x : Rn n) (r : ℝ) :
    ∃ U : Set (Rn n), IsOpen U ∧ distBall ballDist (closedBall 0 1) x r = closedBall 0 1 ∩ U := by
  sorry

/-- The boundary of a ball of the anisotropic distance has measure zero. -/
theorem volume_frontier_distBall (hn : 1 ≤ n) {x : Rn n} (hx : x ∈ closedBall 0 1) (r : ℝ) :
    volume (frontier (distBall ballDist (closedBall 0 1) x r)) = 0 := by
  sorry

end PolyInterp
