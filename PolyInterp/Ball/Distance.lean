/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Average

/-!
# The anisotropic distance of the ball

Section 2.2 of the paper for the unit ball: `ballDist x y` is the geodesic distance of the points of
the sphere over `x` and `y`. See `blueprint/C_ball.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ}

/-- The distance is between `0` and `π`. -/
theorem ballDist_mem_Icc (x y : Rn n) : ballDist x y ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- The distance is symmetric. -/
theorem ballDist_comm (x y : Rn n) : ballDist x y = ballDist y x := by
  sorry

/-- The distance from a point of the ball to itself is zero. -/
theorem ballDist_self {x : Rn n} (hx : x ∈ closedBall 0 1) : ballDist x x = 0 := by
  sorry

/-- The triangle inequality. -/
theorem ballDist_triangle {x y z : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1)
    (hz : z ∈ closedBall 0 1) : ballDist x z ≤ ballDist x y + ballDist y z := by
  sorry

/-- The distance is continuous. -/
theorem continuous_ballDist : Continuous fun p : Rn n × Rn n ↦ ballDist p.1 p.2 := by
  sorry

/-- The cosine of the distance. -/
theorem cos_ballDist {x y : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    Real.cos (ballDist x y) = ⟪x, y⟫ + height x * height y := by
  sorry

/-- The chord: `2 (1 - cos ρ) = |x - y|² + (√(1 - |x|²) - √(1 - |y|²))²`. -/
theorem two_mul_one_sub_cos_ballDist {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) :
    2 * (1 - Real.cos (ballDist x y)) = dist x y ^ 2 + (height x - height y) ^ 2 := by
  sorry

/-- The square of the chord is at most `ρ²` and at least `(2 ρ / π)²`. -/
theorem chord_bounds {x y : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    (2 / Real.pi * ballDist x y) ^ 2 ≤ dist x y ^ 2 + (height x - height y) ^ 2 ∧
      dist x y ^ 2 + (height x - height y) ^ 2 ≤ ballDist x y ^ 2 := by
  sorry

/-- The Euclidean distance is smaller than the anisotropic one. -/
theorem dist_le_ballDist {x y : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    dist x y ≤ ballDist x y := by
  sorry

/-- The heights are Lipschitz functions for the anisotropic distance. -/
theorem abs_height_sub_le {x y : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    |height x - height y| ≤ ballDist x y := by
  sorry

/-- Inside the ball of radius `r < 1` the two distances are equivalent. -/
theorem ballDist_le_mul_dist {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedBall (0 : Rn n) r, ∀ y ∈ closedBall (0 : Rn n) r,
      ballDist x y ≤ C * dist x y := by
  sorry

end PolyInterp
