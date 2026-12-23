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
the sphere of `ℝⁿ⁺¹` over `x` and `y`. The metric properties are those of the angle between the
lifted points `(x, √(1 - |x|²))`. It dominates the Euclidean distance, and the two are equivalent in
the balls of radius `r < 1`. See `blueprint/C_ball.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ}

/-- The point of the unit sphere of `ℝⁿ × ℝ` over the point `x` of the ball. -/
private def sphereLift (x : Rn n) : WithLp 2 (Rn n × ℝ) := WithLp.toLp 2 (x, height x)

/-- The scalar product of two lifted points. -/
private theorem inner_sphereLift (x y : Rn n) :
    ⟪sphereLift x, sphereLift y⟫ = ⟪x, y⟫ + height x * height y := by
  simp [sphereLift, WithLp.prod_inner_apply, mul_comm]

/-- The lift of a point of the ball has norm one. -/
private theorem norm_sphereLift {x : Rn n} (hx : x ∈ closedBall 0 1) : ‖sphereLift x‖ = 1 := by
  have h : ‖sphereLift x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_sphereLift, real_inner_self_eq_norm_sq, ← sq,
      height_sq hx]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The distance is the angle between the lifted points. -/
private theorem ballDist_eq_angle {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) :
    ballDist x y = InnerProductGeometry.angle (sphereLift x) (sphereLift y) := by
  rw [InnerProductGeometry.angle, inner_sphereLift, norm_sphereLift hx, norm_sphereLift hy,
    mul_one, div_one]
  rfl

/-- The square of the chord between two lifted points. -/
private theorem norm_sphereLift_sub_sq (x y : Rn n) :
    ‖sphereLift x - sphereLift y‖ ^ 2 = dist x y ^ 2 + (height x - height y) ^ 2 := by
  simp [sphereLift, WithLp.prod_norm_sq_eq_of_L2, dist_eq_norm, sq_abs]

/-- The distance is between `0` and `π`. -/
theorem ballDist_mem_Icc (x y : Rn n) : ballDist x y ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- The distance is symmetric. -/
theorem ballDist_comm (x y : Rn n) : ballDist x y = ballDist y x := by
  rw [ballDist, ballDist, real_inner_comm, mul_comm (√_)]

/-- The distance from a point of the ball to itself is zero. -/
theorem ballDist_self {x : Rn n} (hx : x ∈ closedBall 0 1) : ballDist x x = 0 := by
  rw [ballDist_eq_angle hx hx, InnerProductGeometry.angle_self]
  exact norm_ne_zero_iff.1 (by rw [norm_sphereLift hx]; exact one_ne_zero)

/-- The triangle inequality. -/
theorem ballDist_triangle {x y z : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1)
    (hz : z ∈ closedBall 0 1) : ballDist x z ≤ ballDist x y + ballDist y z := by
  rw [ballDist_eq_angle hx hz, ballDist_eq_angle hx hy, ballDist_eq_angle hy hz]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- The distance is continuous. -/
theorem continuous_ballDist : Continuous fun p : Rn n × Rn n ↦ ballDist p.1 p.2 := by
  unfold ballDist
  fun_prop

/-- The cosine of the distance. -/
theorem cos_ballDist {x y : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    Real.cos (ballDist x y) = ⟪x, y⟫ + height x * height y := by
  rw [ballDist_eq_angle hx hy, InnerProductGeometry.cos_angle, inner_sphereLift,
    norm_sphereLift hx, norm_sphereLift hy, mul_one, div_one]

/-- The chord: `2 (1 - cos ρ) = |x - y|² + (√(1 - |x|²) - √(1 - |y|²))²`. -/
theorem two_mul_one_sub_cos_ballDist {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) :
    2 * (1 - Real.cos (ballDist x y)) = dist x y ^ 2 + (height x - height y) ^ 2 := by
  rw [cos_ballDist hx hy, ← norm_sphereLift_sub_sq, norm_sub_sq_real, norm_sphereLift hx,
    norm_sphereLift hy, inner_sphereLift]
  ring

/-- The square of the chord is at most `ρ²` and at least `(2 ρ / π)²`. -/
theorem chord_bounds {x y : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    (2 / Real.pi * ballDist x y) ^ 2 ≤ dist x y ^ 2 + (height x - height y) ^ 2 ∧
      dist x y ^ 2 + (height x - height y) ^ 2 ≤ ballDist x y ^ 2 := by
  rw [← two_mul_one_sub_cos_ballDist hx hy]
  have h0 := (ballDist_mem_Icc x y).1
  have hπ := (ballDist_mem_Icc x y).2
  constructor
  · have h := Real.cos_le_one_sub_mul_cos_sq (x := ballDist x y)
      (by rwa [abs_of_nonneg h0])
    have e : (2 / Real.pi * ballDist x y) ^ 2 = 2 * (2 / Real.pi ^ 2 * ballDist x y ^ 2) := by
      ring
    rw [e]
    linarith
  · have h := Real.one_sub_sq_div_two_le_cos (x := ballDist x y)
    linarith

/-- The Euclidean distance is smaller than the anisotropic one. -/
theorem dist_le_ballDist {x y : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    dist x y ≤ ballDist x y := by
  have h := (chord_bounds hx hy).2
  refine (sq_le_sq₀ dist_nonneg (ballDist_mem_Icc x y).1).1 ?_
  linarith [sq_nonneg (height x - height y)]

/-- The heights are Lipschitz functions for the anisotropic distance. -/
theorem abs_height_sub_le {x y : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    |height x - height y| ≤ ballDist x y := by
  have h := (chord_bounds hx hy).2
  refine abs_le_of_sq_le_sq ?_ (ballDist_mem_Icc x y).1
  linarith [sq_nonneg (dist x y)]

/-- Inside the ball of radius `r < 1` the two distances are equivalent. -/
theorem ballDist_le_mul_dist {r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedBall (0 : Rn n) r, ∀ y ∈ closedBall (0 : Rn n) r,
      ballDist x y ≤ C * dist x y := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨1, one_pos, fun x hx ↦ by simp [closedBall_eq_empty.2 hr0] at hx⟩
  set c : ℝ := √(1 - r ^ 2)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  refine ⟨Real.pi / 2 * (1 + 1 / c), by positivity, fun x hx y hy ↦ ?_⟩
  have hx1 := closedBall_subset_closedBall hr.le hx
  have hy1 := closedBall_subset_closedBall hr.le hy
  rw [mem_closedBall_zero_iff] at hx hy
  have hge : ∀ z : Rn n, ‖z‖ ≤ r → c ≤ height z := fun z hz ↦
    Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z])
  -- the heights are Lipschitz inside the ball of radius `r`
  have hh : |height x - height y| ≤ dist x y / c := by
    rw [le_div_iff₀ hc0]
    have hs : (height x - height y) * (height x + height y) = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) := by
      linear_combination height_sq hx1 - height_sq hy1
    have habs : |‖y‖ - ‖x‖| ≤ dist x y := by
      rw [dist_comm, dist_eq_norm]; exact abs_norm_sub_norm_le y x
    have h2 : |height x - height y| * (2 * c) ≤ dist x y * 2 := by
      calc |height x - height y| * (2 * c)
          ≤ |height x - height y| * (height x + height y) := by
            gcongr; linarith [hge x hx, hge y hy]
        _ = |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) := by
            rw [← abs_of_nonneg (show 0 ≤ height x + height y by
              linarith [hge x hx, hge y hy]), ← abs_mul, hs, abs_mul,
              abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
        _ ≤ dist x y * 2 := by
            gcongr; linarith
    linarith
  have key : 2 / Real.pi * ballDist x y ≤ (1 + 1 / c) * dist x y := by
    refine (sq_le_sq₀ (mul_nonneg (by positivity) (ballDist_mem_Icc x y).1)
      (by positivity)).1 ((chord_bounds hx1 hy1).1.trans ?_)
    have h1 : (height x - height y) ^ 2 ≤ (dist x y / c) ^ 2 := by
      rw [← sq_abs]; gcongr
    have h2 : 0 ≤ dist x y * (dist x y / c) := by positivity
    have e : (1 + 1 / c) * dist x y = dist x y + dist x y / c := by ring
    rw [e]
    nlinarith
  calc ballDist x y = Real.pi / 2 * (2 / Real.pi * ballDist x y) := by
        field_simp
    _ ≤ Real.pi / 2 * ((1 + 1 / c) * dist x y) := by gcongr
    _ = _ := by ring

end PolyInterp
