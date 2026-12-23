/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Distance

/-!
# The geometry of a smooth convex domain

Interior tangent balls, supporting half-spaces and the anisotropic distance of a smooth bounded
convex domain (Section 2.2 of the paper). The first part is adapted from
`RealSampling/Convex/DomainGeometry.lean` of the project MR3805019. See `blueprint/E_domain.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)}

/-- A smooth convex domain is open. -/
theorem IsSmoothConvexDomain.isOpen (hΩ : IsSmoothConvexDomain Ω) : IsOpen Ω := by
  sorry

/-- For the points of the domain, the distance to the boundary is the distance to the complement. -/
theorem IsSmoothConvexDomain.bdDist_eq (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) {x : Rn n}
    (hx : x ∈ Ω) : bdDist Ω x = infDist x Ωᶜ := by
  sorry

/-- The distance from a point of the domain to the boundary is positive. -/
theorem IsSmoothConvexDomain.bdDist_pos (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) {x : Rn n}
    (hx : x ∈ Ω) : 0 < bdDist Ω x := by
  sorry

/-- The distance to the boundary is a Lipschitz function. -/
theorem abs_bdDist_sub_le (Ω : Set (Rn n)) (x y : Rn n) :
    |bdDist Ω x - bdDist Ω y| ≤ dist x y := by
  sorry

/-- The supporting half-space at a boundary point nearest to `x`. -/
theorem IsSmoothConvexDomain.exists_support (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) {x : Rn n}
    (hx : x ∈ Ω) : ∃ b ν : Rn n, ‖ν‖ = 1 ∧ b ∈ frontier Ω ∧ x = b - bdDist Ω x • ν ∧
      ∀ y ∈ Ω, bdDist Ω y ≤ ⟪b - y, ν⟫ := by
  sorry

/-- Lebesgue measure on a smooth convex domain is admissible. -/
theorem IsSmoothConvexDomain.isAdmissible (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    IsAdmissible (volume.restrict Ω) := by
  sorry

/-- The open unit ball is a smooth convex domain. -/
theorem isSmoothConvexDomain_ball (hn : 1 ≤ n) : IsSmoothConvexDomain (ball (0 : Rn n) 1) := by
  sorry

/-- The anisotropic distance of the ball of centre `p` and radius `r`. -/
def scaledDist (p : Rn n) (r : ℝ) (x y : Rn n) : ℝ := ballDist (r⁻¹ • (x - p)) (r⁻¹ • (y - p))

/-- The ball of centre `p` and radius `r` in `Ω` is adapted to the point `x`: the distance from `x`
to its boundary is `min (r, d(x, ∂Ω))`, and in this ball the distances from `x`
for the anisotropic distances of the ball and of `Ω` are comparable, with constant `C`. When `x` is
near `∂Ω` the ball is tangent to `∂Ω` at the point nearest to `x`; the point `x` is on the axis. -/
structure IsAdaptedBall (Ω : Set (Rn n)) (r C : ℝ) (x p : Rn n) : Prop where
  subset : ball p r ⊆ Ω
  sub_dist_eq : r - dist x p = min r (bdDist Ω x)
  modelDist_le : ∀ y ∈ ball p r, modelDist Ω x y ≤ C * scaledDist p r x y
  scaledDist_le : ∀ y ∈ ball p r, scaledDist p r x y ≤ C * modelDist Ω x y

/-- There are adapted balls of a fixed radius at all the points of the domain. -/
theorem IsSmoothConvexDomain.exists_isAdaptedBall (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x ∈ Ω, ∃ p, IsAdaptedBall Ω r C x p := by
  sorry

/-- Two points of the domain which are near each other are joined through a point that belongs to
adapted balls of both. (The adapted ball of one of them may not contain the other: this
is a gap in the proof of Theorem 5 in the paper.) -/
theorem IsSmoothConvexDomain.exists_mem_adaptedBall (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r C δ : ℝ, 0 < r ∧ 0 < C ∧ 0 < δ ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, modelDist Ω x y ≤ δ →
      ∃ p q z, IsAdaptedBall Ω r C x p ∧ IsAdaptedBall Ω r C y q ∧ z ∈ ball p r ∧ z ∈ ball q r ∧
        modelDist Ω x z ≤ C * modelDist Ω x y ∧ modelDist Ω y z ≤ C * modelDist Ω x y := by
  sorry

/-- A coordinate system in which `Ω` is in a fixed cube, tangent to `∂Ω` at a point nearest to `x`
(Figure 2 of the paper), and the first coordinate is the distance to the tangent hyperplane. The
distances from `x` to the faces of the cube orthogonal to the other axes are at least `1`. -/
theorem IsSmoothConvexDomain.exists_cube (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧ ∀ x ∈ Ω, ∃ (e : Rn n ≃ₗᵢ[ℝ] Rn n) (c : Rn n) (i₀ : Fin n),
      (∀ y ∈ Ω, ∀ i, e y i + c i ∈ Ioo (-L) L) ∧
      (∀ y ∈ Ω, bdDist Ω y ≤ L - (e y i₀ + c i₀) ∧
        |√(L - (e y i₀ + c i₀)) - √(bdDist Ω x)| ≤ C * modelDist Ω x y) ∧
      L - (e x i₀ + c i₀) = bdDist Ω x ∧ ∀ i ≠ i₀, |e x i + c i| ≤ L - 1 := by
  sorry

end PolyInterp
