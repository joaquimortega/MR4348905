/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Domain.Geometry

/-!
# The Riemannian distances of the paper

Section 2.2 of the paper constructs a Riemannian metric on `Ω`: near the boundary, the pullback of
the metric of a sphere that projects onto a tangent ball; in the core, the Euclidean metric; and a
partition of unity glues them. Here is the proof that its distance is an anisotropic distance
in the sense of `IsAnisotropicDist`. It is also proved that the distance `ρ` of the unit ball is
one. See `blueprint/F_riemannian.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)}

/-- Near the boundary the distance to the boundary is differentiable, with gradient of norm one. -/
theorem IsSmoothConvexDomain.exists_differentiableAt_bdDist (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ω, bdDist Ω x < r →
      DifferentiableAt ℝ (bdDist Ω) x ∧ ‖fderiv ℝ (bdDist Ω) x‖ = 1 := by
  sorry

/-- **The distances of Section 2.2 are anisotropic distances.** Here `r` is the radius of the
tangent balls, at most a constant `r₀` that depends on `Ω`, and `χ` is one near the boundary and
zero at distance at least `s < r` from it. -/
theorem IsSmoothConvexDomain.isAnisotropicDist_gluedDist (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r s t : ℝ, 0 < t → t ≤ s → s < r → r ≤ r₀ →
      ∀ χ : Rn n → ℝ, Continuous χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
        (∀ x ∈ Ω, bdDist Ω x ≤ t → χ x = 1) → (∀ x ∈ Ω, s ≤ bdDist Ω x → χ x = 0) →
          IsAnisotropicDist Ω (gluedDist Ω r χ) := by
  sorry

/-- The distance `ρ` of the unit ball is an anisotropic distance on the open ball. -/
theorem isAnisotropicDist_ballDist (hn : 1 ≤ n) :
    IsAnisotropicDist (ball (0 : Rn n) 1) ballDist := by
  sorry

end PolyInterp
