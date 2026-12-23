/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Domain.Geometry
public import PolyInterp.Ball.Volume

/-!
# Volumes of the anisotropic balls of a convex domain

The ball of radius `r` of the anisotropic distance has volume comparable to
`rⁿ (√d(x, ∂Ω) + r)` (Section 2.2 of the paper): it is comparable to a box of size `r` in the
tangent directions and `r (√d(x, ∂Ω) + r)` in the normal direction. See `blueprint/E_domain.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)}

/-- The size `kⁿ / (√d(x, ∂Ω) + 1 / k)` of the reproducing kernel on the diagonal. -/
def domainSize (Ω : Set (Rn n)) (k : ℕ) (x : Rn n) : ℝ :=
  (k : ℝ) ^ n / (√(bdDist Ω x) + 1 / k)

/-- The size is positive. -/
theorem domainSize_pos (Ω : Set (Rn n)) {k : ℕ} (hk : 1 ≤ k) (x : Rn n) :
    0 < domainSize Ω k x := by
  sorry

/-- The volume of the anisotropic balls. -/
theorem IsSmoothConvexDomain.exists_volume_distBall_bounds (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ 1 →
      C⁻¹ * (r ^ n * (√(bdDist Ω x) + r)) ≤ volume.real (distBall (modelDist Ω) Ω x r) ∧
        volume.real (distBall (modelDist Ω) Ω x r) ≤ C * (r ^ n * (√(bdDist Ω x) + r)) := by
  sorry

/-- A smooth convex domain with Lebesgue measure is a localized space. -/
theorem IsSmoothConvexDomain.isLocalized (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    IsLocalized Ω (modelDist Ω) (volume.restrict Ω) (domainSize Ω) := by
  sorry

end PolyInterp
