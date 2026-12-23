/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Kernel
public import PolyInterp.Localized.Basic

/-!
# Volumes of the anisotropic balls and Lemma B

The estimate (3.8) of the paper (Dai and Xu, Lemma 11.3.6),
`μ_a(B(x, r)) ≃ rⁿ (√(1 - |x|²) + r)^{2a}`, and Lemma B (Petrushev and Xu). The volumes are deduced
from the estimates of the kernels. See `blueprint/C_ball.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ}

/-- **The estimate (3.8)** for the measure of the anisotropic balls. -/
theorem exists_ballMeasure_distBall_bounds (hn : 1 ≤ n) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedBall (0 : Rn n) 1, ∀ r : ℝ, 0 < r → r ≤ Real.pi →
      C⁻¹ * (r ^ n * (height x + r) ^ (2 * a)) ≤
          (ballMeasure n a).real (distBall ballDist (closedBall 0 1) x r) ∧
        (ballMeasure n a).real (distBall ballDist (closedBall 0 1) x r) ≤
          C * (r ^ n * (height x + r) ^ (2 * a)) := by
  sorry

/-- The unit ball with the measure `μ_a` is a localized space. -/
theorem isLocalized_ball (hn : 1 ≤ n) (ha : 0 ≤ a) :
    IsLocalized (closedBall 0 1) ballDist (ballMeasure n a) (ballSize n a) := by
  sorry

end PolyInterp
