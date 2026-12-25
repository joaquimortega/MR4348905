/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Envelope

/-!
# The extremal function of a convex body of `ℝⁿ`

The envelope of the weight `0` on a compact convex set of `ℝⁿ ⊆ ℂⁿ` with interior points is
continuous.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

/-- Bernstein–Walsh inequality on a segment, near the segment and outside: if `|q| ≤ M` on
`[-r, r]` and `deg q ≤ d`, then `|q ζ| ≤ M e^{d |ζ| / r}`. -/
theorem norm_eval_le_exp {q : Polynomial ℂ} {d : ℕ} (hd : q.natDegree ≤ d) {r M : ℝ} (hr : 0 < r)
    (hM : ∀ t : ℝ, |t| ≤ r → ‖q.eval (t : ℂ)‖ ≤ M) (ζ : ℂ) :
    ‖q.eval ζ‖ ≤ M * Real.exp (d * (‖ζ‖ / r)) := by
  sorry

/-- Extrapolation from `[τ, 1]` to `0`. -/
theorem norm_eval_zero_le {q : Polynomial ℂ} {d : ℕ} (hd : q.natDegree ≤ d) {τ M : ℝ}
    (hτ : 0 < τ) (hτ1 : τ < 1) (hM : ∀ t ∈ Icc τ 1, ‖q.eval (t : ℂ)‖ ≤ M) :
    ‖q.eval 0‖ ≤ M * ((1 + √τ) / (1 - √τ)) ^ d := by
  sorry

variable {L : Set (Rn n)}

theorem hasGrowthBound_of_interior (hL : (interior L).Nonempty) :
    HasGrowthBound (toCn '' L) fun _ ↦ 0 := by
  sorry

/-- The extremal function of a convex body is continuous. -/
theorem continuous_polyEnvelope_convex (hc : Convex ℝ L) (hL : IsCompact L)
    (hi : (interior L).Nonempty) : Continuous (polyEnvelope (toCn '' L) fun _ ↦ 0) := by
  sorry

end Pluripotential
