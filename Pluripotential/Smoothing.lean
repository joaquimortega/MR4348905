/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Hessian

/-!
# Smoothing

Convolution of functions with the sub-mean value property on the circles of the complex lines.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

/-- **Smoothing.** A uniformly continuous function with the sub-mean value property is the uniform
limit of a decreasing sequence of smooth plurisubharmonic functions. -/
theorem IsSubmean.exists_antitone {P : Cn n → ℝ} (hP : IsSubmean P) (hc : UniformContinuous P) :
    ∃ u : ℕ → Cn n → ℝ, (∀ i, IsSmoothPsh (u i)) ∧ (∀ z, Antitone fun i ↦ u i z) ∧
      (∀ i z, P z ≤ u i z ∧ u i z ≤ P z + 1) ∧ TendstoUniformly u P atTop := by
  sorry

end Pluripotential
