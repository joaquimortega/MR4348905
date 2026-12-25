/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Hessian

/-!
# Smoothing, and functions with bounded second derivatives

Convolution of functions with the sub-mean value property, and the second order expansion almost
everywhere of such a function with second differences at most `C ‖h‖²`.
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
      (∀ i z, P z ≤ u i z) ∧ TendstoUniformly u P atTop := by
  sorry

/-- The second order expansion of `P` at `z`, with the Hermitian form `H` and the real part of the
complex quadratic form `B`. -/
@[expose] def HasExpansionAt (P : Cn n → ℝ) (H B : Matrix (Fin n) (Fin n) ℂ) (z : Cn n) : Prop :=
  (fun w : Cn n ↦ P (z + w) + P (z - w) - 2 * P z -
      2 * (∑ i, ∑ j, w i * starRingEnd ℂ (w j) * H i j).re - 2 * (∑ i, ∑ j, w i * w j * B i j).re)
    =o[𝓝 0] fun w ↦ ‖w‖ ^ 2

/-- **Regularity.** Let `P` be continuous with the sub-mean value property and second differences at
most `C ‖h‖²`. Then `P` is the uniform limit of smooth plurisubharmonic functions with bounded
complex Hessians, which converge almost everywhere to a positive semidefinite matrix `H z`; and `P`
has at almost every `z` a second order expansion with Hermitian part `H z`. The second differences
are also at least `-C ‖h‖²`. -/
theorem IsSubmean.exists_regularization {P : Cn n → ℝ} (hP : IsSubmean P) (hc : Continuous P)
    {C : ℝ} (hC : SndDiffLE P C) :
    (∀ z h, |P (z + h) + P (z - h) - 2 * P z| ≤ C * ‖h‖ ^ 2) ∧
    ∃ (u : ℕ → Cn n → ℝ) (H : Cn n → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, IsSmoothPsh (u i)) ∧ TendstoUniformly u P atTop ∧
      (∀ i z a b, ‖complexHessian (u i) z a b‖ ≤ C) ∧
      ∀ᵐ z, (H z).PosSemidef ∧ Tendsto (fun i ↦ complexHessian (u i) z) atTop (𝓝 (H z)) ∧
        ∃ B, HasExpansionAt P (H z) B z := by
  sorry

end Pluripotential
