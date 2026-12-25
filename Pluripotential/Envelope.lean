/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Hessian

/-!
# Polynomial envelopes

The envelope `polyEnvelope S φ` for a compact set `S`, and for `S = ℂⁿ` and a good weight.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

/-- A polynomial of degree at most `d` which is at most `M` on the unit circle. -/
theorem norm_eval_le_of_norm_le_circle {q : Polynomial ℂ} {d : ℕ} (hd : q.natDegree ≤ d) {M : ℝ}
    (hM : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖q.eval ζ‖ ≤ M) (ζ : ℂ) : ‖q.eval ζ‖ ≤ M * max 1 ‖ζ‖ ^ d := by
  sorry

/-- The competitors have logarithmic growth, with the constant given by a bound on a ball. -/
theorem sq_norm_polyEval_le {p : MvPolynomial (Fin n) ℂ} {m : ℕ} (hp : p.totalDegree ≤ m) {a : Cn n}
    {r B : ℝ} (hr : 0 < r) (h : ∀ z ∈ closedBall a r, ‖polyEval p z‖ ^ 2 ≤ Real.exp (m * B))
    (z : Cn n) :
    ‖polyEval p z‖ ^ 2 ≤ Real.exp (m * (B + 2 * Real.log (max 1 (‖z - a‖ / r)))) := by
  sorry

/-- The uniform bound of the competitors that makes the envelope finite. -/
@[expose] def HasGrowthBound (S : Set (Cn n)) (φ : Cn n → ℝ) : Prop :=
  ∃ C : ℝ, ∀ m p, IsCompetitor S φ m p → ∀ z, ‖polyEval p z‖ ^ 2 ≤ Real.exp (m * (logWeight z + C))

theorem IsCompetitor.sq_norm_le_exp {S : Set (Cn n)} {φ : Cn n → ℝ} (h : HasGrowthBound S φ)
    {m : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : IsCompetitor S φ m p) (z : Cn n) :
    ‖polyEval p z‖ ^ 2 ≤ Real.exp (m * polyEnvelope S φ z) := by
  sorry

/-- To bound the envelope it is enough to bound the competitors. -/
theorem polyEnvelope_le {S : Set (Cn n)} {φ : Cn n → ℝ} (hφ : BddBelow (φ '' S)) {z : Cn n} {B : ℝ}
    (h : ∀ m p, IsCompetitor S φ m p → ‖polyEval p z‖ ^ 2 ≤ Real.exp (m * B)) :
    polyEnvelope S φ z ≤ B := by
  sorry

theorem polyEnvelope_le_of_mem {S : Set (Cn n)} {φ : Cn n → ℝ} (hφ : BddBelow (φ '' S)) {z : Cn n}
    (hz : z ∈ S) : polyEnvelope S φ z ≤ φ z := by
  sorry

theorem le_polyEnvelope {S : Set (Cn n)} {φ : Cn n → ℝ} (h : HasGrowthBound S φ) {b : ℝ}
    (hb : ∀ w ∈ S, b ≤ φ w) (z : Cn n) : b ≤ polyEnvelope S φ z := by
  sorry

theorem HasGrowthBound.hasLogGrowth {S : Set (Cn n)} {φ : Cn n → ℝ} (h : HasGrowthBound S φ)
    (hφ : BddBelow (φ '' S)) : HasLogGrowth (polyEnvelope S φ) := by
  sorry

/-- An inequality between polynomial bounds: if `|p|² ≤ e^{mφ}` on `S`, up to a constant that does
not depend on `m`, then `|p|² ≤ M e^{m P}`. -/
theorem sq_norm_le_mul_exp_polyEnvelope {S : Set (Cn n)} {φ : Cn n → ℝ} (h : HasGrowthBound S φ)
    {m : ℕ} (hm : 1 ≤ m) {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ m) {M : ℝ}
    (hM : 0 ≤ M)
    (hS : ∀ w ∈ S, ‖polyEval p w‖ ^ 2 ≤ M * Real.exp (m * φ w)) (z : Cn n) :
    ‖polyEval p z‖ ^ 2 ≤ M * Real.exp (m * polyEnvelope S φ z) := by
  sorry

theorem isSubmean_polyEnvelope {S : Set (Cn n)} {φ : Cn n → ℝ} (h : HasGrowthBound S φ)
    (hφ : BddBelow (φ '' S)) (hc : Continuous (polyEnvelope S φ)) :
    IsSubmean (polyEnvelope S φ) := by
  sorry

/-- For a compact set, a continuous envelope is uniformly continuous. -/
theorem uniformContinuous_polyEnvelope {S : Set (Cn n)} (hS : IsCompact S) {φ : Cn n → ℝ}
    (hφ : ContinuousOn φ S) (h : HasGrowthBound S φ) (hc : Continuous (polyEnvelope S φ)) :
    UniformContinuous (polyEnvelope S φ) := by
  sorry

/-! ### Good weights -/

variable {φ : Cn n → ℝ} {C : ℝ}

theorem IsGoodWeight.bddBelow (hφ : IsGoodWeight φ C) : BddBelow (φ '' univ) := by
  sorry

theorem IsGoodWeight.hasGrowthBound (hφ : IsGoodWeight φ C) : HasGrowthBound univ φ := by
  sorry

theorem IsGoodWeight.uniformContinuous_polyEnvelope (hφ : IsGoodWeight φ C) :
    UniformContinuous (polyEnvelope univ φ) := by
  sorry

/-- The envelope inherits the bound of the second differences, because `ℂⁿ` has translations. -/
theorem IsGoodWeight.sndDiffLE_polyEnvelope (hφ : IsGoodWeight φ C) :
    SndDiffLE (polyEnvelope univ φ) C := by
  sorry

/-- `φ - Pφ ≥ log (1 + ‖z‖²) - A`. -/
theorem IsGoodWeight.exists_logWeight_sub_le (hφ : IsGoodWeight φ C) :
    ∃ A : ℝ, ∀ z, logWeight z - A ≤ φ z - polyEnvelope univ φ z := by
  sorry

end Pluripotential
