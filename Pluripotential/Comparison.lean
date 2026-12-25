/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Bergman
public import Pluripotential.Envelope
public import Pluripotential.Smoothing

/-!
# Comparison with the Bergman measures of good weights

A finite measure `μ` on a compact set `K ⊆ ℂⁿ` with a continuous weight `φ`, such that the envelope
of `φ` on `K` is continuous and the Bernstein–Markov property holds. The integrals of a smooth
plurisubharmonic function against the Bergman measures of `(μ, φ)` are bounded from below, by
comparison of the Gram determinants with those of the weights `v + ε log (1 + ‖z‖²) + t h`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

variable {K : Set (Cn n)} {φ : Cn n → ℝ}

/-- The Bernstein–Markov property of `(μ, φ)` on `K`. -/
@[expose] def HasBernsteinMarkov (μ : Measure (Cn n)) (K : Set (Cn n)) (φ : Cn n → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
    ∀ z ∈ K, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
      C * Real.exp (ε * k) * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂μ

/-- **The lower bound.** `h` is smooth, plurisubharmonic, of logarithmic growth, and at least `-M`;
`χ` is a cut-off; `u i` are smooth plurisubharmonic functions that converge to the envelope. -/
theorem exists_forall_le_integral_bergman {μ : Measure (Cn n)} [IsFiniteMeasure μ]
    (hK : IsCompact K) (hne : K.Nonempty) (hμ : μ Kᶜ = 0) (hφ : Continuous φ)
    (hgr : HasGrowthBound K φ) (hV : Continuous (polyEnvelope K φ))
    (hBM : HasBernsteinMarkov μ K φ) {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ}
    (he : ∀ k, 1 ≤ k → IsPolyONB μ φ k (e k)) {u : ℕ → Cn n → ℝ} (hu : ∀ i, IsSmoothPsh (u i))
    (hug : ∀ i, HasLogGrowth 1 (u i))
    (hlim : TendstoLocallyUniformly u (polyEnvelope K φ) atTop) {h : Cn n → ℝ}
    (hh : IsSmoothPsh h) {B : ℝ} (hB : 0 ≤ B) (hhB : HasLogGrowth B h) {M : ℝ}
    (hM : ∀ z, -M ≤ h z) {χ : Cn n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ i₀ : ℕ, ∀ k ≥ k₀, ∀ i ≥ i₀,
      ∫ z, χ z * (h z + M) * maDensity (u i) z - M - δ ≤
        (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, h z * bergmanFun φ k (e k) z ∂μ := by
  sorry

end Pluripotential
