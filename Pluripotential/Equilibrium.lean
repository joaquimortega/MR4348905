/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Comparison

/-!
# The limit is the equilibrium measure

A probability measure which is, up to a constant, the limit of the Monge–Ampère measures of the
decreasing sequences of smooth plurisubharmonic functions with limit the envelope, is the limit of
the Bergman measures.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

variable {K : Set (Cn n)} {φ : Cn n → ℝ}

/-- `μeq` is `c` times the Monge–Ampère measure of `V`, tested on the decreasing sequences of smooth
plurisubharmonic functions with limit `V` on `ℂⁿ`. -/
@[expose] def IsMongeAmpereLimit (V : Cn n → ℝ) (c : ℝ) (μeq : Measure (Cn n)) : Prop :=
  ∀ u : ℕ → Cn n → ℝ, (∀ i, IsSmoothPsh (u i)) → (∀ z, Antitone fun i ↦ u i z) →
    (∀ z, Tendsto (fun i ↦ u i z) atTop (𝓝 (V z))) →
    ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ c * ∫ z, f z * (complexHessian (u i) z).det.re) atTop (𝓝 (∫ z, f z ∂μeq))

/-- **Theorem of Berman, Boucksom and Witt Nyström** in `ℂⁿ`, for a compact set `K` with continuous
envelope: under the Bernstein–Markov property the Bergman measures `N_k⁻¹ B_k μ` converge weakly to
the equilibrium measure. -/
theorem tendsto_bergman {μ : Measure (Cn n)} [IsFiniteMeasure μ] (hK : IsCompact K)
    (hne : K.Nonempty) (hμ : μ Kᶜ = 0) (hφ : Continuous φ) (hgr : HasGrowthBound K φ)
    (hV : Continuous (polyEnvelope K φ)) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ} (he : ∀ k, 1 ≤ k → IsPolyONB μ φ k (e k))
    {μeq : Measure (Cn n)} [IsProbabilityMeasure μeq] {c : ℝ}
    (hμeq : IsMongeAmpereLimit (polyEnvelope K φ) c μeq) {f : Cn n → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Tendsto (fun k : ℕ ↦ (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, f z * bergmanFun φ k (e k) z ∂μ)
      atTop (𝓝 (∫ z, f z ∂μeq)) := by
  sorry

end Pluripotential
