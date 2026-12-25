/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Bergman

/-!
# The theorem for compact sets with continuous envelope

A finite measure `μ` on a compact set `K ⊆ ℂⁿ` with a continuous weight `φ`, such that the
envelope of `φ` on `K` is continuous and the Bernstein–Markov property holds. The Bergman measures
of `(μ, φ)` are compared with those of the good weights `φ_j (z) = inf_{a ∈ K} (φ a + j ‖z -
a‖²)`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

/-- The weight `φ_j (z) = inf_{a ∈ K} (φ a + j ‖z - a‖²)`. -/
@[expose] noncomputable def infConv (K : Set (Cn n)) (φ : Cn n → ℝ) (j : ℕ) (z : Cn n) : ℝ :=
  sInf ((fun a ↦ φ a + j * ‖z - a‖ ^ 2) '' K)

variable {K : Set (Cn n)} {φ : Cn n → ℝ}

theorem infConv_le (hK : IsCompact K) (hφ : ContinuousOn φ K) (j : ℕ) {z : Cn n} (hz : z ∈ K) :
    infConv K φ j z ≤ φ z := by
  sorry

/-- `φ_j + g` is a good weight, for `j ≥ 1` and `g` smooth with compact support. -/
theorem exists_isGoodWeight_infConv_add (hK : IsCompact K) (hne : K.Nonempty)
    (hφ : ContinuousOn φ K) {j : ℕ} (hj : 1 ≤ j) {g : Cn n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) : ∃ C, IsGoodWeight (fun z ↦ infConv K φ j z + g z) C := by
  sorry

/-- The envelopes of the weights `φ_j` converge uniformly to the envelope of `φ` on `K`. -/
theorem eventually_abs_polyEnvelope_infConv_sub_le (hK : IsCompact K) (hne : K.Nonempty)
    (hφ : ContinuousOn φ K) (hgr : HasGrowthBound K φ) (hV : Continuous (polyEnvelope K φ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, (∀ z, polyEnvelope K φ z - ε ≤ infConv K φ j z) ∧
      ∀ z, |polyEnvelope univ (infConv K φ j) z - polyEnvelope K φ z| ≤ ε := by
  sorry

/-- The Bernstein–Markov property of `(μ, φ)` on `K`. -/
@[expose] def HasBernsteinMarkov (μ : Measure (Cn n)) (K : Set (Cn n)) (φ : Cn n → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
    ∀ z ∈ K, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
      C * Real.exp (ε * k) * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂μ

/-- **The convergence of the Bergman measures**, for a compact set with continuous envelope. The
limit is expressed with any sequence of smooth plurisubharmonic functions that converges to the
envelope. -/
theorem exists_tendsto_bergman {μ : Measure (Cn n)} [IsFiniteMeasure μ] (hK : IsCompact K)
    (hne : K.Nonempty) (hμ : μ Kᶜ = 0) (hφ : Continuous φ) (hgr : HasGrowthBound K φ)
    (hV : Continuous (polyEnvelope K φ)) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ}
    (he : ∀ k, 1 ≤ k → IsPolyONB μ φ k (e k)) {u : ℕ → Cn n → ℝ} (hu : ∀ i, IsSmoothPsh (u i))
    (hug : ∀ i, HasLogGrowth (u i)) (hlim : TendstoLocallyUniformly u (polyEnvelope K φ) atTop)
    {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ L : ℝ, Tendsto (fun k : ℕ ↦ (Fintype.card (Idx n k) : ℝ)⁻¹ *
        ∫ z, f z * bergmanFun φ k (e k) z ∂μ) atTop (𝓝 L) ∧
      Tendsto (fun i ↦ ∫ z, f z * maDensity (u i) z) atTop (𝓝 L) := by
  sorry

end Pluripotential
