/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Envelope
public import Pluripotential.Mass
public import Pluripotential.Gram

/-!
# Bergman measures of the good weights

For a smooth plurisubharmonic weight `φ` of logarithmic growth on `ℂⁿ`, the Bergman measures
`N_k⁻¹ B_k dV` are compared with the Monge–Ampère measure of `φ`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

variable {φ : Cn n → ℝ} {ε L : ℝ}

theorem IsGoodWeight.isAdmissible (hφ : IsGoodWeight φ ε L) (hε : 0 < ε) {k : ℕ}
    (hk : (n + 1 : ℝ) ≤ k * ε) : IsAdmissible volume φ k := by
  sorry

/-- The local upper bound for the polynomials, uniform on the compact sets: the sub-mean value
property in a ball of radius `k ^ (-1/2)`. -/
theorem IsGoodWeight.exists_sq_norm_le (hφ : IsGoodWeight φ ε L) (hε : 0 < ε) {S : Set (Cn n)}
    (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (n + 1 : ℝ) ≤ k * ε → ∀ p : MvPolynomial (Fin n) ℂ,
      p.totalDegree ≤ k → ∀ z ∈ S, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
        C * (k : ℝ) ^ n * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) := by
  sorry

/-- An integrable majorant of the normalized Bergman functions, also after multiplication by a
function of logarithmic growth. -/
theorem IsGoodWeight.exists_majorant (hφ : IsGoodWeight φ ε L) (hε : 0 < ε) :
    ∃ G : Cn n → ℝ, Integrable G ∧ Integrable (fun z ↦ logWeight z * G z) ∧
      ∀ᶠ k : ℕ in atTop, ∀ e, IsPolyONB volume φ k e →
        ∀ z, (Fintype.card (Idx n k) : ℝ)⁻¹ * bergmanFun φ k e z ≤ G z := by
  sorry

/-- The Gaussian integral of a positive definite Hermitian form. -/
theorem integral_exp_neg_hermitian {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) :
    ∫ w : Cn n, Real.exp (-(∑ i, ∑ j, w i * starRingEnd ℂ (w j) * H i j).re) =
      Real.pi ^ n / H.det.re := by
  sorry

/-- **The local upper bound** (Berman): at every point the normalized Bergman functions are
asymptotically at most the Monge–Ampère density of the weight. -/
theorem IsGoodWeight.eventually_bergmanFun_le (hφ : IsGoodWeight φ ε L) (hε : 0 < ε) (z : Cn n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ e, IsPolyONB volume φ k e →
      (Fintype.card (Idx n k) : ℝ)⁻¹ * bergmanFun φ k e z ≤ maDensity φ z + δ := by
  sorry

/-- **The Bergman measures of a good weight**: a lower bound with the error `F (Lⁿ - 1)`, because
the mass of the Monge–Ampère measure is at most `Lⁿ`. -/
theorem IsGoodWeight.eventually_le_integral_bergman (hφ : IsGoodWeight φ ε L) (hε : 0 < ε)
    (hL : 0 ≤ L) {f : Cn n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) {F : ℝ}
    (h0 : ∀ z, 0 ≤ f z) (hF : ∀ z, f z ≤ F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ e, IsPolyONB volume φ k e →
      ∫ z, f z * maDensity φ z - F * (L ^ n - 1) - δ ≤
        (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, f z * bergmanFun φ k e z := by
  sorry

end Pluripotential
