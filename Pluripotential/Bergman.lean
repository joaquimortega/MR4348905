/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Envelope
public import Pluripotential.Regularity
public import Pluripotential.Mass
public import Pluripotential.Gram

/-!
# Bergman measures of the good weights

For a good weight `φ` on `ℂⁿ` the Bergman measures `N_k⁻¹ B_k dV` converge to the Monge–Ampère
measure of the envelope of `φ`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

variable {φ : Cn n → ℝ} {C : ℝ}

theorem IsGoodWeight.isAdmissible (hφ : IsGoodWeight φ C) {k : ℕ} (hk : n + 1 ≤ k) :
    IsAdmissible volume φ k := by
  sorry

/-- The local upper bound of the Bergman function, by the sub-mean value property of
`w ↦ p (z + w) p (z - w)` in a ball of radius `k ^ (-1/2)`. -/
theorem IsGoodWeight.exists_sq_norm_le (hφ : IsGoodWeight φ C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ, n + 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
      ∀ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
        C' * (k : ℝ) ^ n * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) := by
  sorry

/-- The Bergman function decays where the envelope is less than the weight. -/
theorem IsGoodWeight.exists_bergmanFun_le (hφ : IsGoodWeight φ C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ, n + 1 ≤ k → ∀ e, IsPolyONB volume φ k e →
      ∀ z, bergmanFun φ k e z ≤
        C' * (k : ℝ) ^ n * Real.exp (-(k * (φ z - polyEnvelope univ φ z))) := by
  sorry

/-- The Gaussian integral of a positive semidefinite Hermitian form on large balls: for every
`c < πⁿ / det H` (every `c` if `det H = 0`) the integral over a large ball is larger than `c`. -/
theorem exists_lt_integral_exp_neg {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosSemidef) {c : ℝ}
    (hc : c * H.det.re < Real.pi ^ n) :
    ∃ R > (0 : ℝ), c < ∫ w in ball (0 : Cn n) R,
      Real.exp (-(∑ i, ∑ j, w i * starRingEnd ℂ (w j) * H i j).re) := by
  sorry

/-- **The local upper bound** at a density point of the contact set where the envelope has a second
order expansion. -/
theorem IsGoodWeight.limsup_bergmanFun_le (hφ : IsGoodWeight φ C) {z : Cn n}
    {H B : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosSemidef)
    (hexp : HasExpansionAt (polyEnvelope univ φ) H B z)
    (hz : Tendsto (fun r : ℝ ↦ volume ({w | polyEnvelope univ φ w = φ w} ∩ closedBall z r) /
      volume (closedBall z r)) (𝓝[>] 0) (𝓝 1))
    {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ}
    (he : ∀ k, n + 1 ≤ k → IsPolyONB volume φ k (e k)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (Fintype.card (Idx n k) : ℝ)⁻¹ * bergmanFun φ k (e k) z ≤
        n.factorial / Real.pi ^ n * H.det.re + ε := by
  sorry

/-- **Convergence of the Bergman measures of a good weight.** -/
theorem IsGoodWeight.exists_tendsto_bergman (hφ : IsGoodWeight φ C) :
    ∃ u : ℕ → Cn n → ℝ, (∀ i, IsSmoothPsh (u i)) ∧ (∀ i, HasLogGrowth (u i)) ∧
      TendstoUniformly u (polyEnvelope univ φ) atTop ∧
      ∀ e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ,
        (∀ k, n + 1 ≤ k → IsPolyONB volume φ k (e k)) →
        ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f →
          ∃ L : ℝ, Tendsto (fun k : ℕ ↦ (Fintype.card (Idx n k) : ℝ)⁻¹ *
              ∫ z, f z * bergmanFun φ k (e k) z) atTop (𝓝 L) ∧
            Tendsto (fun i ↦ ∫ z, f z * maDensity (u i) z) atTop (𝓝 L) := by
  sorry

end Pluripotential
