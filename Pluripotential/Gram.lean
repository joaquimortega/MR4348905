/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Defs

/-!
# Orthonormal bases, Bergman functions and Gram determinants

Linear algebra of the polynomials of degree at most `k` with a weighted scalar product.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

theorem card_idx (n k : ℕ) : Fintype.card (Idx n k) = (n + k).choose n := by
  sorry

theorem tendsto_pow_div_card_idx (n : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ n / Fintype.card (Idx n k)) atTop (𝓝 n.factorial) := by
  sorry

variable {ν : Measure (Cn n)} {φ : Cn n → ℝ} {k : ℕ}

theorem IsAdmissible.exists_isPolyONB (h : IsAdmissible ν φ k) : ∃ e, IsPolyONB ν φ k e := by
  sorry

theorem IsAdmissible.of_isPolyONB (h : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
    Integrable (fun z ↦ ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z))) ν)
    {e : Idx n k → MvPolynomial (Fin n) ℂ} (he : IsPolyONB ν φ k e) : IsAdmissible ν φ k := by
  sorry

variable {e : Idx n k → MvPolynomial (Fin n) ℂ}

theorem bergmanFun_nonneg (φ : Cn n → ℝ) (k : ℕ) (e : Idx n k → MvPolynomial (Fin n) ℂ)
    (z : Cn n) : 0 ≤ bergmanFun φ k e z := by
  sorry

theorem continuous_polyEval (p : MvPolynomial (Fin n) ℂ) : Continuous (polyEval p) := by
  sorry

theorem IsPolyONB.integral_bergmanFun (h : IsAdmissible ν φ k) (he : IsPolyONB ν φ k e) :
    Integrable (bergmanFun φ k e) ν ∧
      ∫ z, bergmanFun φ k e z ∂ν = Fintype.card (Idx n k) := by
  sorry

/-- The extremal property of the Bergman function: the lower bound. -/
theorem IsPolyONB.sq_norm_le (h : IsAdmissible ν φ k) (he : IsPolyONB ν φ k e)
    {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ k) (z : Cn n) :
    ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
      bergmanFun φ k e z * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂ν := by
  sorry

/-- The extremal property of the Bergman function: the upper bound. -/
theorem IsPolyONB.bergmanFun_le (h : IsAdmissible ν φ k) (he : IsPolyONB ν φ k e) {z : Cn n}
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
      ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ≤
        M * ∫ w, ‖polyEval p w‖ ^ 2 * Real.exp (-(k * φ w)) ∂ν) :
    bergmanFun φ k e z ≤ M := by
  sorry

theorem IsAdmissible.det_gram_pos (h : IsAdmissible ν φ k) : 0 < (gram ν φ k).det.re := by
  sorry

/-- **(G1)** Comparison of two norms. -/
theorem logGram_le_add {ν' : Measure (Cn n)} {φ' : Cn n → ℝ} (hk : 1 ≤ k)
    (h : IsAdmissible ν φ k) (h' : IsAdmissible ν' φ' k) {c : ℝ} (hc : 0 < c)
    (hle : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k →
      ∫ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)) ∂ν ≤
        c * ∫ z, ‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ' z)) ∂ν') :
    logGram ν' φ' k ≤ logGram ν φ k + (k : ℝ)⁻¹ * Real.log c := by
  sorry

/-- **(G2)** The change of the weight: concavity, without derivatives of determinants. -/
theorem logGram_sub_le {φ' : Cn n → ℝ} (hk : 1 ≤ k) (h : IsAdmissible ν φ k)
    (h' : IsAdmissible ν φ' k) (he : IsPolyONB ν φ k e)
    (hint : ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ k → Integrable (fun z ↦
      (φ' z - φ z) * (‖polyEval p z‖ ^ 2 * Real.exp (-(k * φ z)))) ν) :
    logGram ν φ' k - logGram ν φ k ≤
      (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, (φ' z - φ z) * bergmanFun φ k e z ∂ν := by
  sorry

end Pluripotential
