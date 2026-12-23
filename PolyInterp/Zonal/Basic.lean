/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Defs
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
public import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# Normalized Gegenbauer polynomials

The Jacobi polynomials `P_j^{(α, α)}`, `α ≥ -1/2`, divided by their value at `1`; they are the
Gegenbauer polynomials `C_j^λ` with `λ = α + 1/2 ≥ 0`, and the Chebyshev polynomials for `λ = 0`.
The numbers `zonalDim α j` are the inverses of the squares of their norms for the normalized weight
`(1 - t²)^α`; on the sphere they are the dimensions of the spaces of spherical harmonics. The sums
`∑ b_j m_j R_j` are the one-variable functions from which the kernels of the ball are made
(Theorem A of the paper). See `blueprint/B_zonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

open Polynomial

/-- The Jacobi polynomial `P_j^{(α, α)}` divided by its value at `1`. -/
def zonal (α : ℝ) (j : ℕ) : ℝ[X] := C ((jacobi α α j).eval 1)⁻¹ * jacobi α α j

/-- The total mass of the weight `(1 - t²)^α` divided by the integral of `R_j²`. -/
def zonalDim (α : ℝ) (j : ℕ) : ℝ :=
  (jacobiMeasure α α).real univ / ∫ t, (zonal α j).eval t ^ 2 ∂jacobiMeasure α α

/-- The polynomial `∑_{j ≤ N} b_j m_j R_j`. -/
def zonalSum (α : ℝ) (b : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (N + 1), C (b j * zonalDim α j) * zonal α j

variable {α : ℝ}

/-- The degree of `R_j` is at most `j`. -/
theorem natDegree_zonal_le (α : ℝ) (j : ℕ) : (zonal α j).natDegree ≤ j := by
  sorry

/-- `R_j(1) = 1`. -/
theorem eval_one_zonal (hα : -1 / 2 ≤ α) (j : ℕ) : (zonal α j).eval 1 = 1 := by
  sorry

/-- `R_0 = 1`. -/
theorem zonal_zero (hα : -1 / 2 ≤ α) : zonal α 0 = 1 := by
  sorry

/-- `R_1 = t`. -/
theorem zonal_one (hα : -1 / 2 ≤ α) : zonal α 1 = X := by
  sorry

/-- `R_j(-t) = (-1)^j R_j(t)`. -/
theorem eval_neg_zonal (α : ℝ) (j : ℕ) (t : ℝ) :
    (zonal α j).eval (-t) = (-1) ^ j * (zonal α j).eval t := by
  sorry

/-- The three-term recurrence. -/
theorem zonal_recurrence (hα : -1 / 2 ≤ α) (j : ℕ) :
    C (2 * (j : ℝ) + 2 * α + 3) * X * zonal α (j + 1) =
      C ((j : ℝ) + 2 * α + 2) * zonal α (j + 2) + C ((j : ℝ) + 1) * zonal α j := by
  sorry

/-- The derivative of `R_{j+1}` is a multiple of the polynomial of degree `j` with parameter
`α + 1`. -/
theorem derivative_zonal (hα : -1 / 2 ≤ α) (j : ℕ) :
    derivative (zonal α (j + 1)) =
      C (((j : ℝ) + 1) * (j + 2 * α + 2) / (2 * α + 2)) * zonal (α + 1) j := by
  sorry

/-- `|R_j| ≤ 1` on `[-1, 1]`. -/
theorem abs_eval_zonal_le_one (hα : -1 / 2 ≤ α) (j : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(zonal α j).eval t| ≤ 1 := by
  sorry

/-- `m_0 = 1`. -/
theorem zonalDim_zero (hα : -1 / 2 ≤ α) : zonalDim α 0 = 1 := by
  sorry

/-- `m_1 = 2 α + 3`. -/
theorem zonalDim_one (hα : -1 / 2 ≤ α) : zonalDim α 1 = 2 * α + 3 := by
  sorry

/-- The quotient of two consecutive numbers `m_j`. -/
theorem zonalDim_succ (hα : -1 / 2 ≤ α) (j : ℕ) :
    zonalDim α (j + 2) * (((j : ℝ) + 2) * (j + α + 3 / 2)) =
      zonalDim α (j + 1) * ((j + α + 5 / 2) * (j + 2 * α + 2)) := by
  sorry

/-- The numbers `m_j` are positive. -/
theorem zonalDim_pos (hα : -1 / 2 ≤ α) (j : ℕ) : 0 < zonalDim α j := by
  sorry

/-- The number `m_j` is comparable to `(j + 1)^{2α + 1}`. -/
theorem exists_zonalDim_bounds (hα : -1 / 2 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, C⁻¹ * ((j : ℝ) + 1) ^ (2 * α + 1) ≤ zonalDim α j ∧
      zonalDim α j ≤ C * ((j : ℝ) + 1) ^ (2 * α + 1) := by
  sorry

/-- The derivative of a sum `∑ b_j m_j R_j` is `(2α + 3) ∑ b_{j+1} m'_j R'_j`, where `m'_j` and
`R'_j` have the parameter `α + 1`. -/
theorem derivative_zonalSum (hα : -1 / 2 ≤ α) (b : ℕ → ℝ) (N : ℕ) :
    derivative (zonalSum α b (N + 1)) =
      C (2 * α + 3) * zonalSum (α + 1) (fun j ↦ b (j + 1)) N := by
  sorry

/-- The degree of the sum. -/
theorem natDegree_zonalSum_le (α : ℝ) (b : ℕ → ℝ) (N : ℕ) : (zonalSum α b N).natDegree ≤ N := by
  sorry

/-- The reproducing property at the point `1`: if `b_j = 1` for `j ≤ k`, then the integral of
`∑ b_j m_j R_j` against a polynomial `q` of degree at most `k` is `q(1)`, for the normalized
weight. -/
theorem integral_zonalSum_mul (hα : -1 / 2 ≤ α) {b : ℕ → ℝ} {k N : ℕ} (hkN : k ≤ N)
    (hb : ∀ j ≤ k, b j = 1) {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    ∫ t, (zonalSum α b N).eval t * q.eval t ∂jacobiMeasure α α =
      (jacobiMeasure α α).real univ * q.eval 1 := by
  sorry

/-- The square of the norm of the sum. -/
theorem integral_zonalSum_sq (hα : -1 / 2 ≤ α) (b : ℕ → ℝ) (N : ℕ) :
    ∫ t, (zonalSum α b N).eval t ^ 2 ∂jacobiMeasure α α =
      (jacobiMeasure α α).real univ * ∑ j ∈ Finset.range (N + 1), b j ^ 2 * zonalDim α j := by
  sorry

end PolyInterp
