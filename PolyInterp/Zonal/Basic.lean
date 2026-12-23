/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Defs
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
public import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

import TauCeti.RingTheory.Polynomial.Jacobi.Recurrence

/-!
# Normalized Gegenbauer polynomials

The Jacobi polynomials `P_j^{(α, α)}`, `α ≥ -1/2`, divided by their value at `1`; they are the
Gegenbauer polynomials `C_j^λ` with `λ = α + 1/2 ≥ 0`, and the Chebyshev polynomials for `λ = 0`.
The numbers `zonalDim α j` are the inverses of the squares of their norms for the normalized weight
`(1 - t²)^α`; on the sphere they are the dimensions of the spaces of spherical harmonics. The sums
`∑ b_j m_j R_j` are the one-variable functions from which the kernels of the ball are made
(Theorem A of the paper). See `blueprint/B_zonal.md`.

## Implementation notes

`R_j` is defined through `TauCeti`'s Jacobi polynomials, and every identity is obtained from the
identity for `P_j^{(α, α)}` and the recurrence of the values at `1`. In
`exists_zonalDim_bounds` the case `α > -1/2` uses `m_j = (2j + s) (s)_j / (s j!)`, `s = 2α + 1`,
so that `m_j / (j + 1)^s` has a positive limit by `Real.GammaSeq_tendsto_Gamma`; this covers
`j = 0` without a separate case. In `integral_zonalSum_mul` the polynomial `q` is expanded in the
`R_j` (`exists_eq_sum_zonal`).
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

/-- The value `(α + 1)_j / j!` of `P_j^{(α, α)}` at `1` is positive. -/
lemma eval_one_jacobi_pos (hα : -1 < α) (j : ℕ) : 0 < (jacobi α α j).eval 1 := by
  rw [eval_one_jacobi, ← eval_eq_smeval, Rat.smul_def]
  refine mul_pos ?_ (ascPochhammer_pos j _ (by linarith))
  exact_mod_cast (by positivity : (0 : ℚ) < 1 / j.factorial)

/-- The recurrence `P_{j+1}(1) (j + 1) = P_j(1) (α + 1 + j)` for the values at `1`. -/
lemma eval_one_jacobi_succ (α : ℝ) (j : ℕ) :
    (jacobi α α (j + 1)).eval 1 * (j + 1) = (jacobi α α j).eval 1 * (α + 1 + j) := by
  simp only [eval_one_jacobi, ← eval_eq_smeval, Rat.smul_def, ascPochhammer_succ_eval,
    Nat.factorial_succ]
  have h : (j.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- `P_j^{(α, α)} = P_j^{(α, α)}(1) R_j`. -/
private lemma jacobi_eq_C_mul_zonal (hα : -1 < α) (j : ℕ) :
    jacobi α α j = C ((jacobi α α j).eval 1) * zonal α j := by
  rw [zonal, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (eval_one_jacobi_pos hα j).ne', C_1, one_mul]

/-- The degree of `R_j` is at most `j`. -/
theorem natDegree_zonal_le (α : ℝ) (j : ℕ) : (zonal α j).natDegree ≤ j := by
  exact (natDegree_C_mul_le _ _).trans (natDegree_jacobi_le α α j)

/-- `R_j(1) = 1`. -/
theorem eval_one_zonal (hα : -1 / 2 ≤ α) (j : ℕ) : (zonal α j).eval 1 = 1 := by
  rw [zonal, eval_mul, eval_C,
    inv_mul_cancel₀ (eval_one_jacobi_pos (by linarith) j).ne']

/-- `R_0 = 1`. -/
theorem zonal_zero (α : ℝ) : zonal α 0 = 1 := by
  simp [zonal, jacobi_zero]

/-- `R_1 = t`. -/
theorem zonal_one (hα : -1 / 2 ≤ α) : zonal α 1 = X := by
  have h : jacobi α α 1 = C (α + 1) * X := by
    refine Polynomial.funext fun t ↦ ?_
    rw [jacobi_one]
    simp only [eval_add, eval_smul, eval_mul, eval_C, eval_sub, eval_X, eval_one, Rat.smul_def]
    push_cast
    ring
  have h1 : α + 1 ≠ 0 := by linarith
  rw [zonal, h, eval_mul, eval_C, eval_X, mul_one, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h1, C_1,
    one_mul]

/-- `R_j(-t) = (-1)^j R_j(t)`. -/
theorem eval_neg_zonal (α : ℝ) (j : ℕ) (t : ℝ) :
    (zonal α j).eval (-t) = (-1) ^ j * (zonal α j).eval t := by
  have h := congrArg (eval t) (jacobi_comp_neg_X α α j)
  rw [eval_comp, eval_neg, eval_X, eval_smul, smul_eq_mul] at h
  simp only [zonal, eval_mul, eval_C, h]
  ring

/-- The three-term recurrence. -/
theorem zonal_recurrence (hα : -1 / 2 ≤ α) (j : ℕ) :
    C (2 * (j : ℝ) + 2 * α + 3) * X * zonal α (j + 1) =
      C ((j : ℝ) + 2 * α + 2) * zonal α (j + 2) + C ((j : ℝ) + 1) * zonal α j := by
  have hα' : -1 < α := by linarith
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  refine Polynomial.funext fun t ↦ ?_
  have h := congrArg (eval t) (jacobi_succ_succ α α j)
  rw [jacobi_eq_C_mul_zonal hα' (j + 2), jacobi_eq_C_mul_zonal hα' (j + 1),
    jacobi_eq_C_mul_zonal hα' j] at h
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X] at h ⊢
  have h1 := eval_one_jacobi_succ α j
  have h2 := eval_one_jacobi_succ α (j + 1)
  rw [show j + 1 + 1 = j + 2 from rfl] at h2
  push_cast at h2
  set p₀ := (jacobi α α j).eval 1
  set p₁ := (jacobi α α (j + 1)).eval 1
  set p₂ := (jacobi α α (j + 2)).eval 1
  have hp₁ : 0 < p₁ := eval_one_jacobi_pos hα' (j + 1)
  have hne : (2 * (j : ℝ) + 2 * α + 2) * (2 * j + 2 * α + 4) * p₁ ≠ 0 :=
    (mul_pos (mul_pos (by linarith) (by linarith)) hp₁).ne'
  refine mul_left_cancel₀ hne ?_
  set r₀ := (zonal α j).eval t
  set r₁ := (zonal α (j + 1)).eval t
  set r₂ := (zonal α (j + 2)).eval t
  linear_combination (-1) * h +
    (2 * ((j : ℝ) + 2 * α + 2) * (2 * j + 2 * α + 2) * r₂) * h2 +
    (-(2 * (2 * (j : ℝ) + 2 * α + 4) * (j + 1 + α) * r₀ * 2)) / 2 * h1

/-- The derivative of `R_{j+1}` is a multiple of the polynomial of degree `j` with parameter
`α + 1`. -/
theorem derivative_zonal (hα : -1 / 2 ≤ α) (j : ℕ) :
    derivative (zonal α (j + 1)) =
      C (((j : ℝ) + 1) * (j + 2 * α + 2) / (2 * α + 2)) * zonal (α + 1) j := by
  have hα' : -1 < α := by linarith
  have h := derivative_jacobi α α j
  rw [jacobi_eq_C_mul_zonal hα' (j + 1),
    jacobi_eq_C_mul_zonal (show -1 < α + 1 by linarith) j, derivative_C_mul] at h
  have hp : (jacobi α α (j + 1)).eval 1 * (j + 1) =
      (α + 1) * (jacobi (α + 1) (α + 1) j).eval 1 := by
    simp only [eval_one_jacobi, ← eval_eq_smeval, Rat.smul_def, Nat.factorial_succ,
      ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_one]
    have h : (j.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hp₁ := eval_one_jacobi_pos hα' (j + 1)
  have : (2 * α + 2) ≠ 0 := by linarith
  refine Polynomial.funext fun t ↦ ?_
  have ht := congrArg (eval t) h
  simp only [eval_mul, eval_C, eval_smul, Rat.smul_def] at ht ⊢
  push_cast at ht
  refine mul_left_cancel₀ hp₁.ne' ?_
  have e : (jacobi α α (j + 1)).eval 1 *
      (((j : ℝ) + 1) * (j + 2 * α + 2) / (2 * α + 2) * (zonal (α + 1) j).eval t) =
      (jacobi α α (j + 1)).eval 1 * (j + 1) * (j + 2 * α + 2) / (2 * α + 2) *
        (zonal (α + 1) j).eval t := by ring
  have h1α : 1 + α ≠ 0 := by linarith
  rw [ht, e, hp, show 2 * α + 2 = 2 * (1 + α) by ring]
  field_simp
  ring

/-- The differential equation of the Gegenbauer polynomials. -/
private lemma zonal_ode (α : ℝ) (j : ℕ) (t : ℝ) :
    (1 - t ^ 2) * (derivative (derivative (zonal α j))).eval t -
      (2 * α + 2) * t * (derivative (zonal α j)).eval t +
      j * (j + 2 * α + 1) * (zonal α j).eval t = 0 := by
  have h := congrArg (eval t) (one_sub_X_sq_mul_derivative_derivative_jacobi α α j)
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_zero] at h
  simp only [zonal, derivative_C_mul, eval_mul, eval_C]
  linear_combination ((jacobi α α j).eval 1)⁻¹ * h

/-- The energy `f² + (1 - t²) f'² / N` of a solution of the differential equation is monotone on
`[0, 1]`, so `f² ≤ 1` there. -/
private lemma sq_eval_zonal_le_one (hα : -1 / 2 ≤ α) {j : ℕ} (hj : j ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (zonal α j).eval t ^ 2 ≤ 1 := by
  set f := zonal α j with hf
  set N : ℝ := j * (j + 2 * α + 1) with hN
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
  have hNpos : 0 < N := mul_pos (by linarith) (by linarith)
  set E : ℝ[X] := f ^ 2 + C N⁻¹ * ((1 - X ^ 2) * derivative f ^ 2) with hE
  have hE' : ∀ s : ℝ, (derivative E).eval s =
      N⁻¹ * ((4 * α + 2) * s * (derivative f).eval s ^ 2) := by
    intro s
    have hode := zonal_ode α j s
    rw [← hf, ← hN] at hode
    simp only [hE, derivative_add, derivative_sq, derivative_C, derivative_mul, zero_mul, eval_zero,
      derivative_sub, derivative_one, derivative_X, eval_add, eval_mul, eval_C, eval_sub, eval_one,
      eval_pow, eval_X, zero_sub, eval_neg]
    field_simp
    linear_combination (2 * (derivative f).eval s) * hode
  have hmono : MonotoneOn (fun s ↦ E.eval s) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) E.continuous.continuousOn
      (fun s _ ↦ (E.hasDerivAt s).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [hE']
    have : 0 ≤ (4 * α + 2) * s := mul_nonneg (by linarith) hs.1.le
    exact mul_nonneg (inv_nonneg.2 hNpos.le) (mul_nonneg this (sq_nonneg _))
  have h1 : E.eval 1 = 1 := by simp [hE, hf, eval_one_zonal hα]
  have hle : E.eval t ≤ E.eval 1 := hmono ht (right_mem_Icc.2 zero_le_one) ht.2
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  refine le_trans ?_ (hle.trans_eq h1)
  simp only [hE, eval_add, eval_pow, eval_mul, eval_C, eval_sub, eval_one, eval_X]
  exact le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.2 hNpos.le) (mul_nonneg ht2 (sq_nonneg _)))

/-- `|R_j| ≤ 1` on `[-1, 1]`. -/
theorem abs_eval_zonal_le_one (hα : -1 / 2 ≤ α) (j : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(zonal α j).eval t| ≤ 1 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [zonal_zero]
  rw [← sq_le_one_iff_abs_le_one]
  rcases le_total 0 t with h0 | h0
  · exact sq_eval_zonal_le_one hα hj ⟨h0, ht.2⟩
  have h := sq_eval_zonal_le_one hα hj (t := -t) ⟨by linarith, by linarith [ht.1]⟩
  rwa [eval_neg_zonal, mul_pow, ← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul] at h

/-- Polynomials are integrable for the weight `(1 - t²)^α`. -/
lemma integrable_eval_zonalMeasure (hα : -1 / 2 ≤ α) (q : ℝ[X]) :
    Integrable (fun t ↦ q.eval t) (jacobiMeasure α α) :=
  integrable_eval_jacobiMeasure (by linarith) (by linarith) q

/-- The polynomials `R_j` are orthogonal. -/
lemma integral_zonal_mul_of_ne (hα : -1 / 2 ≤ α) {i j : ℕ} (h : i ≠ j) :
    ∫ t, (zonal α i).eval t * (zonal α j).eval t ∂jacobiMeasure α α = 0 := by
  have hα' : -1 < α := by linarith
  have e (t : ℝ) : (zonal α i).eval t * (zonal α j).eval t =
      ((jacobi α α i).eval 1)⁻¹ * ((jacobi α α j).eval 1)⁻¹ *
        ((jacobi α α i).eval t * (jacobi α α j).eval t) := by
    simp only [zonal, eval_mul, eval_C]
    ring
  simp only [e]
  rw [integral_const_mul, integral_jacobi_mul_jacobi_jacobiMeasure hα' hα', ite_eq_right h,
    mul_zero]

/-- The square of the norm of `R_j` is positive. -/
lemma integral_zonal_sq_pos (hα : -1 / 2 ≤ α) (j : ℕ) :
    0 < ∫ t, (zonal α j).eval t ^ 2 ∂jacobiMeasure α α := by
  have hα' : -1 < α := by linarith
  simp only [zonal, eval_mul, eval_C, mul_pow, sq ((jacobi α α j).eval _)]
  rw [integral_const_mul, integral_jacobi_mul_jacobi_jacobiMeasure hα' hα', ite_eq_left rfl]
  exact mul_pos (pow_pos (inv_pos.2 (eval_one_jacobi_pos hα' j)) 2)
    (jacobiNormSq_pos hα' hα' j)

/-- The total mass of a Jacobi measure with parameters larger than `-1` is positive. -/
theorem jacobiMeasure_real_univ_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    0 < (jacobiMeasure α β).real univ := by
  rw [jacobiMeasure_real_univ hα hβ]
  exact mul_pos (by positivity) (ProbabilityTheory.beta_pos (by linarith) (by linarith))

/-- `m_j` times the square of the norm of `R_j` is the total mass of the weight. -/
private lemma zonalDim_mul_integral_sq (hα : -1 / 2 ≤ α) (j : ℕ) :
    zonalDim α j * ∫ t, (zonal α j).eval t ^ 2 ∂jacobiMeasure α α =
      (jacobiMeasure α α).real univ :=
  div_mul_cancel₀ _ (integral_zonal_sq_pos hα j).ne'

/-- The recurrence multiplied by `R_i` and integrated. -/
private lemma integral_X_mul_zonal (hα : -1 / 2 ≤ α) (j i : ℕ) :
    (2 * (j : ℝ) + 2 * α + 3) *
        ∫ t, t * (zonal α (j + 1)).eval t * (zonal α i).eval t ∂jacobiMeasure α α =
      ((j : ℝ) + 2 * α + 2) *
          (∫ t, (zonal α (j + 2)).eval t * (zonal α i).eval t ∂jacobiMeasure α α) +
        ((j : ℝ) + 1) * ∫ t, (zonal α j).eval t * (zonal α i).eval t ∂jacobiMeasure α α := by
  have hint (a : ℕ) : Integrable (fun t ↦ (zonal α a).eval t * (zonal α i).eval t)
      (jacobiMeasure α α) := by
    simpa only [eval_mul] using integrable_eval_zonalMeasure hα (zonal α a * zonal α i)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint _).const_mul _) ((hint _).const_mul _)]
  congr 1 with t
  have h := congrArg (eval t) (zonal_recurrence hα j)
  simp only [eval_mul, eval_add, eval_C, eval_X] at h
  linear_combination (zonal α i).eval t * h

/-- `m_0 = 1`. -/
theorem zonalDim_zero (hα : -1 / 2 ≤ α) : zonalDim α 0 = 1 := by
  have h := zonalDim_mul_integral_sq hα 0
  have h0 : ∫ t, (zonal α 0).eval t ^ 2 ∂jacobiMeasure α α = (jacobiMeasure α α).real univ := by
    simp [zonal_zero]
  rw [h0] at h
  exact (mul_left_eq_self₀.1 h).resolve_right
    (jacobiMeasure_real_univ_pos (by linarith : -1 < α) (by linarith)).ne'

/-- `m_1 = 2 α + 3`. -/
theorem zonalDim_one (hα : -1 / 2 ≤ α) : zonalDim α 1 = 2 * α + 3 := by
  have h := integral_X_mul_zonal hα 0 0
  rw [integral_zonal_mul_of_ne hα (by omega : 0 + 2 ≠ 0)] at h
  have h1 : ∫ t, t * (zonal α (0 + 1)).eval t * (zonal α 0).eval t ∂jacobiMeasure α α =
      ∫ t, (zonal α 1).eval t ^ 2 ∂jacobiMeasure α α := by
    simp [zonal_zero, zonal_one hα, sq]
  have h2 : ∫ t, (zonal α 0).eval t * (zonal α 0).eval t ∂jacobiMeasure α α =
      (jacobiMeasure α α).real univ := by
    simp [zonal_zero]
  rw [h1, h2] at h
  simp only [CharP.cast_eq_zero, mul_zero, zero_add, one_mul] at h
  rw [zonalDim, div_eq_iff (integral_zonal_sq_pos hα 1).ne', h]

/-- The quotient of two consecutive numbers `m_j`. -/
theorem zonalDim_succ (hα : -1 / 2 ≤ α) (j : ℕ) :
    zonalDim α (j + 2) * (((j : ℝ) + 2) * (j + α + 3 / 2)) =
      zonalDim α (j + 1) * ((j + α + 5 / 2) * (j + 2 * α + 2)) := by
  have hA := integral_X_mul_zonal hα j (j + 2)
  have hB := integral_X_mul_zonal hα (j + 1) (j + 1)
  rw [integral_zonal_mul_of_ne hα (by omega : j ≠ j + 2)] at hA
  rw [show j + 1 + 2 = j + 3 from rfl, show j + 1 + 1 = j + 2 from rfl,
    integral_zonal_mul_of_ne hα (by omega : j + 3 ≠ j + 1)] at hB
  have hI : ∫ t, t * (zonal α (j + 2)).eval t * (zonal α (j + 1)).eval t ∂jacobiMeasure α α =
      ∫ t, t * (zonal α (j + 1)).eval t * (zonal α (j + 2)).eval t ∂jacobiMeasure α α := by
    congr 1 with t
    ring
  rw [hI] at hB
  simp only [← sq, mul_zero, add_zero, zero_add] at hA hB
  push_cast at hB
  have h1 := zonalDim_mul_integral_sq hα (j + 1)
  have h2 := zonalDim_mul_integral_sq hα (j + 2)
  have hh1 := integral_zonal_sq_pos hα (j + 1)
  have hh2 := integral_zonal_sq_pos hα (j + 2)
  set I := ∫ t, t * (zonal α (j + 1)).eval t * (zonal α (j + 2)).eval t ∂jacobiMeasure α α
  set h₁ := ∫ t, (zonal α (j + 1)).eval t ^ 2 ∂jacobiMeasure α α
  set h₂ := ∫ t, (zonal α (j + 2)).eval t ^ 2 ∂jacobiMeasure α α
  have key : ((j : ℝ) + 2 * α + 2) * (2 * j + 2 * α + 5) * h₂ =
      (j + 2) * (2 * j + 2 * α + 3) * h₁ := by
    linear_combination (-(2 * (j : ℝ) + 2 * α + 5)) * hA + (2 * (j : ℝ) + 2 * α + 3) * hB
  refine mul_right_cancel₀ (mul_pos hh1 hh2).ne' ?_
  linear_combination (((j : ℝ) + 2) * (j + α + 3 / 2) * h₁) * h2 -
    ((j + α + 5 / 2) * (j + 2 * α + 2) * h₂) * h1 -
    ((jacobiMeasure α α).real univ / 2) * key

/-- The numbers `m_j` are positive. -/
theorem zonalDim_pos (hα : -1 / 2 ≤ α) (j : ℕ) : 0 < zonalDim α j := by
  exact div_pos (jacobiMeasure_real_univ_pos (by linarith) (by linarith))
    (integral_zonal_sq_pos hα j)

/-- The explicit formula `m_j = (2j + s) (s)_j / (s j!)`, `s = 2α + 1 > 0`. -/
private lemma zonalDim_eq (hα : -1 / 2 < α) (j : ℕ) :
    zonalDim α j * ((2 * α + 1) * j.factorial) =
      (2 * j + (2 * α + 1)) * (ascPochhammer ℝ j).eval (2 * α + 1) := by
  induction j with
  | zero => simp [zonalDim_zero hα.le]
  | succ j ih =>
    rcases j with _ | j
    · rw [zonalDim_one hα.le, zero_add, ascPochhammer_one, eval_X, Nat.factorial_one]
      push_cast
      ring
    have h := zonalDim_succ hα.le j
    rw [ascPochhammer_succ_eval, Nat.factorial_succ (j + 1)]
    have hne : (j : ℝ) + α + 3 / 2 ≠ 0 := by
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      exact (by linarith : (0 : ℝ) < j + α + 3 / 2).ne'
    refine mul_right_cancel₀ hne ?_
    push_cast at ih ⊢
    linear_combination ((2 * α + 1) * (j + 1).factorial) * h +
      ((j + α + 5 / 2) * ((j : ℝ) + 2 * α + 2)) * ih

/-- A positive sequence with a positive limit is bounded above and below by positive numbers. -/
private lemma exists_bounds_of_tendsto_pos {r : ℕ → ℝ} {L : ℝ} (hr : ∀ j, 0 < r j) (hL : 0 < L)
    (h : Tendsto r atTop (𝓝 L)) : ∃ C : ℝ, 0 < C ∧ ∀ j, C⁻¹ ≤ r j ∧ r j ≤ C := by
  obtain ⟨A, hA⟩ := h.bddAbove_range
  obtain ⟨B, hB⟩ := (h.inv₀ hL.ne').bddAbove_range
  have hA' (j : ℕ) : r j ≤ A := hA ⟨j, rfl⟩
  have hB' (j : ℕ) : (r j)⁻¹ ≤ B := hB ⟨j, rfl⟩
  have hBpos : 0 < B := (inv_pos.2 (hr 0)).trans_le (hB' 0)
  refine ⟨max A B, lt_max_of_lt_right hBpos, fun j ↦ ⟨?_, (hA' j).trans (le_max_left _ _)⟩⟩
  exact inv_le_of_inv_le₀ (hr j) ((hB' j).trans (le_max_right _ _))

/-- The limit of `m_j / (j + 1)^{2α + 1}` is `2 / ((2α + 1) Γ(2α + 1))`. -/
private lemma tendsto_zonalDim_div (hα : -1 / 2 < α) :
    Tendsto (fun j : ℕ ↦ zonalDim α j / ((j : ℝ) + 1) ^ (2 * α + 1)) atTop
      (𝓝 (2 / (2 * α + 1) / Real.Gamma (2 * α + 1))) := by
  set s := 2 * α + 1
  have hspos : 0 < s := by linarith
  have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ) / (j + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have h2 : Tendsto (fun j : ℕ ↦ (2 * (j : ℝ) + s) / (j + s)) atTop (𝓝 2) := by
    have h3 : Tendsto (fun j : ℕ ↦ 2 - s / (j + s)) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub <| tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ s tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h3
    refine h3.congr fun j ↦ ?_
    have : (j : ℝ) + s ≠ 0 := (add_pos_of_nonneg_of_pos j.cast_nonneg hspos).ne'
    field_simp
    ring
  have h4 := ((h2.div_const s).mul (h1.rpow_const (p := s) (Or.inl one_ne_zero))).div
    (Real.GammaSeq_tendsto_Gamma s) (Real.Gamma_pos_of_pos hspos).ne'
  rw [Real.one_rpow, mul_one] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
  have hprod : ∏ i ∈ Finset.range (j + 1), (s + i) =
      (ascPochhammer ℝ j).eval s * (s + j) := by
    have h (n : ℕ) : ∏ i ∈ Finset.range n, (s + i) = (ascPochhammer ℝ n).eval s := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.prod_range_succ, ih, ascPochhammer_succ_eval]
    rw [h, ascPochhammer_succ_eval]
  have hasc : (ascPochhammer ℝ j).eval s ≠ 0 := (ascPochhammer_pos j s hspos).ne'
  have : s + j ≠ 0 := (add_pos hspos hj0).ne'
  have hjs : (j : ℝ) + s ≠ 0 := (add_pos hj0 hspos).ne'
  have hm : zonalDim α j = (2 * j + s) * (ascPochhammer ℝ j).eval s / (s * j.factorial) := by
    rw [eq_div_iff (mul_ne_zero hspos.ne' hfac)]
    exact zonalDim_eq hα j
  simp only [Pi.div_apply, Real.GammaSeq, hprod, hm,
    Real.div_rpow hj0.le (by positivity : (0 : ℝ) ≤ j + 1)]
  have hpj : (j : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hj0 s).ne'
  have hpj1 : ((j : ℝ) + 1) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by positivity) s).ne'
  field_simp
  ring

/-- The number `m_j` is comparable to `(j + 1)^{2α + 1}`. -/
theorem exists_zonalDim_bounds (hα : -1 / 2 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, C⁻¹ * ((j : ℝ) + 1) ^ (2 * α + 1) ≤ zonalDim α j ∧
      zonalDim α j ≤ C * ((j : ℝ) + 1) ^ (2 * α + 1) := by
  rcases hα.eq_or_lt with h | h
  · have h0 : 2 * α + 1 = 0 := by linarith
    refine ⟨2, two_pos, fun j ↦ ?_⟩
    rw [h0, Real.rpow_zero, mul_one, mul_one]
    have hm : zonalDim α j = 1 ∨ zonalDim α j = 2 := by
      rcases j with _ | j
      · exact Or.inl (zonalDim_zero hα)
      refine Or.inr ?_
      induction j with
      | zero => rw [zero_add, zonalDim_one hα]; linarith
      | succ j ih =>
        have h1 := zonalDim_succ hα j
        obtain rfl : α = -1 / 2 := h.symm
        rw [ih] at h1
        have : (0 : ℝ) < ((j : ℝ) + 2) * (j + 1) := by positivity
        refine mul_right_cancel₀ this.ne' ?_
        linear_combination h1
    rcases hm with hm | hm <;> rw [hm] <;> norm_num
  have hs : 0 < 2 * α + 1 := by linarith
  have hpow (j : ℕ) : 0 < ((j : ℝ) + 1) ^ (2 * α + 1) := by positivity
  obtain ⟨C, hC, hb⟩ := exists_bounds_of_tendsto_pos
    (fun j ↦ div_pos (zonalDim_pos hα j) (hpow j))
    (div_pos (div_pos two_pos hs) (Real.Gamma_pos_of_pos hs)) (tendsto_zonalDim_div h)
  exact ⟨C, hC, fun j ↦ ⟨(le_div_iff₀ (hpow j)).1 (hb j).1, (div_le_iff₀ (hpow j)).1 (hb j).2⟩⟩

/-- `m_{j+1}` times the constant of `derivative_zonal` is `(2α + 3)` times `m_j` at `α + 1`. -/
private lemma zonalDim_succ_mul (hα : -1 / 2 ≤ α) (j : ℕ) :
    zonalDim α (j + 1) * (((j : ℝ) + 1) * (j + 2 * α + 2) / (2 * α + 2)) =
      (2 * α + 3) * zonalDim (α + 1) j := by
  have hα1 : -1 / 2 ≤ α + 1 := by linarith
  have hne : (2 * α + 2) ≠ 0 := by linarith
  rw [← mul_div_assoc, div_eq_iff hne]
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, zonalDim_one hα, zonalDim_zero hα1]
    push_cast
    ring
  | one =>
    have h := zonalDim_succ hα 0
    simp only [Nat.cast_zero, zero_add] at h
    rw [zonalDim_one hα] at h
    rw [zonalDim_one hα1, one_add_one_eq_two]
    have h2 : (α + 3 / 2) ≠ 0 := by
      have : 0 < α + 3 / 2 := by linarith
      exact this.ne'
    refine mul_right_cancel₀ h2 ?_
    push_cast at h ⊢
    linear_combination (2 * α + 3) * h
  | more j _ ih =>
    have h := zonalDim_succ hα (j + 1)
    have h' := zonalDim_succ hα1 j
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have h1 : ((j : ℝ) + 2) * (j + α + 5 / 2) ≠ 0 :=
      (mul_pos (by linarith) (by linarith)).ne'
    refine mul_right_cancel₀ h1 ?_
    rw [show j + 1 + 2 = j + 2 + 1 from rfl, show j + 1 + 1 = j + 2 from rfl] at h
    push_cast at h h' ih ⊢
    linear_combination (((j : ℝ) + 2) * (j + 2 * α + 4)) * h -
      ((2 * α + 3) * (2 * α + 2)) * h' +
      ((j + α + 7 / 2) * ((j : ℝ) + 2 * α + 4)) * ih

/-- The derivative of a sum `∑ b_j m_j R_j` is `(2α + 3) ∑ b_{j+1} m'_j R'_j`, where `m'_j` and
`R'_j` have the parameter `α + 1`. -/
theorem derivative_zonalSum (hα : -1 / 2 ≤ α) (b : ℕ → ℝ) (N : ℕ) :
    derivative (zonalSum α b (N + 1)) =
      C (2 * α + 3) * zonalSum (α + 1) (fun j ↦ b (j + 1)) N := by
  rw [zonalSum, derivative_sum, Finset.sum_range_succ', zonalSum, Finset.mul_sum]
  simp only [zonal_zero, mul_one, derivative_C, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [derivative_C_mul, derivative_zonal hα, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
    mul_assoc, zonalDim_succ_mul hα]
  congr 2
  ring

/-- The degree of the sum. -/
theorem natDegree_zonalSum_le (α : ℝ) (b : ℕ → ℝ) (N : ℕ) : (zonalSum α b N).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  exact (natDegree_C_mul_le _ _).trans <|
    (natDegree_zonal_le α j).trans (Finset.mem_range_succ_iff.1 hj)

/-- The integral of `∑ b_j m_j R_j` against `q` is the sum of the integrals of its terms. -/
private lemma integral_zonalSum_mul_eq_sum (hα : -1 / 2 ≤ α) (b : ℕ → ℝ) (N : ℕ) (q : ℝ[X]) :
    ∫ t, (zonalSum α b N).eval t * q.eval t ∂jacobiMeasure α α =
      ∑ j ∈ Finset.range (N + 1), b j * zonalDim α j *
        ∫ t, (zonal α j).eval t * q.eval t ∂jacobiMeasure α α := by
  simp only [zonalSum, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  intro j _
  refine ((integrable_eval_zonalMeasure hα (zonal α j * q)).const_mul (b j * zonalDim α j)).congr ?_
  exact .of_forall fun t ↦ by simp only [eval_mul, mul_assoc]

/-- The integral of the sum against `R_i`. -/
lemma integral_zonalSum_mul_zonal (hα : -1 / 2 ≤ α) (b : ℕ → ℝ) {i N : ℕ} (hi : i ≤ N) :
    ∫ t, (zonalSum α b N).eval t * (zonal α i).eval t ∂jacobiMeasure α α =
      (jacobiMeasure α α).real univ * b i := by
  rw [integral_zonalSum_mul_eq_sum hα, Finset.sum_eq_single_of_mem i
    (Finset.mem_range_succ_iff.2 hi)]
  · simp only [← sq]
    rw [mul_assoc, zonalDim_mul_integral_sq hα, mul_comm]
  · intro j _ hj
    rw [integral_zonal_mul_of_ne hα hj, mul_zero]

/-- The polynomials `R_0, …, R_k` span the polynomials of degree at most `k`. -/
lemma exists_eq_sum_zonal (hα : -1 / 2 ≤ α) (k : ℕ) {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    ∃ c : ℕ → ℝ, q = ∑ j ∈ Finset.range (k + 1), C (c j) * zonal α j := by
  induction k generalizing q with
  | zero =>
    refine ⟨fun _ ↦ q.coeff 0, ?_⟩
    rw [Finset.sum_range_one, zonal_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hq
  | succ k ih =>
    have hlead : (zonal α (k + 1)).coeff (k + 1) ≠ 0 := by
      rw [zonal, coeff_C_mul]
      exact mul_ne_zero (inv_ne_zero (eval_one_jacobi_pos (by linarith) _).ne')
        (coeff_jacobi_self_ne_zero
          (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) _))
    set a := q.coeff (k + 1) / (zonal α (k + 1)).coeff (k + 1) with ha
    have hr : (q - C a * zonal α (k + 1)).natDegree ≤ k := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
      rw [coeff_sub, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hn).eq_or_lt with h | h
      · rw [← h, Nat.succ_eq_add_one, ha, div_mul_cancel₀ _ hlead, sub_self]
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),
        coeff_eq_zero_of_natDegree_lt ((natDegree_zonal_le α _).trans_lt h), mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih hr
    refine ⟨Function.update c (k + 1) a, ?_⟩
    rw [Finset.sum_range_succ _ (k + 1), Function.update_self,
      Finset.sum_congr rfl (g := fun j ↦ C (c j) * zonal α j), ← hc, sub_add_cancel]
    intro j hj
    rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]

/-- The reproducing property at the point `1`: if `b_j = 1` for `j ≤ k`, then the integral of
`∑ b_j m_j R_j` against a polynomial `q` of degree at most `k` is `q(1)`, for the normalized
weight. -/
theorem integral_zonalSum_mul (hα : -1 / 2 ≤ α) {b : ℕ → ℝ} {k N : ℕ} (hkN : k ≤ N)
    (hb : ∀ j ≤ k, b j = 1) {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    ∫ t, (zonalSum α b N).eval t * q.eval t ∂jacobiMeasure α α =
      (jacobiMeasure α α).real univ * q.eval 1 := by
  obtain ⟨c, hc⟩ := exists_eq_sum_zonal hα k hq
  have hq1 : q.eval 1 = ∑ j ∈ Finset.range (k + 1), c j := by
    rw [hc, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_one_zonal hα, mul_one]
  have hmul (t : ℝ) : (zonalSum α b N).eval t * q.eval t =
      ∑ j ∈ Finset.range (k + 1),
        c j * ((zonalSum α b N).eval t * (zonal α j).eval t) := by
    conv_lhs => rw [hc, eval_finsetSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C]; ring
  simp only [hmul]
  rw [integral_finsetSum, hq1, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk := Finset.mem_range_succ_iff.1 hj
    rw [integral_const_mul, integral_zonalSum_mul_zonal hα b (hjk.trans hkN), hb j hjk]
    ring
  intro j _
  simpa only [eval_mul] using
    (integrable_eval_zonalMeasure hα (zonalSum α b N * zonal α j)).const_mul (c j)

/-- The square of the norm of the sum. -/
theorem integral_zonalSum_sq (hα : -1 / 2 ≤ α) (b : ℕ → ℝ) (N : ℕ) :
    ∫ t, (zonalSum α b N).eval t ^ 2 ∂jacobiMeasure α α =
      (jacobiMeasure α α).real univ * ∑ j ∈ Finset.range (N + 1), b j ^ 2 * zonalDim α j := by
  have hsq (t : ℝ) : (zonalSum α b N).eval t ^ 2 =
      ∑ j ∈ Finset.range (N + 1),
        b j * zonalDim α j * ((zonalSum α b N).eval t * (zonal α j).eval t) := by
    rw [sq]
    nth_rw 2 [zonalSum]
    rw [eval_finsetSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C]; ring
  simp only [hsq]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_const_mul,
      integral_zonalSum_mul_zonal hα b (Finset.mem_range_succ_iff.1 hj)]
    ring
  intro j _
  simpa only [eval_mul] using
    (integrable_eval_zonalMeasure hα (zonalSum α b N * zonal α j)).const_mul (b j * zonalDim α j)

end PolyInterp
