/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Zonal.Basic

/-!
# Localization of the zonal kernels

The estimates in one variable behind Theorem A (Petrushev and Xu): if `φ` is a cut-off function, the
polynomial `∑ φ(j / k) m_j R_j` is at most `C k^{2α+2} (1 + k² (1 - t))^{-m}` on `[-1, 1]`, for
every `m`, and its derivative is at most `C k^{2α+4} (1 + k² (1 - t))^{-m}`. The proof does not use
the asymptotics of the Jacobi polynomials: by the three-term recurrence, the product of
`∑ b_j m_j R_j` by `1 - t` is a sum of the same type, whose coefficients are second differences of
`b`. See `blueprint/B_zonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

open Polynomial

/-- The cut-off functions `â` of Section 2.3: smooth, with values in `[0, 1]`, equal to one on
`(-∞, 1]` and to zero on `[2, ∞)`. Only the values on `[0, ∞)` are used. -/
structure IsCutoff (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  mem_Icc : ∀ t, φ t ∈ Icc (0 : ℝ) 1
  eq_one : ∀ t ≤ 1, φ t = 1
  eq_zero : ∀ t, 2 ≤ t → φ t = 0

/-- There are cut-off functions. -/
theorem exists_isCutoff : ∃ φ, IsCutoff φ := by
  sorry

variable {α : ℝ}

/-- The coefficients of `(1 - t) ∑ b_j m_j R_j`. -/
def zonalDiff (α : ℝ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then b 0 - b 1
  else b j - (j * b (j - 1) + (j + 2 * α + 1) * b (j + 1)) / (2 * j + 2 * α + 1)

/-- Multiplication by `1 - t` acts on the sums `∑ b_j m_j R_j` as the difference operator
`zonalDiff` on the coefficients. -/
theorem one_sub_X_mul_zonalSum (hα : -1 / 2 ≤ α) {b : ℕ → ℝ} {N : ℕ} (hb : ∀ j, N < j → b j = 0) :
    (1 - X) * zonalSum α b N = zonalSum α (zonalDiff α b) (N + 1) := by
  sorry

/-- **Localization.** The estimate for the cut-off sums, with the coefficients shifted by `i`. -/
theorem exists_abs_eval_zonalSum_le (hα : -1 / 2 ≤ α) {φ : ℝ → ℝ} (hφ : IsCutoff φ) (i m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k N : ℕ, 1 ≤ k → 2 * k ≤ N + i → ∀ t ∈ Icc (-1 : ℝ) 1,
      |(zonalSum α (fun j ↦ φ (((j + i : ℕ) : ℝ) / k)) N).eval t| ≤
        C * (k : ℝ) ^ (2 * α + 2) / (1 + (k : ℝ) ^ 2 * (1 - t)) ^ m := by
  sorry

/-- The estimate for the derivative. -/
theorem exists_abs_eval_derivative_zonalSum_le (hα : -1 / 2 ≤ α) {φ : ℝ → ℝ} (hφ : IsCutoff φ)
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      |(derivative (zonalSum α (fun j ↦ φ ((j : ℝ) / k)) (2 * k))).eval t| ≤
        C * (k : ℝ) ^ (2 * α + 4) / (1 + (k : ℝ) ^ 2 * (1 - t)) ^ m := by
  sorry

/-- The lower estimate near `t = 1`. -/
theorem exists_le_eval_zonalSum (hα : -1 / 2 ≤ α) {φ : ℝ → ℝ} (hφ : IsCutoff φ) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      (k : ℝ) ^ 2 * (1 - t) ≤ δ →
        c * (k : ℝ) ^ (2 * α + 2) ≤ (zonalSum α (fun j ↦ φ ((j : ℝ) / k)) (2 * k)).eval t := by
  sorry

end PolyInterp
