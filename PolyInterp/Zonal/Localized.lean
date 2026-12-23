/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Zonal.Basic
public import PolyInterp.Zonal.Symbol

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Localization of the zonal kernels

The estimates in one variable behind Theorem A (Petrushev and Xu): if `φ` is a cut-off function, the
polynomial `∑ φ(j / k) m_j R_j` is at most `C k^{2α+2} (1 + k² (1 - t))^{-m}` on `[-1, 1]`, for
every `m`, and its derivative is at most `C k^{2α+4} (1 + k² (1 - t))^{-m}`. The proof does not use
the asymptotics of the Jacobi polynomials: by the three-term recurrence, the product of
`∑ b_j m_j R_j` by `1 - t` is a sum of the same type, whose coefficients are second differences of
`b`. See `blueprint/B_zonal.md`.

## Implementation notes

The symbols and the difference calculus are in `PolyInterp/Zonal/Symbol.lean`. In
`one_sub_X_mul_zonalSum` the coefficient of `R_i` in `(1 - t) S[b]` is obtained by integrating
against `R_i` and moving `1 - t` to `R_i` with the recurrence (self-adjointness of the
multiplication), so the cases `j = 0, 1` of the blueprint, which come from the quotients
`m_{j+1} / m_j`, do not occur.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace fwdDiff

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
  refine ⟨fun t ↦ Real.smoothTransition (2 - t),
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id),
    fun t ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun t ht ↦ Real.smoothTransition.one_of_one_le (by linarith),
    fun t ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith)⟩

variable {α : ℝ}

/-- The coefficients of `(1 - t) ∑ b_j m_j R_j`. -/
def zonalDiff (α : ℝ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then b 0 - b 1
  else b j - (j * b (j - 1) + (j + 2 * α + 1) * b (j + 1)) / (2 * j + 2 * α + 1)

/-- A polynomial of degree at most `n` which is orthogonal to `R_0, …, R_n` vanishes. -/
private lemma eq_zero_of_integral_mul_zonal (hα : -1 / 2 ≤ α) {n : ℕ} {P : ℝ[X]}
    (hP : P.natDegree ≤ n)
    (h : ∀ i ≤ n, ∫ t, P.eval t * (zonal α i).eval t ∂jacobiMeasure α α = 0) : P = 0 := by
  obtain ⟨c, hc⟩ := exists_eq_sum_zonal hα n hP
  have hc0 : ∀ i ∈ Finset.range (n + 1), C (c i) * zonal α i = 0 := by
    intro i hi
    have e : ∫ t, P.eval t * (zonal α i).eval t ∂jacobiMeasure α α =
        c i * ∫ t, (zonal α i).eval t ^ 2 ∂jacobiMeasure α α := by
      have e1 (t : ℝ) : P.eval t * (zonal α i).eval t =
          ∑ j ∈ Finset.range (n + 1), c j * ((zonal α j).eval t * (zonal α i).eval t) := by
        conv_lhs => rw [hc, eval_finsetSum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C, mul_assoc]
      simp only [e1]
      rw [integral_finsetSum, Finset.sum_eq_single_of_mem i hi]
      · simp only [integral_const_mul, sq]
      · intro j _ hj
        rw [integral_const_mul, integral_zonal_mul_of_ne hα hj, mul_zero]
      intro j _
      simpa only [eval_mul] using
        (integrable_eval_zonalMeasure hα (zonal α j * zonal α i)).const_mul (c j)
    rw [h i (Finset.mem_range_succ_iff.1 hi)] at e
    have := (mul_eq_zero.1 e.symm).resolve_right (integral_zonal_sq_pos hα i).ne'
    rw [this, C_0, zero_mul]
  rw [hc, Finset.sum_eq_zero hc0]

/-- The product `(1 - t) R_i` is a combination of `R_{i-1}`, `R_i`, `R_{i+1}`. -/
private lemma integral_mul_one_sub_zonal (hα : -1 / 2 ≤ α) (p : ℝ[X]) (i : ℕ) (J : ℕ → ℝ)
    (hJ : ∀ j, J j = ∫ t, p.eval t * (zonal α j).eval t ∂jacobiMeasure α α) :
    ∫ t, p.eval t * ((1 - t) * (zonal α i).eval t) ∂jacobiMeasure α α = zonalDiff α J i := by
  have hint (j : ℕ) : Integrable (fun t ↦ p.eval t * (zonal α j).eval t) (jacobiMeasure α α) := by
    simpa only [eval_mul] using integrable_eval_zonalMeasure hα (p * zonal α j)
  rcases i with _ | i
  · rw [zonalDiff, ite_eq_left rfl, hJ, hJ, ← integral_sub (hint 0) (hint 1)]
    congr 1 with t
    simp only [zonal_zero, zonal_one hα, eval_one, eval_X]
    ring
  have : (0 : ℝ) ≤ i := i.cast_nonneg
  have hd : 2 * ((i + 1 : ℕ) : ℝ) + 2 * α + 1 ≠ 0 := by
    push_cast
    exact (by linarith : (0 : ℝ) < 2 * ((i : ℝ) + 1) + 2 * α + 1).ne'
  set d := 2 * ((i + 1 : ℕ) : ℝ) + 2 * α + 1 with hdd
  set a := (((i + 1 : ℕ) : ℝ) + 2 * α + 1) / d with ha
  set c := ((i + 1 : ℕ) : ℝ) / d with hc
  have e (t : ℝ) : p.eval t * ((1 - t) * (zonal α (i + 1)).eval t) =
      p.eval t * (zonal α (i + 1)).eval t - (a * (p.eval t * (zonal α (i + 2)).eval t) +
        c * (p.eval t * (zonal α i).eval t)) := by
    have h := congrArg (eval t) (zonal_recurrence hα i)
    simp only [eval_mul, eval_add, eval_C, eval_X] at h
    have hX : t * (zonal α (i + 1)).eval t =
        a * (zonal α (i + 2)).eval t + c * (zonal α i).eval t := by
      rw [ha, hc, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd, hdd]
      push_cast
      linear_combination h
    linear_combination (-(p.eval t)) * hX
  simp only [e]
  have h2 : Integrable (fun t ↦ a * (p.eval t * (zonal α (i + 2)).eval t) +
      c * (p.eval t * (zonal α i).eval t)) (jacobiMeasure α α) :=
    ((hint _).const_mul a).add ((hint _).const_mul c)
  rw [integral_sub (hint _) h2,
    integral_add ((hint _).const_mul a) ((hint _).const_mul c), integral_const_mul,
    integral_const_mul, ← hJ, ← hJ, ← hJ, zonalDiff, ite_eq_right i.succ_ne_zero,
    Nat.add_sub_cancel, ha, hc, ← hdd]
  ring

/-- Multiplication by `1 - t` acts on the sums `∑ b_j m_j R_j` as the difference operator
`zonalDiff` on the coefficients. -/
theorem one_sub_X_mul_zonalSum (hα : -1 / 2 ≤ α) {b : ℕ → ℝ} {N : ℕ} (hb : ∀ j, N < j → b j = 0) :
    (1 - X) * zonalSum α b N = zonalSum α (zonalDiff α b) (N + 1) := by
  set M := (jacobiMeasure α α).real univ
  have hI (i : ℕ) : M * b i =
      ∫ t, (zonalSum α b N).eval t * (zonal α i).eval t ∂jacobiMeasure α α := by
    rcases le_or_gt i N with hi | hi
    · rw [integral_zonalSum_mul_zonal hα b hi]
    have e : zonalSum α b N = zonalSum α b i := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
      rw [hb j (by simpa using hj), zero_mul, C_0, zero_mul]
    rw [e, integral_zonalSum_mul_zonal hα b le_rfl]
  refine sub_eq_zero.1 (eq_zero_of_integral_mul_zonal hα (n := N + 1) ?_ fun i hi ↦ ?_)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_zonalSum_le _ _ _))
    refine natDegree_mul_le.trans ?_
    have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree
    have h2 := natDegree_zonalSum_le α b N
    omega
  have e (t : ℝ) : ((1 - X) * zonalSum α b N - zonalSum α (zonalDiff α b) (N + 1)).eval t *
      (zonal α i).eval t =
      (zonalSum α b N).eval t * ((1 - t) * (zonal α i).eval t) -
        (zonalSum α (zonalDiff α b) (N + 1)).eval t * (zonal α i).eval t := by
    simp only [eval_sub, eval_mul, eval_one, eval_X]
    ring
  have h1 : Integrable (fun t ↦ (zonalSum α b N).eval t * ((1 - t) * (zonal α i).eval t))
      (jacobiMeasure α α) := by
    refine (integrable_eval_zonalMeasure hα (zonalSum α b N * ((1 - X) * zonal α i))).congr
      (.of_forall fun t ↦ ?_)
    simp only [eval_mul, eval_sub, eval_one, eval_X]
  have h2 : Integrable (fun t ↦ (zonalSum α (zonalDiff α b) (N + 1)).eval t * (zonal α i).eval t)
      (jacobiMeasure α α) := by
    simpa only [eval_mul] using
      integrable_eval_zonalMeasure hα (zonalSum α (zonalDiff α b) (N + 1) * zonal α i)
  simp only [e]
  rw [integral_sub h1 h2, integral_zonalSum_mul_zonal hα _ hi,
    integral_mul_one_sub_zonal hα _ i (fun j ↦ M * b j) hI, sub_eq_zero]
  simp only [zonalDiff, M]
  split_ifs <;> ring

/-- `zonalDiff` is bounded by twice the supremum. -/
private lemma abs_zonalDiff_le (hα : -1 / 2 ≤ α) {b : ℕ → ℝ} {B : ℝ} (hB : ∀ j, |b j| ≤ B)
    (j : ℕ) : |zonalDiff α b j| ≤ 2 * B := by
  rw [zonalDiff]
  split_ifs with hj
  · exact (abs_sub _ _).trans (by linarith [hB 0, hB 1])
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
  have hd : (0 : ℝ) < 2 * j + 2 * α + 1 := by linarith
  have h2 : |((j : ℝ) * b (j - 1) + (j + 2 * α + 1) * b (j + 1)) / (2 * j + 2 * α + 1)| ≤ B := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ j + 2 * α + 1)]
    have h3 := mul_le_mul_of_nonneg_left (hB (j - 1)) (by positivity : (0 : ℝ) ≤ j)
    have h4 := mul_le_mul_of_nonneg_left (hB (j + 1))
      (by linarith : (0 : ℝ) ≤ j + 2 * α + 1)
    linear_combination h3 + h4
  exact (abs_sub _ _).trans (by linarith [hB j])

/-- The formula of `zonalDiff` in terms of differences, for a sequence with `b 0 = b 1`. -/
private lemma zonalDiff_eq (hα : -1 / 2 ≤ α) {b : ℕ → ℝ} (h01 : b 1 = b 0) (j : ℕ) :
    zonalDiff α b j =
      (-(1 / 2)) * shiftPrev (Δ_[1] (Δ_[1] b)) j +
        (-((α + 1 / 2) / 2)) *
          (symbolWeight 0 (α + 1 / 2) j * (Δ_[1] b j + shiftPrev (Δ_[1] b) j)) := by
  rcases j with _ | j
  · simp [zonalDiff, shiftPrev, fwdDiff, h01]
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  set u : ℝ := (2 * (j : ℝ) + 2 * α + 3)⁻¹ with hu
  have hu1 : u * (2 * (j : ℝ) + 2 * α + 3) = 1 :=
    inv_mul_cancel₀ (by linarith : (0 : ℝ) < 2 * j + 2 * α + 3).ne'
  have hw : symbolWeight 0 (α + 1 / 2) (j + 1) = 2 * u := by
    rw [symbolWeight, zero_add, Finset.prod_range_one, hu, Nat.cast_zero, add_zero, Nat.cast_add,
      Nat.cast_one, show (j : ℝ) + 1 + (α + 1 / 2) = (2 * j + 2 * α + 3) / 2 by ring, inv_div,
      div_eq_mul_inv]
  have hd : (((j : ℝ) + 1) * b j + (j + 1 + 2 * α + 1) * b (j + 1 + 1)) /
      (2 * ((j : ℝ) + 1) + 2 * α + 1) =
      (((j : ℝ) + 1) * b j + (j + 1 + 2 * α + 1) * b (j + 1 + 1)) * u := by
    rw [hu, ← div_eq_mul_inv]
    ring
  simp only [zonalDiff, shiftPrev, fwdDiff, ite_eq_right j.succ_ne_zero, Nat.add_sub_cancel, hw,
    Nat.cast_add, Nat.cast_one, hd]
  linear_combination (-(b j + b (j + 1 + 1)) / 2) * hu1

/-- `zonalDiff` raises the order of a symbol by two. -/
private lemma isSymbol_zonalDiff (hα : -1 / 2 ≤ α) {s c : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : IsSymbol s c b) : IsSymbol (s + 2) (c + 3) fun k ↦ zonalDiff α (b k) := by
  have hκ : 0 ≤ α + 1 / 2 := by linarith
  have h1 := (hb.fwdDiff.fwdDiff.shiftPrev (by omega)).const_mul (-(1 / 2))
  have h2 := ((hb.fwdDiff.mono (c' := c + 1 + 1) (by omega)).add
    (hb.fwdDiff.shiftPrev (by omega))).weight_mul (by omega) hκ 0
  have hF := h1.add (h2.const_mul (-((α + 1 / 2) / 2)))
  have zero : ∀ k j : ℕ, 1 ≤ k → j + c ≤ k → zonalDiff α (b k) j = 0 := by
    intro k j hk h
    rcases j with _ | j
    · rw [zonalDiff, ite_eq_left rfl, hb.flat k 0 hk h, sub_self]
    have e1 := hb.flat k j hk (by omega)
    have e2 := hb.flat k (j + 1) hk h
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    have hd : 2 * ((j : ℝ) + 1) + 2 * α + 1 ≠ 0 :=
      (by linarith : (0 : ℝ) < 2 * ((j : ℝ) + 1) + 2 * α + 1).ne'
    rw [zonalDiff, ite_eq_right j.succ_ne_zero, Nat.add_sub_cancel, e2, e1, sub_eq_zero,
      eq_div_iff (by push_cast; exact hd)]
    push_cast
    ring
  have low : ∀ k j : ℕ, 1 ≤ k → j + (c + 3) ≤ k → zonalDiff α (b k) j = 0 :=
    fun k j hk h ↦ zero k j hk (by omega)
  obtain ⟨B, -, hB⟩ := hb.exists_abs_le
  refine IsSymbol.of_eventually (B := 2 * B) (fun k hk ↦ abs_zonalDiff_le hα (hB k hk))
    (fun k j hk h ↦ ?_) (fun k j hk h ↦ ?_) (fun _ ↦ low) fun l ↦ ?_
  · rw [zero k (j + 1) hk (by omega), zero k j hk (by omega)]
  · have hj : j ≠ 0 := by omega
    rw [zonalDiff, ite_eq_right hj, hb.supp k j hk (by omega), hb.supp k (j - 1) hk (by omega),
      hb.supp k (j + 1) hk (by omega)]
    simp
  obtain ⟨C, hC⟩ := hF.bound l
  refine ⟨c + 3, C, fun k hK hk j ↦ ?_⟩
  have e : zonalDiff α (b k) = _ := funext fun j ↦
    zonalDiff_eq hα (b := b k) (hb.flat k 0 hk (by omega)) j
  rw [e]
  exact hC k hk j

private lemma exists_isSymbol_iterate_zonalDiff (hα : -1 / 2 ≤ α) {c : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : IsSymbol 0 c b) (m : ℕ) :
    ∃ c', IsSymbol (2 * m) c' fun k ↦ (zonalDiff α)^[m] (b k) := by
  induction m with
  | zero => exact ⟨c, hb⟩
  | succ m ih =>
    obtain ⟨c', h⟩ := ih
    refine ⟨c' + 3, ?_⟩
    simp only [Function.iterate_succ_apply']
    exact isSymbol_zonalDiff hα h

/-- `(1 - t)^m S[b] = S[D^m b]`. -/
private lemma one_sub_X_pow_mul_zonalSum (hα : -1 / 2 ≤ α) {b : ℕ → ℝ} {N : ℕ}
    (hb : ∀ j, N < j → b j = 0) (m : ℕ) :
    (1 - X) ^ m * zonalSum α b N = zonalSum α ((zonalDiff α)^[m] b) (N + m) := by
  have hz : ∀ m j, N + m < j → (zonalDiff α)^[m] b j = 0 := by
    intro m
    induction m with
    | zero => exact hb
    | succ m ih =>
      intro j hj
      rw [Function.iterate_succ_apply', zonalDiff, ite_eq_right (by omega), ih j (by omega),
        ih (j - 1) (by omega), ih (j + 1) (by omega)]
      simp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, one_sub_X_mul_zonalSum hα (hz m), Function.iterate_succ_apply']
    rfl

/-- A sum with bounded coefficients vanishing from `n` on. -/
private lemma abs_eval_zonalSum_le (hα : -1 / 2 ≤ α) {b : ℕ → ℝ} {B D : ℝ} {n N : ℕ}
    (hD : ∀ j, zonalDim α j ≤ D * ((j : ℝ) + 1) ^ (2 * α + 1)) (hD0 : 0 ≤ D) (hB0 : 0 ≤ B)
    (hB : ∀ j, |b j| ≤ B) (hb : ∀ j, n ≤ j → b j = 0) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(zonalSum α b N).eval t| ≤ n * (B * (D * (n : ℝ) ^ (2 * α + 1))) := by
  rw [zonalSum, eval_finsetSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_filter_of_ne (p := fun j ↦ j < n)]
  swap
  · intro j _ h
    by_contra hj
    exact h (by rw [hb j (not_lt.1 hj), zero_mul, C_0, zero_mul, eval_zero, abs_zero])
  have hcard : ((Finset.range (N + 1)).filter fun j ↦ j < n).card ≤ n := by
    refine (Finset.card_le_card fun j hj ↦ ?_).trans (Finset.card_range n).le
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  refine (Finset.sum_le_card_nsmul _ _ (B * (D * (n : ℝ) ^ (2 * α + 1))) fun j hj ↦ ?_).trans ?_
  · have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_filter.1 hj).2
    have hm : zonalDim α j ≤ D * (n : ℝ) ^ (2 * α + 1) :=
      (hD j).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hjn (by linarith)) hD0)
    have hm0 := (zonalDim_pos hα j).le
    rw [eval_mul, eval_C, abs_mul, abs_mul, abs_of_nonneg hm0, ← mul_one (B * _)]
    exact mul_le_mul (mul_le_mul (hB j) hm hm0 hB0) (abs_eval_zonal_le_one hα j ht)
      (abs_nonneg _) (by positivity)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- The sum of a symbol of order `s` is `O(k^{2α+2-s})` on `[-1, 1]`. -/
private lemma exists_abs_eval_zonalSum_symbol_le (hα : -1 / 2 ≤ α) {s c : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : IsSymbol s c b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k N : ℕ, 1 ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      |(zonalSum α (b k) N).eval t| ≤ C * (k : ℝ) ^ (2 * α + 2) / (k : ℝ) ^ s := by
  obtain ⟨D, hD0, hD⟩ := exists_zonalDim_bounds hα
  obtain ⟨B, hB⟩ := hb.bound 0
  refine ⟨((c : ℝ) + 2) ^ (2 * α + 2) * |B| * D, by positivity, fun k N hk t ht ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hbk (j : ℕ) : |b k j| ≤ |B| / (k : ℝ) ^ s :=
    (hB k hk j).trans (div_le_div_of_nonneg_right (le_abs_self B) (by positivity))
  refine (abs_eval_zonalSum_le hα (fun j ↦ (hD j).2) hD0.le (by positivity) hbk
    (fun j hj ↦ hb.supp k j hk hj) ht).trans ?_
  have hn : ((2 * k + c : ℕ) : ℝ) ≤ ((c : ℝ) + 2) * k := by
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 := mul_le_mul_of_nonneg_left h1 (c.cast_nonneg : (0 : ℝ) ≤ c)
    push_cast
    linarith
  set n : ℝ := ((2 * k + c : ℕ) : ℝ) with hndef
  have hn0 : 0 < n := by
    rw [hndef]
    exact_mod_cast (by omega : 0 < 2 * k + c)
  have hpow : n * n ^ (2 * α + 1) ≤ ((c : ℝ) + 2) ^ (2 * α + 2) * (k : ℝ) ^ (2 * α + 2) := by
    rw [mul_comm n, ← Real.rpow_add_one hn0.ne', show 2 * α + 1 + 1 = 2 * α + 2 by ring,
      ← Real.mul_rpow (by positivity) hk0.le]
    exact Real.rpow_le_rpow hn0.le hn (by linarith)
  calc n * (|B| / (k : ℝ) ^ s * (D * n ^ (2 * α + 1)))
      = |B| * D * (n * n ^ (2 * α + 1)) / (k : ℝ) ^ s := by ring
    _ ≤ |B| * D * (((c : ℝ) + 2) ^ (2 * α + 2) * (k : ℝ) ^ (2 * α + 2)) / (k : ℝ) ^ s := by
      gcongr
    _ = _ := by ring

/-- **Localization.** The estimate for the cut-off sums, with the coefficients shifted by `i`. -/
theorem exists_abs_eval_zonalSum_le (hα : -1 / 2 ≤ α) {φ : ℝ → ℝ} (hφ : IsCutoff φ) (i m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k N : ℕ, 1 ≤ k → 2 * k ≤ N + i → ∀ t ∈ Icc (-1 : ℝ) 1,
      |(zonalSum α (fun j ↦ φ (((j + i : ℕ) : ℝ) / k)) N).eval t| ≤
        C * (k : ℝ) ^ (2 * α + 2) / (1 + (k : ℝ) ^ 2 * (1 - t)) ^ m := by
  have hs := isSymbol_cutoff hφ.contDiff
    (fun t ↦ abs_le.2 ⟨by linarith [(hφ.mem_Icc t).1], (hφ.mem_Icc t).2⟩) hφ.eq_one hφ.eq_zero i
  obtain ⟨C₀, hC₀, h₀⟩ := exists_abs_eval_zonalSum_symbol_le hα hs
  obtain ⟨c, hm⟩ := exists_isSymbol_iterate_zonalDiff hα hs m
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_eval_zonalSum_symbol_le hα hm
  refine ⟨2 ^ m * (C₀ + C₁) + 1, by positivity, fun k N hk hkN t ht ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : ∀ j, N < j → φ (((j + i : ℕ) : ℝ) / k) = 0 := by
    intro j hj
    refine hφ.eq_zero _ ?_
    rw [le_div_iff₀ hk0]
    exact_mod_cast (by omega : 2 * k ≤ j + i)
  have A := h₀ k N hk t ht
  have B := h₁ k (N + m) hk t ht
  rw [← one_sub_X_pow_mul_zonalSum hα hb, eval_mul, eval_pow, eval_sub, eval_one, eval_X,
    abs_mul, abs_pow, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)] at B
  rw [pow_zero, div_one] at A
  set S := |(zonalSum α (fun j ↦ φ (((j + i : ℕ) : ℝ) / k)) N).eval t|
  set x : ℝ := (k : ℝ) ^ 2 * (1 - t) with hx
  set K : ℝ := (k : ℝ) ^ (2 * α + 2)
  have hx0 : 0 ≤ x := mul_nonneg (by positivity) (by linarith [ht.2])
  have hK : 0 ≤ K := by positivity
  have hS : 0 ≤ S := abs_nonneg _
  have B' : x ^ m * S ≤ C₁ * K := by
    rw [le_div_iff₀ (by positivity), pow_mul] at B
    refine le_of_eq_of_le ?_ B
    rw [hx, mul_pow]
    ring
  have h1x : (1 + x) ^ m ≤ 2 ^ m * (1 + x ^ m) := by
    rcases le_total x 1 with h | h
    · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1 + x ≤ 2) m).trans ?_
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1 + x ≤ 2 * x) m).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc S * (1 + x) ^ m ≤ S * (2 ^ m * (1 + x ^ m)) := mul_le_mul_of_nonneg_left h1x hS
    _ = 2 ^ m * (S + x ^ m * S) := by ring
    _ ≤ 2 ^ m * (C₀ * K + C₁ * K) := by gcongr
    _ ≤ (2 ^ m * (C₀ + C₁) + 1) * K := by linear_combination hK

/-- The estimate for the derivative. -/
theorem exists_abs_eval_derivative_zonalSum_le (hα : -1 / 2 ≤ α) {φ : ℝ → ℝ} (hφ : IsCutoff φ)
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      |(derivative (zonalSum α (fun j ↦ φ ((j : ℝ) / k)) (2 * k))).eval t| ≤
        C * (k : ℝ) ^ (2 * α + 4) / (1 + (k : ℝ) ^ 2 * (1 - t)) ^ m := by
  have hα1 : -1 / 2 ≤ α + 1 := by linarith
  obtain ⟨C, hC, h⟩ := exists_abs_eval_zonalSum_le hα1 hφ 1 m
  have h3 : 0 < 2 * α + 3 := by linarith
  refine ⟨(2 * α + 3) * C, mul_pos h3 hC, fun k hk t ht ↦ ?_⟩
  have hN : 2 * k = (2 * k - 1) + 1 := by omega
  rw [hN, derivative_zonalSum hα, eval_mul, eval_C, abs_mul, abs_of_pos h3, mul_assoc,
    mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h3.le
  have := h k (2 * k - 1) hk (by omega) t ht
  rwa [show 2 * (α + 1) + 2 = 2 * α + 4 by ring] at this

/-- The value at `1` of the cut-off sum is at least `c k^{2α+2}`. -/
private lemma exists_le_eval_one_zonalSum (hα : -1 / 2 ≤ α) {φ : ℝ → ℝ} (hφ : IsCutoff φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
      c * (k : ℝ) ^ (2 * α + 2) ≤ (zonalSum α (fun j ↦ φ ((j : ℝ) / k)) (2 * k)).eval 1 := by
  obtain ⟨D, hD0, hD⟩ := exists_zonalDim_bounds hα
  refine ⟨D⁻¹ * (2⁻¹) ^ (2 * α + 2), by positivity, fun k hk ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < k / 2 := by positivity
  set v := D⁻¹ * ((k : ℝ) / 2) ^ (2 * α + 1) with hv
  have hsum : (zonalSum α (fun j ↦ φ ((j : ℝ) / k)) (2 * k)).eval 1 =
      ∑ j ∈ Finset.range (2 * k + 1), φ ((j : ℝ) / k) * zonalDim α j := by
    simp only [zonalSum, eval_finsetSum, eval_mul, eval_C, eval_one_zonal hα, mul_one]
  have hsub : Finset.Ico (k / 2) (k + 1) ⊆ Finset.range (2 * k + 1) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact Finset.mem_range.2 (by omega)
  have hlow : ∀ j ∈ Finset.Ico (k / 2) (k + 1), v ≤ φ ((j : ℝ) / k) * zonalDim α j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h1 : φ ((j : ℝ) / k) = 1 := by
      refine hφ.eq_one _ ?_
      rw [div_le_one hk0]
      exact_mod_cast (by omega : j ≤ k)
    have h2 : (k : ℝ) / 2 ≤ j + 1 := by
      have : (k : ℝ) ≤ 2 * (j + 1) := by exact_mod_cast (by omega : k ≤ 2 * (j + 1))
      linarith
    rw [h1, one_mul]
    refine le_trans ?_ (hD j).1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk2.le h2 (by linarith))
      (inv_nonneg.2 hD0.le)
  have hcard : (k : ℝ) / 2 ≤ (Finset.Ico (k / 2) (k + 1)).card := by
    rw [Nat.card_Ico]
    have : (k : ℝ) ≤ 2 * ((k + 1 - k / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ 2 * (k + 1 - k / 2))
    linarith
  have e : D⁻¹ * (2⁻¹) ^ (2 * α + 2) * (k : ℝ) ^ (2 * α + 2) = (k : ℝ) / 2 * v := by
    rw [hv, mul_assoc, ← Real.mul_rpow (by norm_num) hk0.le,
      show (2 : ℝ)⁻¹ * k = k / 2 by ring, show 2 * α + 2 = 2 * α + 1 + 1 by ring,
      Real.rpow_add_one hk2.ne']
    ring
  rw [e, hsum]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  rw [← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _ v hlow).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ ?_)
  exact mul_nonneg (hφ.mem_Icc _).1 (zonalDim_pos hα j).le

/-- The lower estimate near `t = 1`. -/
theorem exists_le_eval_zonalSum (hα : -1 / 2 ≤ α) {φ : ℝ → ℝ} (hφ : IsCutoff φ) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      (k : ℝ) ^ 2 * (1 - t) ≤ δ →
        c * (k : ℝ) ^ (2 * α + 2) ≤ (zonalSum α (fun j ↦ φ ((j : ℝ) / k)) (2 * k)).eval t := by
  obtain ⟨c, hc, h1⟩ := exists_le_eval_one_zonalSum hα hφ
  obtain ⟨C, hC, hd⟩ := exists_abs_eval_derivative_zonalSum_le hα hφ 0
  refine ⟨c / 2, c / (2 * C), by positivity, by positivity, fun k hk t ht hkt ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set p := zonalSum α (fun j ↦ φ ((j : ℝ) / k)) (2 * k)
  have hmv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := fun s ↦ p.eval s) (C := C * (k : ℝ) ^ (2 * α + 4))
    (fun s _ ↦ p.differentiableAt) (fun s hs ↦ by
      have := hd k hk s hs
      rwa [pow_zero, div_one, ← Polynomial.deriv] at this)
    ht (right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)]
    at hmv
  have e : (k : ℝ) ^ (2 * α + 4) = (k : ℝ) ^ (2 * α + 2) * (k : ℝ) ^ 2 := by
    rw [← Real.rpow_add_natCast hk0.ne']
    congr 1
    push_cast
    ring
  have h2 : C * (k : ℝ) ^ (2 * α + 4) * (1 - t) ≤ c / 2 * (k : ℝ) ^ (2 * α + 2) := by
    have h3 : C * ((k : ℝ) ^ 2 * (1 - t)) ≤ c / 2 := by
      refine (mul_le_mul_of_nonneg_left hkt hC.le).trans_eq ?_
      field_simp
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (2 * α + 2))
    rw [e]
    linear_combination this
  have := h1 k hk
  have := (le_abs_self _).trans (hmv.trans h2)
  linarith

end PolyInterp
