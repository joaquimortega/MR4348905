/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Zonal.Localized
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.RingTheory.Polynomial.Jacobi.Recurrence

/-!
# The partial sums and their limit

The sums `S_k = ∑_{j ≤ k} m_j R_j` are multiples of the Jacobi polynomials `P_k^{(α+1, α)}`. They
satisfy a formula of Mehler and Heine: `S_k(cos (z / k)) / S_k(1)` tends to
`J*_{α+1}(z) / J*_{α+1}(0)`. This is the one-variable part of the limit of Kroó and Lubinsky used in
the proof of Theorem 2. See `blueprint/B_zonal.md`.

## Implementation notes

* The identity `S_k = c_k P_k^{(α+1, α)}` is proved by induction on `k` with the contiguous
  relation `jacobi_succ_contiguous_left` and `zonalDim_succ`.
* In the limit, `P_k^{(α+1, α)}(1 - 2s) / P_k^{(α+1, α)}(1)` is expanded with
  `eval_one_add_two_mul_jacobi` (terms `s^i (1 - s)^{k - i}`), not as a hypergeometric sum.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

open Polynomial

variable {α : ℝ}

/-- `S_k(1) = ∑_{j ≤ k} m_j`. -/
private lemma eval_one_zonalSum_one_eq_sum (hα : -1 / 2 ≤ α) (k : ℕ) :
    (zonalSum α (fun _ ↦ 1) k).eval 1 = ∑ j ∈ Finset.range (k + 1), zonalDim α j := by
  rw [zonalSum, eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [eval_mul, eval_C, eval_one_zonal hα, one_mul, mul_one]

/-- `S_k(1) > 0`. -/
theorem eval_one_zonalSum_one_pos (hα : -1 / 2 ≤ α) (k : ℕ) :
    0 < (zonalSum α (fun _ ↦ 1) k).eval 1 := by
  rw [eval_one_zonalSum_one_eq_sum hα]
  exact Finset.sum_pos (fun j _ ↦ zonalDim_pos hα j) Finset.nonempty_range_add_one

/-- `|S_k| ≤ S_k(1)` on `[-1, 1]`. -/
theorem abs_eval_zonalSum_one_le (hα : -1 / 2 ≤ α) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(zonalSum α (fun _ ↦ 1) k).eval t| ≤ (zonalSum α (fun _ ↦ 1) k).eval 1 := by
  rw [eval_one_zonalSum_one_eq_sum hα, zonalSum, eval_finsetSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [eval_mul, eval_C, one_mul, abs_mul, abs_of_pos (zonalDim_pos hα j)]
  exact mul_le_of_le_one_right (zonalDim_pos hα j).le (abs_eval_zonal_le_one hα j ht)

/-- `(1 - t) S_k = a_k m_k R_k + a_{k+1} m_{k+1} R_{k+1}` with `|a_j| ≤ 1`. -/
private lemma one_sub_mul_abs_eval_le (hα : -1 / 2 ≤ α) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    (1 - t) * |(zonalSum α (fun _ ↦ 1) k).eval t| ≤ zonalDim α k + zonalDim α (k + 1) := by
  set b : ℕ → ℝ := fun j ↦ if j ≤ k then 1 else 0 with hb
  have hS : zonalSum α (fun _ ↦ 1) k = zonalSum α b k := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp only [hb, ite_eq_left (show j ≤ k by omega)]
  have hb0 : ∀ j, k < j → b j = 0 := fun j hj ↦ ite_eq_right (by omega)
  have h := congrArg (eval t) (one_sub_X_mul_zonalSum hα hb0)
  rw [eval_mul, eval_sub, eval_one, eval_X, ← hS] at h
  have hlow : ∀ j < k, zonalDiff α b j = 0 := by
    intro j hj
    rw [zonalDiff]
    split_ifs with h0
    · simp only [hb, ite_eq_left (Nat.zero_le k), ite_eq_left hk, sub_self]
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have hd : (2 * (j : ℝ) + 2 * α + 1) ≠ 0 := by linarith
      simp only [hb, ite_eq_left (show j ≤ k by omega), ite_eq_left (show j - 1 ≤ k by omega),
        ite_eq_left (show j + 1 ≤ k by omega), mul_one]
      rw [show (j : ℝ) + (j + 2 * α + 1) = 2 * j + 2 * α + 1 by ring, div_self hd, sub_self]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hak : |zonalDiff α b k| ≤ 1 := by
    have hd : 0 < 2 * (k : ℝ) + 2 * α + 1 := by linarith
    have e : zonalDiff α b k = (k + 2 * α + 1) / (2 * k + 2 * α + 1) := by
      simp only [zonalDiff, ite_eq_right (show k ≠ 0 by omega), hb, ite_eq_left le_rfl,
        ite_eq_left (show k - 1 ≤ k by omega), ite_eq_right (show ¬ k + 1 ≤ k by omega),
        mul_one, mul_zero, add_zero]
      rw [eq_div_iff hd.ne', sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
      ring
    rw [e, abs_of_nonneg (div_nonneg (by linarith) hd.le), div_le_one hd]
    linarith
  have hak1 : |zonalDiff α b (k + 1)| ≤ 1 := by
    have hd : 0 < 2 * ((k : ℝ) + 1) + 2 * α + 1 := by linarith
    have e : zonalDiff α b (k + 1) = -((k + 1) / (2 * ((k : ℝ) + 1) + 2 * α + 1)) := by
      simp only [zonalDiff, ite_eq_right (Nat.succ_ne_zero k), hb, Nat.add_sub_cancel,
        ite_eq_left le_rfl,
        ite_eq_right (show ¬ k + 1 ≤ k by omega), ite_eq_right (show ¬ k + 1 + 1 ≤ k by omega)]
      push_cast
      ring
    rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hd.le), div_le_one hd]
    linarith
  have hterm : ∀ j, |zonalDiff α b j| ≤ 1 →
      |(C (zonalDiff α b j * zonalDim α j) * zonal α j).eval t| ≤ zonalDim α j := by
    intro j hj
    rw [eval_mul, eval_C, abs_mul, abs_mul, abs_of_pos (zonalDim_pos hα j)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (zonalDim_pos hα j).le)
      (abs_eval_zonal_le_one hα j ht)).trans (mul_le_of_le_one_left (zonalDim_pos hα j).le hj)
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  rw [← abs_of_nonneg h1t, ← abs_mul, h, zonalSum, eval_finsetSum, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · exact (abs_add_le _ _).trans (add_le_add (hterm k hak) (hterm (k + 1) hak1))
  · intro j hj
    rw [hlow j (Finset.mem_range.1 hj), zero_mul, map_zero, zero_mul, eval_zero]

/-- Away from `t = 1` the partial sums are smaller than at `1` by a factor `1 / k`. -/
theorem exists_one_sub_mul_abs_eval_zonalSum_one_le (hα : -1 / 2 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      (1 - t) * |(zonalSum α (fun _ ↦ 1) k).eval t| ≤
        C / k * (zonalSum α (fun _ ↦ 1) k).eval 1 := by
  obtain ⟨A, hA, hm⟩ := exists_zonalDim_bounds hα
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 * α + 1 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by linarith
  refine ⟨2 * A * 3 ^ p * (A * 2 ^ (p + 1)), by positivity, fun k hk t ht ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have : (0 : ℝ) ≤ (k : ℝ) ^ p := by positivity
  -- the upper bound
  have hup : zonalDim α k + zonalDim α (k + 1) ≤ 2 * A * 3 ^ p * (k : ℝ) ^ p := by
    have h : ∀ j : ℕ, j ≤ k + 1 → zonalDim α j ≤ A * 3 ^ p * (k : ℝ) ^ p := by
      intro j hj
      refine (hm j).2.trans ?_
      rw [← hp, mul_assoc, ← Real.mul_rpow (by norm_num) hk0.le]
      have : (j : ℝ) ≤ k + 1 := by exact_mod_cast hj
      gcongr
      linarith
    linarith [h k (by omega), h (k + 1) le_rfl]
  -- the lower bound
  have hlow : (A * 2 ^ (p + 1))⁻¹ * (k : ℝ) ^ (p + 1) ≤ (zonalSum α (fun _ ↦ 1) k).eval 1 := by
    rw [eval_one_zonalSum_one_eq_sum hα]
    have hsub : Finset.Ico (k / 2) (k + 1) ⊆ Finset.range (k + 1) := fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact Finset.mem_range.2 hj.2
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun j _ _ ↦ (zonalDim_pos hα j).le)
    have hterm : ∀ j ∈ Finset.Ico (k / 2) (k + 1), A⁻¹ * ((k : ℝ) / 2) ^ p ≤ zonalDim α j := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      refine le_trans ?_ (hm j).1
      rw [← hp]
      have : (k : ℝ) ≤ 2 * j + 2 := by exact_mod_cast (show k ≤ 2 * j + 2 by omega)
      gcongr
      linarith
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ _ hterm)
    have hcard : (k : ℝ) / 2 ≤ (Finset.Ico (k / 2) (k + 1)).card := by
      rw [Nat.card_Ico, div_le_iff₀ two_pos]
      exact_mod_cast (show k ≤ (k + 1 - k / 2) * 2 by omega)
    rw [nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hcard (by positivity))
    rw [Real.rpow_add hk0, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_one,
      Real.div_rpow hk0.le zero_le_two]
    field_simp
  refine (one_sub_mul_abs_eval_le hα hk ht).trans (hup.trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlow (by positivity))
  rw [Real.rpow_add hk0, Real.rpow_one]
  have h2 : (2 : ℝ) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp

/-- The numbers `m_j` of the sphere of `ℝⁿ⁺¹`. -/
private lemma zonalDim_sphere {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    zonalDim ((n : ℝ) / 2 - 1) (j + 1) =
      (n + 2 * j + 1) * (n + j - 1).factorial / ((n - 1).factorial * (j + 1).factorial) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : -1 / 2 ≤ (n : ℝ) / 2 - 1 := by linarith
  have hf : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  induction j with
  | zero =>
    rw [zero_add, zonalDim_one hα, Nat.add_zero, Nat.factorial_one]
    push_cast
    field_simp
    ring
  | succ j ih =>
    have h := zonalDim_succ hα j
    rw [ih] at h
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have h1 : ((j : ℝ) + 2) * (j + ((n : ℝ) / 2 - 1) + 3 / 2) ≠ 0 := by
      have : 0 < (j : ℝ) + ((n : ℝ) / 2 - 1) + 3 / 2 := by linarith
      positivity
    rw [← eq_div_iff h1] at h
    rw [h, show n + (j + 1) - 1 = (n + j - 1) + 1 by omega, Nat.factorial_succ (n + j - 1),
      Nat.factorial_succ (j + 1)]
    have : ((n + j - 1 + 1 : ℕ) : ℝ) = n + j := by
      rw [show n + j - 1 + 1 = n + j by omega]; push_cast; ring
    push_cast [Nat.cast_mul]
    rw [show ((n + j - 1 : ℕ) : ℝ) = n + j - 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]
    have : (j : ℝ) * 2 + n + 1 ≠ 0 := by positivity
    have h3 : (j : ℝ) + ((n : ℝ) / 2 - 1) + 3 / 2 = (j * 2 + n + 1) / 2 := by ring
    rw [h3]
    field_simp
    ring

/-- The value at `1` for the parameter `n / 2 - 1` of the sphere of `ℝⁿ⁺¹`. -/
theorem eval_one_zonalSum_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (zonalSum ((n : ℝ) / 2 - 1) (fun _ ↦ 1) k).eval 1 =
      ((k + n).choose n : ℝ) + if k = 0 then 0 else ((k - 1 + n).choose n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : -1 / 2 ≤ (n : ℝ) / 2 - 1 := by linarith
  rw [eval_one_zonalSum_one_eq_sum hα]
  induction k with
  | zero => simp [zonalDim_zero hα]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
      zonalDim_sphere hn]
    have hnf : (n.factorial : ℝ) = n * (n - 1).factorial := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
    have hf : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hc : ∀ m : ℕ, ((m + n).choose n : ℝ) =
        (m + n).factorial / (n.factorial * m.factorial) := fun m ↦ by
      rw [Nat.cast_choose ℝ (Nat.le_add_left n m), Nat.add_sub_cancel]
    cases k with
    | zero =>
      simp only [zero_add, ite_eq_left, add_zero, Nat.choose_self, Nat.cast_one, Nat.cast_zero,
        mul_zero, Nat.factorial_one, mul_one]
      rw [mul_div_cancel_right₀ _ hf, add_comm 1 n, Nat.choose_succ_self_right]
      push_cast
      ring
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, hc, hc, hc,
        show m + 1 + 1 + n = (m + n) + 1 + 1 by omega, show m + 1 + n = (m + n) + 1 by omega,
        show n + (m + 1) - 1 = m + n by omega, Nat.factorial_succ (m + n + 1),
        Nat.factorial_succ (m + n), Nat.factorial_succ (m + 1), Nat.factorial_succ m, hnf]
      have hm : (m.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

/-- The power series of `J*_ν`. -/
theorem hasSum_besselStar (ν r : ℝ) :
    HasSum (fun j : ℕ ↦ (-1) ^ j * (r / 2) ^ (2 * j) /
      (2 ^ ν * (j.factorial * Real.Gamma (j + ν + 1)))) (besselStar ν r) := by
  have h := Complex.hasSum_re (Complex.hasSum_besselJEntire ν ((r : ℂ) ^ 2))
  have h2 : (2 : ℂ) ^ (ν : ℂ) = ((2 ^ ν : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num)]; norm_num
  have e : (Complex.besselJEntire ν ((r : ℂ) ^ 2)).re = besselStar ν r := by
    rw [Complex.besselJEntire_def, besselStar,
      show -(r : ℂ) ^ 2 / 4 = -((r : ℂ) / 2) ^ 2 by ring, h2,
      Complex.div_ofReal_re, Real.rpow_neg (by norm_num)]
    ring
  rw [e] at h
  refine h.congr_fun fun j ↦ ?_
  have : (-(r : ℂ) ^ 2 / 4) ^ j / (2 ^ (ν : ℂ) * j.factorial * Complex.Gamma (ν + j + 1)) =
      (((-1) ^ j * (r / 2) ^ (2 * j) /
        (2 ^ ν * (j.factorial * Real.Gamma (j + ν + 1))) : ℝ) : ℂ) := by
    rw [h2, show (ν : ℂ) + j + 1 = ((j + ν + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
    push_cast
    rw [pow_mul, ← mul_pow, mul_assoc]; congr 2; ring
  rw [this, Complex.ofReal_re]

/-- The value `J*_ν(0) = 1 / (2^ν Γ(ν + 1))`. -/
private lemma besselStar_zero_eq (ν : ℝ) :
    besselStar ν 0 = 1 / (2 ^ ν * Real.Gamma (ν + 1)) := by
  have h1 : HasSum (fun j : ℕ ↦ (-1) ^ j * ((0 : ℝ) / 2) ^ (2 * j) /
      (2 ^ ν * (j.factorial * Real.Gamma (j + ν + 1)))) (1 / (2 ^ ν * Real.Gamma (ν + 1))) := by
    convert hasSum_single (0 : ℕ) fun j hj ↦ ?_ using 1
    · simp
    · rw [zero_div, zero_pow (by omega)]
      simp
  exact (hasSum_besselStar ν 0).unique h1

/-- `J*_ν(0) > 0`. -/
theorem besselStar_zero_pos {ν : ℝ} (hν : 0 ≤ ν) : 0 < besselStar ν 0 := by
  rw [besselStar_zero_eq]
  have := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  positivity

/-- `J*_ν` is continuous. -/
theorem continuous_besselStar (ν : ℝ) : Continuous (besselStar ν) := by
  unfold besselStar
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  have h : Continuous (Complex.regularizedHGFun 0 {(ν : ℂ) + 1}) :=
    continuous_iff_continuousAt.2 fun z ↦
      (Complex.analyticOnNhd_regularizedHGFun_zero z (mem_univ z)).continuousAt
  exact h.comp (by fun_prop)

/-- The Bessel function `J_ν` on the positive axis is `r^ν J*_ν(r)`. -/
theorem besselJ_eq_rpow_mul_besselStar (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    Complex.besselJ ν r = ((r ^ ν * besselStar ν r : ℝ) : ℂ) := by
  have h := Complex.hasSum_besselJ (ν : ℂ) (r : ℂ)
  have h' := Complex.hasSum_ofReal.2 ((hasSum_besselStar ν r).mul_left (r ^ ν))
  refine h.unique (h'.congr_fun fun j ↦ ?_)
  have h2 : (0 : ℝ) < r / 2 := by positivity
  have e : ((r : ℂ) / 2) ^ (2 * (j : ℂ) + ν) =
      (((r / 2) ^ (2 * j) * (r ^ ν / 2 ^ ν) : ℝ) : ℂ) := by
    rw [show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; ring,
      show 2 * (j : ℂ) + ν = ((2 * j + ν : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h2.le, Real.rpow_add h2, ← Real.div_rpow hr.le (by norm_num),
      show (2 : ℝ) * j = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [e, show (j : ℂ) + ν + 1 = ((j + ν + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  push_cast
  ring

/-- `Γ(x) (x)_i = Γ(x + i)` for `x > 0`. -/
theorem gamma_mul_ascPochhammer_eval {x : ℝ} (hx : 0 < x) (i : ℕ) :
    Real.Gamma x * (ascPochhammer ℝ i).eval x = Real.Gamma (x + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : x + i ≠ 0 := by positivity
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one h, mul_comm]

/-- `P_k^{(α+1, α)}(1) = (α + 2)_k / k!`. -/
private lemma eval_one_jacobi_add_one (α : ℝ) (k : ℕ) :
    (jacobi (α + 1) α k).eval 1 = (ascPochhammer ℝ k).eval (α + 2) / k.factorial := by
  rw [eval_one_jacobi, ← eval_eq_smeval, Rat.smul_def, show α + 1 + 1 = α + 2 by ring]
  push_cast
  ring

/-- The partial sums are positive multiples of `P_k^{(α+1, α)}`. -/
private lemma exists_zonalSum_one_eq_jacobi (hα : -1 / 2 ≤ α) (k : ℕ) :
    ∃ c : ℝ, zonalSum α (fun _ ↦ 1) k = C c * jacobi (α + 1) α k := by
  set P : ℕ → ℝ := fun j ↦ (jacobi α α j).eval 1 with hP
  have hP0 : ∀ j, 0 < P j := by
    intro j
    simp only [hP, eval_one_jacobi, ← eval_eq_smeval, Rat.smul_def]
    have := ascPochhammer_pos j (α + 1) (by linarith)
    push_cast
    positivity
  have hPsucc : ∀ j : ℕ, P (j + 1) = P j * (α + 1 + j) / (j + 1) := by
    intro j
    simp only [hP, eval_one_jacobi, ← eval_eq_smeval, Rat.smul_def, ascPochhammer_succ_eval,
      Nat.factorial_succ]
    push_cast
    field_simp
  set c : ℕ → ℝ := fun j ↦
    zonalDim α (j + 1) * (j + α + 1) / (P (j + 1) * (2 * j + 2 * α + 3)) with hc
  have hd : ∀ j : ℕ, 0 < 2 * (j : ℝ) + 2 * α + 3 := fun j ↦ by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  have ha : ∀ j : ℕ, 0 < (j : ℝ) + α + 1 := fun j ↦ by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  have hcsucc : ∀ j : ℕ, c (j + 1) =
      zonalDim α (j + 1) * (j + 2 * α + 2) / (P (j + 1) * (2 * j + 2 * α + 3)) := by
    intro j
    have h := zonalDim_succ hα j
    have h1 := (hP0 (j + 1)).ne'
    have h2 := (hd j).ne'
    have h3 := (hd (j + 1)).ne'
    have h4 := (ha (j + 1)).ne'
    have h5 : (j : ℝ) + 2 ≠ 0 := by positivity
    push_cast at h3 h4
    simp only [hc]
    rw [hPsucc (j + 1)]
    push_cast
    rw [show α + 1 + ((j : ℝ) + 1) = j + 1 + α + 1 by ring,
      show (j : ℝ) + 1 + 1 = j + 2 by ring]
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = j + α + 3 / 2 := ⟨_, rfl⟩
    have hE0 : E ≠ 0 := fun h0 ↦ h2 (by linarith)
    have hE1 : E + 1 ≠ 0 := fun h0 ↦ h3 (by linarith)
    have e : zonalDim α (j + 2) =
        zonalDim α (j + 1) * ((E + 1) * (j + 2 * α + 2)) / ((j + 2) * E) := by
      rw [eq_div_iff (mul_ne_zero h5 hE0), hE, h]; ring
    rw [show 2 * ((j : ℝ) + 1) + 2 * α + 3 = 2 * (E + 1) by rw [hE]; ring,
      show 2 * (j : ℝ) + 2 * α + 3 = 2 * E by rw [hE]; ring, e]
    field_simp
  refine ⟨c k, ?_⟩
  induction k with
  | zero =>
    have h1 : c 0 = 1 := by
      have e : P 1 = α + 1 := by
        rw [hPsucc 0]; simp [hP]
      have h2 : (2 * α + 3) ≠ 0 := by linarith
      have h3 : α + 1 ≠ 0 := by linarith
      simp only [hc, zero_add, zonalDim_one hα, e, Nat.cast_zero, mul_zero]
      field_simp
    simp [zonalSum, h1, zonalDim_zero hα, zonal]
  | succ k ih =>
    have hrec := jacobi_succ_contiguous_left α α k
    have hS : zonalSum α (fun _ ↦ 1) (k + 1) =
        zonalSum α (fun _ ↦ 1) k + C (zonalDim α (k + 1)) * zonal α (k + 1) := by
      rw [zonalSum, Finset.sum_range_succ, one_mul, ← zonalSum]
    set m := zonalDim α (k + 1) / (P (k + 1) * (2 * k + 2 * α + 3)) with hm
    have e1 : c k = m * (k + 1 + α) := by simp only [hc, hm]; ring
    have e2 : c (k + 1) = m * (k + α + α + 2) := by rw [hcsucc, hm]; ring
    have e3 : C (zonalDim α (k + 1)) * zonal α (k + 1) =
        C m * (C (2 * k + α + α + 3) * jacobi α α (k + 1)) := by
      rw [zonal, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      refine congrArg (fun x : ℝ ↦ C x * jacobi α α (k + 1)) ?_
      have : P (k + 1) ≠ 0 := (hP0 (k + 1)).ne'
      have h2 := (hd k).ne'
      change zonalDim α (k + 1) * (P (k + 1))⁻¹ = m * (2 * k + α + α + 3)
      rw [hm, show 2 * (k : ℝ) + α + α + 3 = 2 * k + 2 * α + 3 by ring, div_mul_eq_mul_div,
        mul_div_mul_right _ _ h2, div_eq_mul_inv]
    rw [hS, ih, e3, hrec, e1, e2, map_mul, map_mul]
    ring

/-- The terms of `P_k^{(α+1, α)}(1 - 2s) / P_k^{(α+1, α)}(1)`. -/
private def mhTerm (α s : ℝ) (k i : ℕ) : ℝ :=
  (k.descFactorial i : ℝ) * (ascPochhammer ℝ i).eval (α + k - i + 1) /
    ((ascPochhammer ℝ i).eval (α + 2) * i.factorial) * (-s) ^ i * (1 - s) ^ (k - i)

/-- The expansion of `P_k^{(α+1, α)}(1 - 2s) / P_k^{(α+1, α)}(1)` in powers of `s`. -/
private lemma eval_jacobi_div_eq_tsum (hα : -1 / 2 ≤ α) (k : ℕ) (s : ℝ) :
    (jacobi (α + 1) α k).eval (1 - 2 * s) / (jacobi (α + 1) α k).eval 1 =
      ∑' i, mhTerm α s k i := by
  have h2 : (0 : ℝ) < α + 2 := by linarith
  rw [tsum_eq_sum (s := Finset.range (k + 1)) fun i hi ↦ by
      rw [mhTerm, Nat.descFactorial_of_lt (by simpa using hi)]; simp,
    show 1 - 2 * s = 1 + 2 * (-s) by ring, eval_one_add_two_mul_jacobi, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hsplit : (ascPochhammer ℝ k).eval (α + 2) =
      (ascPochhammer ℝ i).eval (α + 2) * (ascPochhammer ℝ (k - i)).eval (α + 2 + i) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hik]
    rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]
  have hfac : (k.factorial : ℝ) = (k - i).factorial * k.descFactorial i := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hik).symm
  have h3 := (ascPochhammer_pos i _ h2).ne'
  have h4 := (ascPochhammer_pos (k - i) (α + 2 + i) (by positivity)).ne'
  have h5 : (k.descFactorial i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 hik))
  rw [eval_one_jacobi_add_one, jacobiCoeff_def, ← eval_eq_smeval, ← eval_eq_smeval,
    Rat.smul_def, mhTerm, hsplit, hfac,
    show α + ((k - i : ℕ) : ℝ) + 1 = α + k - i + 1 by rw [Nat.cast_sub hik]; ring,
    show α + 1 + (i : ℝ) + 1 = α + 2 + i by ring, ← sub_eq_add_neg]
  push_cast
  field_simp

/-- `|(1 + x)^m - 1| ≤ e^{m |x|} - 1`. -/
private lemma abs_one_add_pow_sub_one_le (x : ℝ) (m : ℕ) :
    |(1 + x) ^ m - 1| ≤ Real.exp (m * |x|) - 1 := by
  have h : |(1 + x) ^ m - 1| ≤ (1 + |x|) ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e : (1 + x) ^ (m + 1) - 1 = ((1 + x) ^ m - 1) * (1 + x) + x := by ring
      have h1 : |1 + x| ≤ 1 + |x| := (abs_add_le _ _).trans (by simp)
      have h2 : (0 : ℝ) ≤ (1 + |x|) ^ m - 1 := (abs_nonneg _).trans ih
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      refine (add_le_add (mul_le_mul ih h1 (abs_nonneg _) h2) le_rfl).trans (le_of_eq ?_)
      ring
  refine h.trans (sub_le_sub_right ?_ 1)
  rw [Real.exp_natCast_mul, add_comm]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) m

/-- The limit of a term, when `k² s → w`. -/
private lemma tendsto_mhTerm {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) {s : ι → ℝ} {w : ℝ}
    (hs : Tendsto (fun j ↦ (κ j : ℝ) ^ 2 * s j) l (𝓝 w)) (i : ℕ) :
    Tendsto (fun j ↦ mhTerm α (s j) (κ j) i) l
      (𝓝 ((-w) ^ i / ((ascPochhammer ℝ i).eval (α + 2) * i.factorial))) := by
  have hk : Tendsto (fun j ↦ (κ j : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hκ
  have hinv : Tendsto (fun j ↦ (κ j : ℝ)⁻¹) l (𝓝 0) := hk.inv_tendsto_atTop
  have hks : Tendsto (fun j ↦ (κ j : ℝ) * s j) l (𝓝 0) := by
    have h := hs.mul hinv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hk.eventually_gt_atTop 0] with j hj
    field_simp
  have hpow : Tendsto (fun j ↦ (1 - s j) ^ (κ j - i)) l (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h : Tendsto (fun j ↦ Real.exp (|(κ j : ℝ) * s j|) - 1) l (𝓝 0) := by
      have h := ((Real.continuous_exp.tendsto _).comp hks.abs).sub_const 1
      rwa [abs_zero, Real.exp_zero, sub_self] at h
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) h
    rw [Real.norm_eq_abs, sub_eq_add_neg (1 : ℝ)]
    refine (abs_one_add_pow_sub_one_le _ _).trans ?_
    rw [abs_neg, abs_mul, Nat.abs_cast]
    gcongr
    exact Nat.sub_le _ _
  -- the product of the two rising factorials and of `s ^ i`
  have hfac : ∀ m : ℕ, m ≤ i → Tendsto (fun j ↦ ((κ j).descFactorial m : ℝ) / (κ j) ^ m) l
      (𝓝 1) := by
    intro m _
    induction m with
    | zero => simpa using tendsto_const_nhds
    | succ m ih =>
      have h1 : Tendsto (fun j ↦ 1 - m * (κ j : ℝ)⁻¹) l (𝓝 1) := by
        have h := (hinv.const_mul (m : ℝ)).const_sub 1
        rwa [mul_zero, sub_zero] at h
      have h := h1.mul (ih (by omega))
      rw [one_mul] at h
      refine h.congr' ?_
      filter_upwards [hκ.eventually_ge_atTop (m + 1)] with j hj
      have h0 : (κ j : ℝ) ≠ 0 := by exact_mod_cast (show κ j ≠ 0 by omega)
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ]
      field_simp
  have hasc : ∀ m : ℕ, Tendsto
      (fun j ↦ (ascPochhammer ℝ m).eval (α + κ j - i + 1) / (κ j : ℝ) ^ m) l (𝓝 1) := by
    intro m
    induction m with
    | zero => simpa using tendsto_const_nhds
    | succ m ih =>
      have h1 : Tendsto (fun j ↦ 1 + (α - i + 1 + m) * (κ j : ℝ)⁻¹) l (𝓝 1) := by
        have h := (hinv.const_mul (α - i + 1 + m)).const_add 1
        rwa [mul_zero, add_zero] at h
      have h := ih.mul h1
      rw [one_mul] at h
      refine h.congr' ?_
      filter_upwards [hk.eventually_gt_atTop 0] with j hj
      rw [ascPochhammer_succ_eval, pow_succ]
      field_simp
      ring
  have h := ((((hfac i le_rfl).mul (hasc i)).mul (hs.neg.pow i)).mul hpow).div_const
    ((ascPochhammer ℝ i).eval (α + 2) * i.factorial)
  rw [one_mul, one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hk.eventually_gt_atTop 0] with j hj
  have : (κ j : ℝ) ≠ 0 := hj.ne'
  have e : (-((κ j : ℝ) ^ 2 * s j)) ^ i = (κ j : ℝ) ^ i * (κ j : ℝ) ^ i * (-s j) ^ i := by
    rw [← mul_pow, ← mul_pow]; ring
  rw [mhTerm, e]
  field_simp

/-- The domination of the terms. -/
private lemma norm_mhTerm_le (hα : -1 / 2 ≤ α) {s M : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hs : (k : ℝ) ^ 2 * |s| ≤ M) (i : ℕ) :
    ‖mhTerm α s k i‖ ≤ Real.exp M * ((M * (|α| + 2)) ^ i / i.factorial) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : 0 ≤ M := le_trans (by positivity) hs
  rcases lt_or_ge k i with hik | hik
  · rw [mhTerm, Nat.descFactorial_of_lt hik]
    simp only [Nat.cast_zero, zero_mul, zero_div, norm_zero]
    positivity
  have : (0 : ℝ) < α + 2 := by linarith
  have hbase : (0 : ℝ) < α + k - i + 1 := by
    have : (i : ℝ) ≤ k := by exact_mod_cast hik
    linarith
  have hden : 1 ≤ (ascPochhammer ℝ i).eval (α + 2) := by
    have : ∀ m : ℕ, 1 ≤ (ascPochhammer ℝ m).eval (α + 2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [ascPochhammer_succ_eval]
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        exact one_le_mul_of_one_le_of_one_le ih (by linarith)
    exact this i
  have hasc : (ascPochhammer ℝ i).eval (α + k - i + 1) ≤ (k + |α| + 1) ^ i := by
    have : ∀ m : ℕ, m ≤ i → (ascPochhammer ℝ m).eval (α + k - i + 1) ≤ (k + |α| + 1) ^ m := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [ascPochhammer_succ_eval, pow_succ]
        have : (m : ℝ) + 1 ≤ i := by exact_mod_cast hm
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        exact mul_le_mul (ih (by omega)) (by linarith [le_abs_self α]) (by linarith)
          (by positivity)
    exact this i le_rfl
  have hasc0 := (ascPochhammer_pos i _ hbase).le
  have hdesc : ((k.descFactorial i : ℕ) : ℝ) ≤ (k : ℝ) ^ i := by
    exact_mod_cast Nat.descFactorial_le_pow k i
  have hprod : (k : ℝ) ^ i * (k + |α| + 1) ^ i * |s| ^ i ≤ (M * (|α| + 2)) ^ i := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ i
    have h3 : (k : ℝ) + |α| + 1 ≤ k * (|α| + 2) := by
      nlinarith [abs_nonneg α]
    calc (k : ℝ) * (k + |α| + 1) * |s| ≤ k * (k * (|α| + 2)) * |s| := by gcongr
      _ = (k : ℝ) ^ 2 * |s| * (|α| + 2) := by ring
      _ ≤ M * (|α| + 2) := by gcongr
  have hpow : |(1 - s) ^ (k - i)| ≤ Real.exp M := by
    have hks : (k : ℝ) * |s| ≤ M := le_trans (by
      gcongr; exact le_self_pow₀ hk1 two_ne_zero) hs
    rw [abs_pow]
    have h1 : |1 - s| ≤ Real.exp |s| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one, add_comm]
      exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 _).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    refine le_trans ?_ hks
    gcongr
    exact Nat.sub_le _ _
  have hfac : (0 : ℝ) < i.factorial := by positivity
  rw [mhTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_mul,
    abs_of_nonneg hasc0, abs_of_nonneg (le_trans zero_le_one hden), Nat.abs_cast, Nat.abs_cast,
    abs_pow (-s), abs_neg, mul_comm (Real.exp M)]
  refine mul_le_mul ?_ hpow (abs_nonneg _) (by positivity)
  rw [div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ hfac (le_mul_of_one_le_left hfac.le hden)
  refine le_trans ?_ hprod
  gcongr

/-- The series of `J*_ν(z) / J*_ν(0)`. -/
private lemma hasSum_besselStar_div {ν : ℝ} (hν : 0 ≤ ν) (z : ℝ) :
    HasSum (fun i : ℕ ↦ (-(z ^ 2 / 4)) ^ i /
      ((ascPochhammer ℝ i).eval (ν + 1) * i.factorial)) (besselStar ν z / besselStar ν 0) := by
  refine ((hasSum_besselStar ν z).div_const (besselStar ν 0)).congr_fun fun i ↦ ?_
  have h1 : (0 : ℝ) < ν + 1 := by linarith
  have hΓ : Real.Gamma (i + ν + 1) = Real.Gamma (ν + 1) * (ascPochhammer ℝ i).eval (ν + 1) := by
    rw [gamma_mul_ascPochhammer_eval h1]; congr 1; ring
  have h2 := (Real.Gamma_pos_of_pos h1).ne'
  have h3 := (ascPochhammer_pos i _ h1).ne'
  have h4 : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [besselStar_zero_eq, hΓ, pow_mul, neg_pow, div_pow z]
  norm_num
  field_simp

/-- **The formula of Mehler and Heine** for the partial sums, along any filter. -/
theorem tendsto_eval_zonalSum_one (hα : -1 / 2 ≤ α) {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) {t : ι → ℝ} {z : ℝ}
    (ht : Tendsto (fun i ↦ 2 * (κ i : ℝ) ^ 2 * (1 - t i)) l (𝓝 (z ^ 2))) :
    Tendsto (fun i ↦ (zonalSum α (fun _ ↦ 1) (κ i)).eval (t i) /
        (zonalSum α (fun _ ↦ 1) (κ i)).eval 1) l
      (𝓝 (besselStar (α + 1) z / besselStar (α + 1) 0)) := by
  set s : ι → ℝ := fun i ↦ (1 - t i) / 2 with hs
  have hw : Tendsto (fun j ↦ (κ j : ℝ) ^ 2 * s j) l (𝓝 (z ^ 2 / 4)) :=
    (ht.div_const 4).congr fun j ↦ by simp only [hs]; ring
  have hquot : ∀ j, (zonalSum α (fun _ ↦ 1) (κ j)).eval (t j) /
      (zonalSum α (fun _ ↦ 1) (κ j)).eval 1 = ∑' i, mhTerm α (s j) (κ j) i := by
    intro j
    obtain ⟨c, hc⟩ := exists_zonalSum_one_eq_jacobi hα (κ j)
    have hc0 : c ≠ 0 := fun h ↦ by
      have := eval_one_zonalSum_one_pos hα (κ j)
      rw [hc, h, map_zero, zero_mul, eval_zero] at this
      exact lt_irrefl _ this
    rw [hc, eval_mul, eval_mul, eval_C, eval_C, mul_div_mul_left _ _ hc0,
      ← eval_jacobi_div_eq_tsum hα, show 1 - 2 * s j = t j by simp only [hs]; ring]
  simp only [hquot]
  have hν : (0 : ℝ) ≤ α + 1 := by linarith
  have hlim := (hasSum_besselStar_div hν z).tsum_eq
  rw [show α + 1 + 1 = α + 2 by ring] at hlim
  rw [← hlim]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun i ↦ Real.exp (z ^ 2 / 4 + 1) *
      (((z ^ 2 / 4 + 1) * (|α| + 2)) ^ i / i.factorial))
    ((Real.summable_pow_div_factorial _).mul_left _) (fun i ↦ tendsto_mhTerm hκ hw i) ?_
  have hM : ∀ᶠ j in l, (κ j : ℝ) ^ 2 * |s j| ≤ z ^ 2 / 4 + 1 := by
    have h := hw.abs
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ z ^ 2 / 4)] at h
    filter_upwards [h.eventually_le_const (lt_add_one _)] with j hj
    rwa [abs_mul, abs_pow, Nat.abs_cast] at hj
  filter_upwards [hM, hκ.eventually_ge_atTop 1] with j hj hj1 i
  exact norm_mhTerm_le hα hj1 hj i

end PolyInterp
