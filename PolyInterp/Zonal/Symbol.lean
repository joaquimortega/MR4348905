/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Symbols and difference operators

A family of sequences `b k`, `k ≥ 1`, is a *symbol of order* `s` if its `l`-th forward
differences are `O(k^{-s-l})`, it is constant on the indices `j ≤ k - c`, it vanishes for
`j ≥ 2k + c` (and also for `j ≤ k - c` if `s ≥ 1`). The class is stable under differences and
shifts, and multiplication by `1 / ((j + κ) … (j + r + κ))` raises the order by `r + 1`. The cut-off
sequences `φ((j + i) / k)` are symbols of order `0`. See `blueprint/B_zonal.md`, "Localization".
-/

open scoped ContDiff fwdDiff

@[expose] public section

namespace PolyInterp

/-- `b` is a symbol of order `s`, with margin `c`. -/
structure IsSymbol (s c : ℕ) (b : ℕ → ℕ → ℝ) : Prop where
  /-- The `l`-th differences are `O(k^{-s-l})`. -/
  bound : ∀ l : ℕ, ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ,
    |(Δ_[1])^[l] (b k) j| ≤ C / (k : ℝ) ^ (s + l)
  /-- The sequence is constant up to `k - c`. -/
  flat : ∀ k j : ℕ, 1 ≤ k → j + c ≤ k → b k (j + 1) = b k j
  /-- The sequence vanishes from `2k + c` on. -/
  supp : ∀ k j : ℕ, 1 ≤ k → 2 * k + c ≤ j → b k j = 0
  /-- A symbol of positive order vanishes up to `k - c`. -/
  low : 1 ≤ s → ∀ k j : ℕ, 1 ≤ k → j + c ≤ k → b k j = 0

/-- The sequence shifted to the right, with the value `0` at `0`. -/
def shiftPrev (f : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else f (j - 1)

/-- The weight `1 / ((j + κ) (j + 1 + κ) … (j + r + κ))`. -/
noncomputable def symbolWeight (r : ℕ) (κ : ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range (r + 1), ((j : ℝ) + i + κ))⁻¹

/-- The `l`-th difference of a bounded sequence is bounded. -/
lemma abs_fwdDiff_iter_le_two_pow {f : ℕ → ℝ} {B : ℝ} (hf : ∀ j, |f j| ≤ B) (l j : ℕ) :
    |(Δ_[1])^[l] f j| ≤ 2 ^ l * B := by
  induction l generalizing j with
  | zero => simpa using hf j
  | succ l ih =>
    rw [Function.iterate_succ_apply', fwdDiff, pow_succ]
    exact (abs_sub _ _).trans (by linarith [ih (j + 1), ih j])

namespace IsSymbol

variable {s c : ℕ} {b b' : ℕ → ℕ → ℝ}

/-- A symbol is uniformly bounded. -/
lemma exists_abs_le (hb : IsSymbol s c b) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k, 1 ≤ k → ∀ j, |b k j| ≤ B := by
  obtain ⟨C, hC⟩ := hb.bound 0
  refine ⟨|C|, abs_nonneg _, fun k hk j ↦ (hC k hk j).trans ?_⟩
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (s + 0) := one_le_pow₀ (by exact_mod_cast hk)
  exact (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (div_le_self (abs_nonneg C) h1)

/-- It suffices to estimate the differences for large `k` if the family is uniformly bounded. -/
lemma of_eventually {B : ℝ} (hB : ∀ k, 1 ≤ k → ∀ j, |b k j| ≤ B)
    (flat : ∀ k j : ℕ, 1 ≤ k → j + c ≤ k → b k (j + 1) = b k j)
    (supp : ∀ k j : ℕ, 1 ≤ k → 2 * k + c ≤ j → b k j = 0)
    (low : 1 ≤ s → ∀ k j : ℕ, 1 ≤ k → j + c ≤ k → b k j = 0)
    (h : ∀ l : ℕ, ∃ (K : ℕ) (C : ℝ), ∀ k : ℕ, K ≤ k → 1 ≤ k → ∀ j : ℕ,
      |(Δ_[1])^[l] (b k) j| ≤ C / (k : ℝ) ^ (s + l)) : IsSymbol s c b := by
  refine ⟨fun l ↦ ?_, flat, supp, low⟩
  obtain ⟨K, C, hC⟩ := h l
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 le_rfl 0)
  refine ⟨max C (2 ^ l * B * (K : ℝ) ^ (s + l)), fun k hk j ↦ ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) ^ (s + l) := pow_pos (by exact_mod_cast hk) _
  rcases le_or_gt K k with hK | hK
  · exact (hC k hK hk j).trans (div_le_div_of_nonneg_right (le_max_left _ _) hkpos.le)
  refine (abs_fwdDiff_iter_le_two_pow (hB k hk) l j).trans ?_
  rw [le_div_iff₀ hkpos]
  refine le_trans ?_ (le_max_right _ _)
  gcongr

/-- The margin may be enlarged. -/
lemma mono (hb : IsSymbol s c b) {c' : ℕ} (hc : c ≤ c') : IsSymbol s c' b :=
  ⟨hb.bound, fun k j hk h ↦ hb.flat k j hk (by omega), fun k j hk h ↦ hb.supp k j hk (by omega),
    fun hs k j hk h ↦ hb.low hs k j hk (by omega)⟩

/-- The difference of a symbol has one order more. -/
lemma fwdDiff (hb : IsSymbol s c b) : IsSymbol (s + 1) (c + 1) fun k ↦ Δ_[1] (b k) := by
  have h0 : ∀ k j : ℕ, 1 ≤ k → j + c ≤ k → Δ_[1] (b k) j = 0 := fun k j hk h ↦ by
    simp [_root_.fwdDiff, hb.flat k j hk h]
  refine ⟨fun l ↦ ?_, fun k j hk h ↦ ?_, fun k j hk h ↦ ?_,
    fun _ k j hk h ↦ h0 k j hk (by omega)⟩
  · obtain ⟨C, hC⟩ := hb.bound (l + 1)
    refine ⟨C, fun k hk j ↦ ?_⟩
    rw [← Function.iterate_succ_apply, show s + 1 + l = s + (l + 1) by omega]
    exact hC k hk j
  · rw [h0 k (j + 1) hk (by omega), h0 k j hk (by omega)]
  · simp [_root_.fwdDiff, hb.supp k j hk (by omega), hb.supp k (j + 1) hk (by omega)]

/-- A shift to the left preserves the order. -/
lemma shiftSucc (hb : IsSymbol s c b) : IsSymbol s (c + 1) fun k j ↦ b k (j + 1) := by
  refine ⟨fun l ↦ ?_, fun k j hk h ↦ hb.flat k (j + 1) hk (by omega),
    fun k j hk h ↦ hb.supp k (j + 1) hk (by omega),
    fun hs k j hk h ↦ hb.low hs k (j + 1) hk (by omega)⟩
  obtain ⟨C, hC⟩ := hb.bound l
  refine ⟨C, fun k hk j ↦ ?_⟩
  rw [fwdDiff_iter_comp_add]
  exact hC k hk (j + 1)

/-- A shift to the right preserves a positive order. -/
lemma shiftPrev (hb : IsSymbol s c b) (hs : 1 ≤ s) :
    IsSymbol s (c + 1) fun k ↦ PolyInterp.shiftPrev (b k) := by
  have h0 : ∀ k j : ℕ, 1 ≤ k → j ≤ k - c → c ≤ k → PolyInterp.shiftPrev (b k) j = 0 := by
    intro k j hk h hc
    rw [PolyInterp.shiftPrev]
    split_ifs with hj
    · rfl
    exact hb.low hs k (j - 1) hk (by omega)
  obtain ⟨B, hB0, hB⟩ := hb.exists_abs_le
  refine of_eventually (B := B) (fun k hk j ↦ ?_) (fun k j hk h ↦ ?_) (fun k j hk h ↦ ?_)
    (fun _ k j hk h ↦ h0 k j hk (by omega) (by omega)) fun l ↦ ?_
  · rw [PolyInterp.shiftPrev]
    split_ifs
    · simpa using hB0
    exact hB k hk _
  · rw [h0 k (j + 1) hk (by omega) (by omega), h0 k j hk (by omega) (by omega)]
  · rw [PolyInterp.shiftPrev, ite_eq_right (by omega)]
    exact hb.supp k (j - 1) hk (by omega)
  obtain ⟨C, hC⟩ := hb.bound l
  refine ⟨l + c, max C 0, fun k hK hk j ↦ ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) ^ (s + l) := pow_pos (by exact_mod_cast hk) _
  rcases j with _ | j
  · rw [fwdDiff_iter_eq_sum_shift, Finset.sum_eq_zero, abs_zero]
    · exact div_nonneg (le_max_right _ _) hkpos.le
    intro i hi
    have hil := Finset.mem_range_succ_iff.1 hi
    rw [h0 k (0 + i • 1) hk (by rw [smul_eq_mul]; omega) (by omega), smul_zero]
  have e : (fun x ↦ PolyInterp.shiftPrev (b k) (x + 1)) = b k := by
    funext x
    simp [PolyInterp.shiftPrev]
  rw [← fwdDiff_iter_comp_add, e]
  exact (hC k hk j).trans (div_le_div_of_nonneg_right (le_max_left _ _) hkpos.le)

/-- The sum of two symbols. -/
lemma add (hb : IsSymbol s c b) (hb' : IsSymbol s c b') :
    IsSymbol s c fun k j ↦ b k j + b' k j := by
  refine ⟨fun l ↦ ?_, fun k j hk h ↦ by rw [hb.flat k j hk h, hb'.flat k j hk h],
    fun k j hk h ↦ by rw [hb.supp k j hk h, hb'.supp k j hk h, add_zero],
    fun hs k j hk h ↦ by rw [hb.low hs k j hk h, hb'.low hs k j hk h, add_zero]⟩
  obtain ⟨C, hC⟩ := hb.bound l
  obtain ⟨C', hC'⟩ := hb'.bound l
  refine ⟨C + C', fun k hk j ↦ ?_⟩
  rw [show (fun j ↦ b k j + b' k j) = b k + b' k from rfl, fwdDiff_iter_add, add_div]
  exact (abs_add_le _ _).trans (add_le_add (hC k hk j) (hC' k hk j))

/-- A multiple of a symbol. -/
lemma const_mul (hb : IsSymbol s c b) (a : ℝ) : IsSymbol s c fun k j ↦ a * b k j := by
  refine ⟨fun l ↦ ?_, fun k j hk h ↦ by rw [hb.flat k j hk h],
    fun k j hk h ↦ by rw [hb.supp k j hk h, mul_zero],
    fun hs k j hk h ↦ by rw [hb.low hs k j hk h, mul_zero]⟩
  obtain ⟨C, hC⟩ := hb.bound l
  refine ⟨|a| * C, fun k hk j ↦ ?_⟩
  rw [show (fun j ↦ a * b k j) = a • b k from rfl, fwdDiff_iter_const_smul, Pi.smul_apply,
    smul_eq_mul, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC k hk j) (abs_nonneg a)

end IsSymbol

section Weight

variable {κ : ℝ}

/-- The difference of the weights. -/
lemma symbolWeight_succ_sub (hκ : 0 ≤ κ) (r : ℕ) {j : ℕ} (hj : (j : ℝ) + κ ≠ 0) :
    symbolWeight r κ (j + 1) - symbolWeight r κ j = -(r + 1) * symbolWeight (r + 1) κ j := by
  set P := ∏ i ∈ Finset.range r, ((j : ℝ) + 1 + i + κ) with hP
  have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ by positivity
  have h1 : (j : ℝ) + r + 1 + κ ≠ 0 := by positivity
  have e1 : ∏ i ∈ Finset.range (r + 1), ((j : ℝ) + i + κ) = P * (j + κ) := by
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, hP]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  have e2 : ∏ i ∈ Finset.range (r + 1), (((j + 1 : ℕ) : ℝ) + i + κ) = P * (j + r + 1 + κ) := by
    rw [Finset.prod_range_succ, hP]
    push_cast
    ring
  have e3 : ∏ i ∈ Finset.range (r + 1 + 1), ((j : ℝ) + i + κ) =
      P * (j + κ) * (j + r + 1 + κ) := by
    rw [Finset.prod_range_succ, e1]
    push_cast
    ring
  rw [symbolWeight, symbolWeight, symbolWeight, e1, e2, e3]
  field_simp
  ring

/-- The weights are bounded uniformly in `j`. -/
lemma abs_symbolWeight_le (hκ : 0 ≤ κ) (r j : ℕ) :
    |symbolWeight r κ j| ≤ max 1 |symbolWeight r κ 0| := by
  rcases j.eq_zero_or_pos with rfl | hj
  · exact le_max_right _ _
  have h : 1 ≤ ∏ i ∈ Finset.range (r + 1), ((j : ℝ) + i + κ) := by
    refine Finset.one_le_prod₀ fun i _ ↦ ?_
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
  rw [symbolWeight, abs_of_nonneg (inv_nonneg.2 (zero_le_one.trans h))]
  exact (inv_le_one_of_one_le₀ h).trans (le_max_left _ _)

/-- The estimate of the differences of `symbolWeight * b` for large `k`. -/
private lemma exists_abs_fwdDiff_iter_weight_le (hκ : 0 ≤ κ) (l : ℕ) :
    ∀ (r s c : ℕ) (b : ℕ → ℕ → ℝ), IsSymbol s c b → 1 ≤ s → ∃ (K : ℕ) (C : ℝ),
      ∀ k : ℕ, K ≤ k → 1 ≤ k → ∀ j : ℕ,
        |(Δ_[1])^[l] (fun j ↦ symbolWeight r κ j * b k j) j| ≤
          C / (k : ℝ) ^ (s + l + r + 1) := by
  induction l with
  | zero =>
    intro r s c b hb hs
    obtain ⟨C, hC⟩ := hb.bound 0
    refine ⟨2 * c, 2 ^ (r + 1) * |C|, fun k hK hk j ↦ ?_⟩
    have : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Function.iterate_zero_apply]
    by_cases h : j + c ≤ k
    · rw [hb.low hs k j hk h, mul_zero, abs_zero]
      positivity
    have hkj : (k : ℝ) / 2 ≤ j := by
      have : (k : ℝ) ≤ 2 * j := by exact_mod_cast (by omega : k ≤ 2 * j)
      linarith
    have hw : |symbolWeight r κ j| ≤ (2 / (k : ℝ)) ^ (r + 1) := by
      have hprod : ((k : ℝ) / 2) ^ (r + 1) ≤
          ∏ i ∈ Finset.range (r + 1), ((j : ℝ) + i + κ) := by
        refine le_of_eq_of_le (by rw [Finset.prod_const, Finset.card_range])
          (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_)
        linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
      have hpos : (0 : ℝ) < ((k : ℝ) / 2) ^ (r + 1) := by positivity
      rw [symbolWeight, abs_of_nonneg (inv_nonneg.2 (hpos.le.trans hprod)),
        ← inv_div (k : ℝ), inv_pow]
      exact inv_anti₀ hpos hprod
    have hbk : |b k j| ≤ |C| / (k : ℝ) ^ s :=
      (hC k hk j).trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
    rw [abs_mul]
    refine (mul_le_mul hw hbk (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [add_zero, add_assoc, pow_add _ s, div_pow]
    field_simp
  | succ l ih =>
    intro r s c b hb hs
    obtain ⟨K₁, C₁, h₁⟩ := ih r (s + 1) (c + 1) _ hb.fwdDiff (by omega)
    obtain ⟨K₂, C₂, h₂⟩ := ih (r + 1) s (c + 1) _ hb.shiftSucc hs
    refine ⟨max (max K₁ K₂) (c + 1), C₁ + (r + 1) * C₂, fun k hK hk j ↦ ?_⟩
    have e : Δ_[1] (fun j ↦ symbolWeight r κ j * b k j) =
        (fun j ↦ symbolWeight r κ j * Δ_[1] (b k) j) +
          (-((r : ℝ) + 1)) • fun j ↦ symbolWeight (r + 1) κ j * b k (j + 1) := by
      funext i
      simp only [_root_.fwdDiff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : (i : ℝ) + κ = 0
      · have hi0 : i = 0 := by
          have : (i : ℝ) = 0 := by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
          exact_mod_cast this
        subst hi0
        rw [hb.low hs k (0 + 1) hk (by omega), hb.low hs k 0 hk (by omega)]
        ring
      linear_combination b k (i + 1) * symbolWeight_succ_sub hκ r hi
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_add, fwdDiff_iter_const_smul]
    have A := h₁ k (by omega) hk j
    have B := h₂ k (by omega) hk j
    rw [show s + 1 + l + r + 1 = s + (l + 1) + r + 1 by omega] at A
    rw [show s + l + (r + 1) + 1 = s + (l + 1) + r + 1 by omega] at B
    rw [add_div, mul_div_assoc]
    refine (abs_add_le _ _).trans (add_le_add A ?_)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ r + 1)]
    exact mul_le_mul_of_nonneg_left B (by positivity)

/-- Multiplication by the weight raises the order of a symbol of positive order by `r + 1`. -/
lemma IsSymbol.weight_mul {s c : ℕ} {b : ℕ → ℕ → ℝ} (hb : IsSymbol s c b) (hs : 1 ≤ s)
    (hκ : 0 ≤ κ) (r : ℕ) :
    IsSymbol (s + r + 1) (c + 1) fun k j ↦ symbolWeight r κ j * b k j := by
  have h0 : ∀ k j : ℕ, 1 ≤ k → j + c ≤ k → symbolWeight r κ j * b k j = 0 :=
    fun k j hk h ↦ by rw [hb.low hs k j hk h, mul_zero]
  obtain ⟨B, -, hB⟩ := hb.exists_abs_le
  refine IsSymbol.of_eventually (B := max 1 |symbolWeight r κ 0| * B) (fun k hk j ↦ ?_)
    (fun k j hk h ↦ ?_) (fun k j hk h ↦ ?_) (fun _ k j hk h ↦ h0 k j hk (by omega)) fun l ↦ ?_
  · rw [abs_mul]
    exact mul_le_mul (abs_symbolWeight_le hκ r j) (hB k hk j) (abs_nonneg _)
      (zero_le_one.trans (le_max_left _ _))
  · rw [h0 k (j + 1) hk (by omega), h0 k j hk (by omega)]
  · rw [hb.supp k j hk (by omega), mul_zero]
  obtain ⟨K, C, h⟩ := exists_abs_fwdDiff_iter_weight_le hκ l r s c b hb hs
  refine ⟨K, C, fun k hK hk j ↦ ?_⟩
  rw [show s + r + 1 + l = s + l + r + 1 by omega]
  exact h k hK hk j

end Weight

/-- Differences are bounded by the derivatives (mean value theorem). -/
lemma abs_fwdDiff_iter_le_of_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (l : ℕ) {M : ℝ}
    (hM : ∀ x, |iteratedDeriv l f x| ≤ M) (x : ℝ) : |(Δ_[1])^[l] f x| ≤ M := by
  induction l generalizing f x with
  | zero => simpa using hM x
  | succ l ih =>
    have hshift : ContDiff ℝ ∞ fun y ↦ f (y + 1) := hf.comp (contDiff_id.add contDiff_const)
    rw [Function.iterate_succ_apply]
    refine ih (f := Δ_[1] f) (hshift.sub hf) (fun y ↦ ?_) x
    have hl : (l : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have e : iteratedDeriv l (Δ_[1] f) y =
        iteratedDeriv l f (y + 1) - iteratedDeriv l f y := by
      rw [show Δ_[1] f = (fun z ↦ f (z + 1)) - f from rfl,
        iteratedDeriv_sub (hshift.of_le hl).contDiffAt (hf.of_le hl).contDiffAt,
        iteratedDeriv_comp_add_const]
    have hd : Differentiable ℝ (iteratedDeriv l f) :=
      hf.differentiable_iteratedDeriv l (by exact_mod_cast ENat.natCast_lt_top l)
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (C := M)
      (fun z _ ↦ hd z) (fun z _ ↦ by rw [← iteratedDeriv_succ]; exact hM z)
      (Set.mem_univ y) (Set.mem_univ (y + 1))
    rw [e]
    simpa using h

/-- The derivatives of positive order of a cut-off function are bounded. -/
private lemma exists_abs_iteratedDeriv_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : ∀ t, |φ t| ≤ 1) (h1 : ∀ t ≤ 1, φ t = 1) (h2 : ∀ t, 2 ≤ t → φ t = 0) (l : ℕ) :
    ∃ M : ℝ, ∀ x, |iteratedDeriv l φ x| ≤ M := by
  rcases eq_or_ne l 0 with rfl | hl
  · exact ⟨1, by simpa using hb⟩
  have hsupp : Function.support (iteratedDeriv l φ) ⊆ Set.Icc 1 2 := by
    intro x hx
    by_contra h
    apply hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · have e : φ =ᶠ[nhds x] fun _ ↦ 1 :=
        Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy ↦ h1 y (le_of_lt hy)
      rw [e.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right hl]
    · have e : φ =ᶠ[nhds x] fun _ ↦ 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy ↦ h2 y (le_of_lt hy)
      rw [e.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right hl]
  have hc : Continuous (iteratedDeriv l φ) :=
    hφ.continuous_iteratedDeriv l (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  exact ⟨M, hM⟩

/-- The cut-off sequences `φ((j + i) / k)` form a symbol of order `0`. -/
lemma isSymbol_cutoff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hb : ∀ t, |φ t| ≤ 1)
    (h1 : ∀ t ≤ 1, φ t = 1) (h2 : ∀ t, 2 ≤ t → φ t = 0) (i : ℕ) :
    IsSymbol 0 (i + 1) fun k j ↦ φ (((j + i : ℕ) : ℝ) / k) := by
  have hone : ∀ k j : ℕ, 1 ≤ k → j + i ≤ k → φ (((j + i : ℕ) : ℝ) / k) = 1 := by
    intro k j hk h
    refine h1 _ ?_
    rw [div_le_one (by exact_mod_cast hk)]
    exact_mod_cast h
  refine ⟨fun l ↦ ?_, fun k j hk h ↦ ?_, fun k j hk h ↦ ?_, fun h ↦ absurd h (by omega)⟩
  swap
  · rw [hone k (j + 1) hk (by omega), hone k j hk (by omega)]
  swap
  · refine h2 _ ?_
    rw [le_div_iff₀ (by exact_mod_cast hk)]
    exact_mod_cast (by omega : 2 * k ≤ j + i)
  obtain ⟨M, hM⟩ := exists_abs_iteratedDeriv_le hφ hb h1 h2 l
  refine ⟨M, fun k hk j ↦ ?_⟩
  set h : ℝ → ℝ := fun y ↦ φ (y + i / k) with hh
  have hhs : ContDiff ℝ ∞ h := hφ.comp (contDiff_id.add contDiff_const)
  set g : ℝ → ℝ := fun x ↦ h ((k : ℝ)⁻¹ * x) with hg
  have hgs : ContDiff ℝ ∞ g := hhs.comp (contDiff_const.mul contDiff_id)
  have e : (Δ_[1])^[l] (fun j : ℕ ↦ φ (((j + i : ℕ) : ℝ) / k)) j = (Δ_[1])^[l] g j := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [hg, hh, smul_eq_mul, nsmul_eq_mul, mul_one]
    congr 2
    push_cast
    ring
  rw [e, zero_add]
  refine abs_fwdDiff_iter_le_of_iteratedDeriv hgs l (fun x ↦ ?_) _
  have hl : (l : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [hg, iteratedDeriv_comp_const_mul (hhs.of_le hl)]
  simp only [hh, iteratedDeriv_comp_add_const]
  rw [abs_mul, abs_of_nonneg (by positivity), inv_pow, div_eq_inv_mul M]
  exact mul_le_mul_of_nonneg_left (hM _) (by positivity)

end PolyInterp
