/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Density.Ball
import PolyInterp.Orthogonal.Sampling
import PolyInterp.Hilbert.Density

/-!
# Sparse sequences are interpolating, and a counterexample

A sequence with separation at least `A / k`, for a large constant `A`, is interpolating. Thus
the Remark after Theorem 8 is not correct for interpolating sequences and arbitrary open sets:
there is an open set `U` of small measure that contains all the points of an interpolating
sequence of positive density. See `blueprint/I_examples.md`.

## Implementation notes

* The norm of `∑_b c_b L_j(b, ·)` is bounded with the decay of each kernel and Lemma B, instead of
  writing the inner products as values of the kernel of the cut-off function `φ²`.
* The open set of the counterexample is an open neighbourhood of small measure of the countable set
  of all the points, given by the outer regularity of the equilibrium measure.
* NOTEBOOK: the Remark after Theorem 8 says "any open set" also for interpolating sequences; this
  is not correct, by `exists_isOpen_lt_limsup`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ}

/-- **The test of Schur** for the quadratic form of a symmetric matrix. -/
private lemma abs_sum_sum_mul_le {ι : Type*} (s : Finset ι) {M : ι → ι → ℝ}
    (hM : ∀ a ∈ s, ∀ b ∈ s, M a b = M b a) {R : ℝ} (hR : ∀ a ∈ s, ∑ b ∈ s, |M a b| ≤ R)
    (u : ι → ℝ) : |∑ a ∈ s, ∑ b ∈ s, u a * u b * M a b| ≤ R * ∑ a ∈ s, u a ^ 2 := by
  have h1 : ∀ a ∈ s, ∀ b ∈ s,
      |u a * u b * M a b| ≤ u a ^ 2 * |M a b| / 2 + u b ^ 2 * |M a b| / 2 := by
    intro a _ b _
    rw [abs_mul, abs_mul]
    have h := mul_le_mul_of_nonneg_right (two_mul_le_add_sq |u a| |u b|) (abs_nonneg (M a b))
    rw [sq_abs, sq_abs] at h
    linarith
  have h2 : ∑ a ∈ s, ∑ b ∈ s, u a ^ 2 * |M a b| / 2 ≤ R * (∑ a ∈ s, u a ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_comm R]
    gcongr
    exact hR a ha
  have h3 : ∑ a ∈ s, ∑ b ∈ s, u b ^ 2 * |M a b| / 2 =
      ∑ a ∈ s, ∑ b ∈ s, u a ^ 2 * |M a b| / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by rw [hM b hb a ha]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun a ha ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (h1 a ha))).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [h3]
  linarith

/-- A symmetric matrix with diagonal at least `c` whose other entries add up to at most `c / 2` in
each row is invertible, and the norm of its inverse is at most `2 / c`. -/
private lemma exists_solution_of_dominant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → ι → ℝ} (hM : ∀ a b, M a b = M b a) {c : ℝ} (hc : 0 < c) (hd : ∀ a, c ≤ M a a)
    (hoff : ∀ a, ∑ b, |if a = b then 0 else M a b| ≤ c / 2) (v : ι → ℝ) :
    ∃ u : ι → ℝ, (∀ a, ∑ b, M a b * u b = v a) ∧
      ∑ a, u a ^ 2 ≤ (2 / c) ^ 2 * ∑ a, v a ^ 2 := by
  have hcoer : ∀ u : ι → ℝ, c / 2 * ∑ a, u a ^ 2 ≤ ∑ a, u a * ∑ b, M a b * u b := by
    intro u
    have h := abs_sum_sum_mul_le Finset.univ (M := fun a b ↦ if a = b then 0 else M a b)
      (fun a _ b _ ↦ by simp only [eq_comm, hM]) (fun a _ ↦ hoff a) u
    have e : ∑ a, u a * ∑ b, M a b * u b =
        ∑ a, u a ^ 2 * M a a + ∑ a, ∑ b, u a * u b * (if a = b then 0 else M a b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have e' : u a ^ 2 * M a a = ∑ b, if a = b then u a * u b * M a b else 0 := by
        rw [Finset.sum_ite_eq Finset.univ a fun b ↦ u a * u b * M a b,
          ite_eq_left (Finset.mem_univ a), sq]
      rw [e', ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs <;> ring
    have h' : c * ∑ a, u a ^ 2 ≤ ∑ a, u a ^ 2 * M a a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hd a) (sq_nonneg _)
    rw [e]
    linarith [(abs_le.1 h).1]
  set T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.mulVecLin (Matrix.of M)
  have hTa : ∀ u a, T u a = ∑ b, M a b * u b := fun u a ↦ rfl
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun u hu ↦ ?_
    have h := hcoer u
    simp only [← hTa, hu, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    have h0 : ∑ a, u a ^ 2 = 0 :=
      le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    funext a
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h0 a (Finset.mem_univ a))
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hinj v
  have huv : ∀ a, ∑ b, M a b * u b = v a := fun a ↦ by rw [← hTa, hu]
  refine ⟨u, huv, ?_⟩
  have h := hcoer u
  simp only [huv] at h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hu0 : 0 ≤ ∑ a, u a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have : 0 ≤ ∑ a, v a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : (c / 2 * ∑ a, u a ^ 2) ^ 2 ≤ (∑ a, u a ^ 2) * ∑ a, v a ^ 2 :=
    (pow_le_pow_left₀ (by positivity) h 2).trans hcs
  have h3 : ∑ a, u a ^ 2 ≤ (2 / c) ^ 2 * ∑ a, v a ^ 2 := by
    rcases hu0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    have h4 : (c / 2) ^ 2 * ∑ a, u a ^ 2 ≤ ∑ a, v a ^ 2 :=
      le_of_mul_le_mul_right (by linear_combination h2) h0
    have e : (2 / c) ^ 2 * (c / 2) ^ 2 = 1 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (2 / c))
    rwa [← mul_assoc, e, one_mul] at h5
  exact h3

/-- The sizes of two degrees `j ≤ k ≤ 3 j` are comparable. -/
private lemma ballSize_le_rpow_mul_three (ha : 0 ≤ a) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hkj : k ≤ 3 * j) (x : Rn n) :
    ballSize n a k x ≤ 3 ^ ((n : ℝ) + 2 * a) * ballSize n a j x := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hj.trans hjk
  have hr : (k : ℝ) ≤ 3 * j := by exact_mod_cast hkj
  have h0 : 0 ≤ height x := Real.sqrt_nonneg _
  have hden : height x + 1 / j ≤ 3 * (height x + 1 / k) := by
    have h1 : (1 : ℝ) / j ≤ 3 * (1 / k) := by
      rw [mul_one_div, div_le_div_iff₀ hj0 hk0, one_mul]
      exact hr
    linarith
  have hnum : (k : ℝ) ^ n ≤ 3 ^ n * (j : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hk0.le hr n
  have hpow : (height x + 1 / j) ^ (2 * a) ≤ 3 ^ (2 * a) * (height x + 1 / k) ^ (2 * a) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hden (by positivity)
  rw [ballSize, ballSize, Real.rpow_add three_pos, Real.rpow_natCast, mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc (k : ℝ) ^ n * (height x + 1 / j) ^ (2 * a)
      ≤ (3 ^ n * (j : ℝ) ^ n) * (3 ^ (2 * a) * (height x + 1 / k) ^ (2 * a)) := by gcongr
    _ = 3 ^ n * 3 ^ (2 * a) * (j : ℝ) ^ n * (height x + 1 / k) ^ (2 * a) := by ring

/-- The inner product of two kernels of Petrushev and Xu decays away from the diagonal: the decay
of each of them and Lemma B. -/
private lemma abs_integral_locKernel_mul_le {φ : ℝ → ℝ} {j : ℕ} (hj : 1 ≤ j)
    {γ C CI : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hCI : 0 ≤ CI) {b c : Rn n}
    (hb : b ∈ closedBall (0 : Rn n) 1) (hc : c ∈ closedBall (0 : Rn n) 1)
    (hdec : ∀ x ∈ closedBall (0 : Rn n) 1, ∀ y ∈ closedBall (0 : Rn n) 1,
      |locKernel a φ j x y| ≤
        C * √(ballSize n a j x * ballSize n a j y) / (1 + j * ballDist x y) ^ (2 * γ))
    (hI : ∫⁻ y in closedBall 0 1,
      ENNReal.ofReal (ballSize n a j y ^ (1 : ℝ) / (1 + j * ballDist b y) ^ γ) ∂ballMeasure n a ≤
        ENNReal.ofReal (CI * ballSize n a j b ^ ((1 : ℝ) - 1))) :
    |∫ y, locKernel a φ j b y * locKernel a φ j c y ∂ballMeasure n a| ≤
      C ^ 2 * CI * √(ballSize n a j b * ballSize n a j c) / (1 + j * ballDist b c) ^ γ := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hbase : ∀ x y : Rn n, (0 : ℝ) < 1 + j * ballDist x y := fun x y ↦ by
    have := mul_nonneg hj0.le (ballDist_mem_Icc x y).1
    linarith
  have hVb := ballSize_pos (n := n) a hj b
  have hVc := ballSize_pos (n := n) a hj c
  set s : ℝ := 1 + j * ballDist b c with hs
  have hs0 : 0 < s := hbase b c
  have hsγ := Real.rpow_pos_of_pos hs0 γ
  set W : ℝ := C ^ 2 * √(ballSize n a j b * ballSize n a j c) / s ^ γ with hW
  have hW0 : 0 ≤ W := by positivity
  have hpt : ∀ y ∈ closedBall (0 : Rn n) 1,
      |locKernel a φ j b y * locKernel a φ j c y| ≤
        W * (ballSize n a j y ^ (1 : ℝ) / (1 + j * ballDist b y) ^ γ) := by
    intro y hy
    have hVy := ballSize_pos (n := n) a hj y
    set t : ℝ := 1 + j * ballDist b y with ht
    set w : ℝ := 1 + j * ballDist c y with hw
    have ht0 : 0 < t := hbase b y
    have hw0 : 0 < w := hbase c y
    have hstw : s ≤ t * w := by
      have h1 := mul_le_mul_of_nonneg_left (ballDist_triangle hb hy hc) hj0.le
      rw [ballDist_comm y c, mul_add] at h1
      have h2 := mul_nonneg (mul_nonneg hj0.le (ballDist_mem_Icc b y).1)
        (mul_nonneg hj0.le (ballDist_mem_Icc c y).1)
      rw [hs, ht, hw]
      linear_combination h1 + h2
    have hpow : s ^ γ * t ^ γ ≤ t ^ (2 * γ) * w ^ (2 * γ) := by
      have h1 : s ^ γ ≤ t ^ γ * w ^ γ := by
        rw [← Real.mul_rpow ht0.le hw0.le]
        exact Real.rpow_le_rpow hs0.le hstw hγ
      have h2 : (1 : ℝ) ≤ w ^ γ := Real.one_le_rpow (by
        rw [hw]
        linarith [mul_nonneg hj0.le (ballDist_mem_Icc c y).1]) hγ
      have := Real.rpow_pos_of_pos ht0 γ
      have := Real.rpow_pos_of_pos hw0 γ
      rw [two_mul, Real.rpow_add ht0, Real.rpow_add hw0]
      calc s ^ γ * t ^ γ ≤ (t ^ γ * w ^ γ) * t ^ γ := by gcongr
        _ = t ^ γ * t ^ γ * (w ^ γ * 1) := by ring
        _ ≤ t ^ γ * t ^ γ * (w ^ γ * w ^ γ) := by gcongr
    have htγ := Real.rpow_pos_of_pos ht0 γ
    have := Real.rpow_pos_of_pos ht0 (2 * γ)
    have := Real.rpow_pos_of_pos hw0 (2 * γ)
    rw [abs_mul]
    refine (mul_le_mul (hdec b hb y hy) (hdec c hc y hy) (abs_nonneg _) (by positivity)).trans ?_
    have e : C * √(ballSize n a j b * ballSize n a j y) / t ^ (2 * γ) *
        (C * √(ballSize n a j c * ballSize n a j y) / w ^ (2 * γ)) =
          C ^ 2 * √(ballSize n a j b * ballSize n a j c) * ballSize n a j y /
            (t ^ (2 * γ) * w ^ (2 * γ)) := by
      rw [Real.sqrt_mul hVb.le, Real.sqrt_mul hVc.le, Real.sqrt_mul hVb.le]
      have h := Real.mul_self_sqrt hVy.le
      field_simp
      linear_combination C ^ 2 * h
    rw [e, hW, Real.rpow_one, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hsγ htγ) hpow
  have hres : (ballMeasure n a).restrict (closedBall 0 1) = ballMeasure n a :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_mem_ball_ballMeasure n a).mono fun _ h ↦ ball_subset_closedBall h)
  rw [hres, sub_self, Real.rpow_zero, mul_one] at hI
  have h : ‖∫ y, locKernel a φ j b y * locKernel a φ j c y ∂ballMeasure n a‖ ≤ W * CI := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hW0 hCI), ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [ENNReal.ofReal_mul hW0]
    refine le_trans ?_ (mul_le_mul_right hI _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_mem_ball_ballMeasure n a).mono fun y hy ↦ ?_)
    rw [← ENNReal.ofReal_mul hW0, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hpt y (ball_subset_closedBall hy))
  refine h.trans_eq ?_
  rw [hW]
  ring

/-- With `j = ⌊k / 2⌋` the weight `(1 + j ρ)^{-γ}` is bounded by `3^γ (1 + k ρ)^{-γ}`. -/
private lemma inv_rpow_le_of_le_three_mul {j k : ℕ} (hkj : k ≤ 3 * j) {γ : ℝ} (hγ : 0 ≤ γ)
    (x y : Rn n) :
    ((1 + j * ballDist x y) ^ γ)⁻¹ ≤ 3 ^ γ * ((1 + k * ballDist x y) ^ γ)⁻¹ := by
  have hρ := (ballDist_mem_Icc x y).1
  set s : ℝ := 1 + j * ballDist x y with hs
  set t : ℝ := 1 + k * ballDist x y with ht
  have hs0 : 0 < s := by positivity
  have ht0 : 0 < t := by positivity
  have hts : t ≤ 3 * s := by
    have h1 : (k : ℝ) ≤ 3 * j := by exact_mod_cast hkj
    have := mul_le_mul_of_nonneg_right h1 hρ
    rw [ht, hs]
    linarith
  have h : t ^ γ ≤ 3 ^ γ * s ^ γ := by
    rw [← Real.mul_rpow (by norm_num) hs0.le]
    exact Real.rpow_le_rpow ht0.le hts hγ
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hs0 γ), div_mul_eq_mul_div,
    one_le_div (Real.rpow_pos_of_pos ht0 γ)]
  exact h

/-- The product of the sizes of degree `j` is controlled by the kernels of degree `k`. -/
private lemma sqrt_ballSize_mul_le {j : ℕ} (hj : 1 ≤ j) {Cd Kx Ky : ℝ} (hCd : 0 ≤ Cd)
    (hKx : 0 ≤ Kx) (hKy : 0 ≤ Ky) {x y : Rn n} (hx : ballSize n a j x ≤ Cd * Kx)
    (hy : ballSize n a j y ≤ Cd * Ky) :
    √(ballSize n a j x * ballSize n a j y) ≤ Cd * (√Kx * √Ky) := by
  have hVy := (ballSize_pos (n := n) a hj y).le
  rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt hKx, Real.sq_sqrt hKy]
  refine (mul_le_mul hx hy hVy (mul_nonneg hCd hKx)).trans_eq ?_
  ring

/-- The size of degree `⌊k / 2⌋` is bounded by the reproducing kernel of degree `k`. -/
private lemma exists_ballSize_le_diag (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ j k : ℕ, 1 ≤ j → j ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      ballSize n a j x ≤ Cd * K k x x := by
  obtain ⟨Cd, hCd, hdiag⟩ := exists_diag_bounds_ball hn ha hK
  refine ⟨Cd, hCd, fun j k hj hjk x hx ↦ ?_⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have h0 : 0 ≤ height x := Real.sqrt_nonneg _
  have hk0 : (0 : ℝ) < k := hj0.trans_le hjk'
  have hmono : ballSize n a j x ≤ ballSize n a k x := by
    unfold ballSize
    gcongr
  exact hmono.trans ((inv_mul_le_iff₀ hCd).1 (hdiag k (hj.trans hjk) x hx).1)

/-- The matrix `L_j(c, b) / √(K_k(b, b) K_k(c, c))`, `j = ⌊k / 2⌋`, of points with large separation
has a dominant diagonal. -/
private lemma exists_dominant_of_separated (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {φ : ℝ → ℝ} (hφ : IsCutoff φ) :
    ∃ A c₀ : ℝ, 1 ≤ A ∧ 0 < c₀ ∧ ∀ k : ℕ, 2 ≤ k → ∀ Λ : Finset (Rn n),
      (Λ : Set (Rn n)) ⊆ closedBall 0 1 →
      ((Λ : Set (Rn n)).Pairwise fun b c ↦ A / k ≤ ballDist b c) → ∀ b ∈ Λ,
        c₀ ≤ locKernel a φ (k / 2) b b / (√(K k b b) * √(K k b b)) ∧
        ∑ c ∈ Λ, |if b = c then 0 else
          locKernel a φ (k / 2) c b / (√(K k c c) * √(K k b b))| ≤ c₀ / 2 := by
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  obtain ⟨γ₀, hγ₀, hsum⟩ := (isLocalized_ball (n := n) hn ha).exists_sum_le
  set γ : ℝ := γ₀ + 1
  have hγpos : 0 < γ := by linarith
  obtain ⟨S, -, hsum'⟩ := hsum (γ - 1) (by linarith) 1 one_pos
  obtain ⟨Cl, hCl, hdec⟩ := exists_abs_locKernel_le hn ha hφ γ
  obtain ⟨Cd, hCd, hdiag⟩ := exists_diag_bounds_ball hn ha hK
  obtain ⟨Cs, hCs, hsize⟩ := exists_ballSize_le_diag hn ha hK
  obtain ⟨Cn', ε, hCn, hε, -, hnear⟩ := exists_locKernel_bounds_near hn ha hφ
  set r : ℝ := 3 ^ ((n : ℝ) + 2 * a)
  set c₀ : ℝ := Cn'⁻¹ / (Cd * r) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set E : ℝ := Cl * Cs * 3 ^ γ with hE
  set A : ℝ := max 1 (2 * E * S / c₀)
  have hA1 : 1 ≤ A := le_max_left _ _
  refine ⟨A, c₀, hA1, hc₀0, fun k hk Λ hΛB hsep b hbΛ ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set j := k / 2
  have hj1 : 1 ≤ j := by omega
  have hb := hΛB hbΛ
  have hKpos : ∀ x : Rn n, 0 < K k x x := fun x ↦ hK.diag_pos hμ k x
  have hsq : ∀ x : Rn n, 0 < √(K k x x) := fun x ↦ Real.sqrt_pos.2 (hKpos x)
  constructor
  · have h1 := (hnear j hj1 b hb b hb (by rw [ballDist_self hb]; positivity)).1
    have h2 : K k b b ≤ Cd * (r * ballSize n a j b) :=
      (hdiag k (by omega) b hb).2.trans (mul_le_mul_of_nonneg_left
        (ballSize_le_rpow_mul_three ha hj1 (by omega) (by omega) _) hCd.le)
    rw [Real.mul_self_sqrt (hKpos _).le, le_div_iff₀ (hKpos _), hc₀]
    refine le_trans ?_ h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc Cn'⁻¹]
    exact mul_le_mul_of_nonneg_left (h2.trans_eq (by ring)) (inv_nonneg.2 hCn.le)
  have hsep1 : (Λ : Set (Rn n)).Pairwise fun b c ↦ 1 / (k : ℝ) ≤ ballDist b c :=
    fun b hb c hc hbc ↦ (div_le_div_of_nonneg_right hA1 hk0.le).trans (hsep hb hc hbc)
  have hterm : ∀ c ∈ Λ, |if b = c then 0 else
      locKernel a φ j c b / (√(K k c c) * √(K k b b))| ≤
        E * (1 + A)⁻¹ * ((1 + k * ballDist b c) ^ (γ - 1))⁻¹ := by
    intro c hcΛ
    have hc := hΛB hcΛ
    have hρ := (ballDist_mem_Icc b c).1
    set t : ℝ := 1 + k * ballDist b c
    have ht0 : 0 < t := by positivity
    split_ifs with hbc
    · rw [abs_zero]
      have := Real.rpow_pos_of_pos ht0 (γ - 1)
      positivity
    have hAt : 1 + A ≤ t := by
      have := (div_le_iff₀' hk0).1 (hsep hbΛ hcΛ hbc)
      linarith
    have h1 : |locKernel a φ j c b / (√(K k c c) * √(K k b b))| ≤
        Cl * Cs * ((1 + j * ballDist b c) ^ γ)⁻¹ := by
      have h := hdec j hj1 c hc b hb
      rw [ballDist_comm] at h
      have h2 := sqrt_ballSize_mul_le (a := a) hj1 hCs.le (hKpos c).le (hKpos b).le
        (hsize j k hj1 (by omega) c hc) (hsize j k hj1 (by omega) b hb)
      rw [abs_div, abs_of_pos (mul_pos (hsq _) (hsq _)), div_le_iff₀ (mul_pos (hsq _) (hsq _))]
      refine h.trans ?_
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCl.le)
        (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
      ring
    have h2 : (t ^ γ)⁻¹ ≤ (1 + A)⁻¹ * (t ^ (γ - 1))⁻¹ := by
      rw [← mul_inv]
      refine inv_anti₀ (mul_pos (by positivity) (Real.rpow_pos_of_pos ht0 _)) ?_
      refine (mul_le_mul_of_nonneg_right hAt (Real.rpow_nonneg ht0.le _)).trans_eq ?_
      rw [Real.rpow_sub_one ht0.ne', mul_div_cancel₀ _ ht0.ne']
    have h3 := (inv_rpow_le_of_le_three_mul (by omega : k ≤ 3 * j) hγpos.le b c).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_)
    rw [hE]
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hsum' k (by omega) Λ hΛB hsep1 b hb)
    (by positivity)).trans ?_
  have h1 : 2 * E * S / c₀ < 1 + A := by
    have := le_max_right 1 (2 * E * S / c₀)
    linarith
  rw [div_lt_iff₀ hc₀0] at h1
  rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

/-- The rows of the Gram matrix of the functions `L_j(b, ·) / √K_k(b, b)`, `j = ⌊k / 2⌋`, of a
`1 / k`-separated set have bounded sums. -/
private lemma exists_gram_row_le (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {φ : ℝ → ℝ} (hφ : IsCutoff φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ k : ℕ, 2 ≤ k → ∀ Λ : Finset (Rn n), (Λ : Set (Rn n)) ⊆ closedBall 0 1 →
      ((Λ : Set (Rn n)).Pairwise fun b c ↦ 1 / k ≤ ballDist b c) → ∀ b ∈ Λ,
        ∑ c ∈ Λ, |∫ y, locKernel a φ (k / 2) b y / √(K k b b) *
          (locKernel a φ (k / 2) c y / √(K k c c)) ∂ballMeasure n a| ≤ R := by
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  obtain ⟨γ₀, hγ₀, hsum⟩ := (isLocalized_ball (n := n) hn ha).exists_sum_le
  obtain ⟨γ₁, -, hI⟩ := (isLocalized_ball (n := n) hn ha).exists_lintegral_le zero_le_one
  set γ : ℝ := max γ₀ γ₁
  have hγpos : 0 < γ := hγ₀.trans_le (le_max_left _ _)
  obtain ⟨S, hS, hsum'⟩ := hsum γ (le_max_left _ _) 1 one_pos
  obtain ⟨CI, hCI, hI'⟩ := hI γ (le_max_right _ _)
  obtain ⟨Ch, hCh, hdec⟩ := exists_abs_locKernel_le hn ha hφ (2 * γ)
  obtain ⟨Cs, hCs, hsize⟩ := exists_ballSize_le_diag hn ha hK
  set F : ℝ := Ch ^ 2 * CI * Cs * 3 ^ γ with hF
  have hF0 : 0 < F := by positivity
  refine ⟨F * S, mul_pos hF0 hS, fun k hk Λ hΛB hsep b hbΛ ↦ ?_⟩
  set j := k / 2
  have hj1 : 1 ≤ j := by omega
  have hb := hΛB hbΛ
  have hKpos : ∀ x : Rn n, 0 < K k x x := fun x ↦ hK.diag_pos hμ k x
  have hsq : ∀ x : Rn n, 0 < √(K k x x) := fun x ↦ Real.sqrt_pos.2 (hKpos x)
  have hterm : ∀ c ∈ Λ, |∫ y, locKernel a φ j b y / √(K k b b) *
      (locKernel a φ j c y / √(K k c c)) ∂ballMeasure n a| ≤
        F * ((1 + k * ballDist b c) ^ γ)⁻¹ := by
    intro c hcΛ
    have hc := hΛB hcΛ
    have h := abs_integral_locKernel_mul_le hj1 hγpos.le hCh.le hCI.le hb hc (hdec j hj1)
      (hI' j hj1 b hb)
    have hρ := (ballDist_mem_Icc b c).1
    have h2 := sqrt_ballSize_mul_le (a := a) hj1 hCs.le (hKpos b).le (hKpos c).le
      (hsize j k hj1 (by omega) b hb) (hsize j k hj1 (by omega) c hc)
    have h3 := inv_rpow_le_of_le_three_mul (by omega : k ≤ 3 * j) hγpos.le b c
    simp only [div_mul_div_comm]
    rw [integral_div, abs_div, abs_of_pos (mul_pos (hsq _) (hsq _)),
      div_le_iff₀ (mul_pos (hsq _) (hsq _))]
    refine h.trans ?_
    rw [hF, div_eq_mul_inv]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
      (inv_nonneg.2 (Real.rpow_nonneg (by positivity) _)) (by positivity)).trans_eq ?_
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hsum' k (by omega) Λ hΛB hsep b hb) hF0.le

/-- **Interpolation** by the kernels of degree `⌊k / 2⌋` at points with large separation, in degrees
`k ≥ 2`. -/
private lemma exists_interpolant_of_separated (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ Λ : Finset (Rn n),
      (Λ : Set (Rn n)) ⊆ closedBall 0 1 →
      ((Λ : Set (Rn n)).Pairwise fun b c ↦ A / k ≤ ballDist b c) → ∀ v : Rn n → ℝ,
        ∃ p ∈ polySpace n k, (∀ b ∈ Λ, p b / √(K k b b) = v b) ∧
          ∫ x, p x ^ 2 ∂ballMeasure n a ≤ C * ∑ b ∈ Λ, v b ^ 2 := by
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨A, c₀, hA1, hc₀, hdom⟩ := exists_dominant_of_separated hn ha hK hφ
  obtain ⟨R, hR, hgram⟩ := exists_gram_row_le hn ha hK hφ
  refine ⟨A, R * (2 / c₀) ^ 2, hA1, by positivity, fun k hk Λ hΛB hsep v ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set g : Rn n → Rn n → ℝ := fun b y ↦ locKernel a φ (k / 2) b y / √(K k b b) with hg
  have hgmem : ∀ b, g b ∈ polySpace n k := fun b ↦ by
    have h := Submodule.smul_mem (polySpace n k) (√(K k b b))⁻¹
      (polySpace_mono (by omega : 2 * (k / 2) ≤ k) (locKernel_mem_polySpace a φ (k / 2) b))
    convert h using 1
    funext y
    simp only [hg, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  set M : Λ → Λ → ℝ := fun b c ↦ g c b / √(K k b b) with hM
  have hMsymm : ∀ b c, M b c = M c b := fun b c ↦ by
    simp only [hM, hg]
    rw [locKernel_comm a φ (k / 2) (c : Rn n) b, div_div, div_div, mul_comm]
  have hMdiag : ∀ b, c₀ ≤ M b b := fun b ↦ by
    simp only [hM, hg, div_div]
    exact (hdom k hk Λ hΛB hsep b b.property).1
  have hMoff : ∀ b, ∑ c, |if b = c then 0 else M b c| ≤ c₀ / 2 := fun b ↦ by
    refine le_of_eq_of_le ?_ (hdom k hk Λ hΛB hsep b b.property).2
    rw [← Finset.sum_coe_sort Λ]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [hM, hg, div_div, Subtype.coe_inj]
  obtain ⟨u, hu, hunorm⟩ := exists_solution_of_dominant hMsymm hc₀ hMdiag hMoff fun b ↦ v b
  -- the norm of `∑ u_b g_b`
  have hgi : ∀ b c, Integrable (fun y ↦ g b y * g c y) (ballMeasure n a) := fun b c ↦
    (hμ.isL2Space k).integrable_mul (hgmem b) (hgmem c)
  set G : Λ → Λ → ℝ := fun b c ↦ ∫ y, g b y * g c y ∂ballMeasure n a with hG
  have hGrow : ∀ b, ∑ c, |G b c| ≤ R := fun b ↦ by
    have hsep1 : (Λ : Set (Rn n)).Pairwise fun b c ↦ 1 / (k : ℝ) ≤ ballDist b c :=
      fun b hb c hc hbc ↦ (div_le_div_of_nonneg_right hA1 hk0.le).trans (hsep hb hc hbc)
    rw [Finset.sum_coe_sort Λ fun c ↦ |∫ y, g b y * g c y ∂ballMeasure n a|]
    exact hgram k hk Λ hΛB hsep1 b b.property
  set p : Rn n → ℝ := ∑ c : Λ, u c • g c with hp
  have hpy : ∀ y, p y = ∑ c : Λ, u c * g c y := fun y ↦ by
    simp [hp, Finset.sum_apply]
  refine ⟨p, Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (hgmem c), fun b hb ↦ ?_, ?_⟩
  · have h := hu ⟨b, hb⟩
    rw [hpy, Finset.sum_div]
    refine Eq.trans (Finset.sum_congr rfl fun c _ ↦ ?_) h
    simp only [hM]
    ring
  have hnorm : ∫ y, p y ^ 2 ∂ballMeasure n a = ∑ b, ∑ c, u b * u c * G b c := by
    have e : ∀ y, p y ^ 2 = ∑ b : Λ, ∑ c : Λ, u b * u c * (g b y * g c y) := fun y ↦ by
      rw [hpy, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    simp only [e]
    have hi : ∀ b c : Λ, Integrable (fun y ↦ u b * u c * (g b y * g c y)) (ballMeasure n a) :=
      fun b c ↦ (hgi b c).const_mul _
    rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦ hi b c]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦ hi b c]
    exact Finset.sum_congr rfl fun c _ ↦ integral_const_mul _ _
  have hGsymm : ∀ b c, G b c = G c b := fun b c ↦ by
    simp only [hG, mul_comm]
  have h := abs_sum_sum_mul_le Finset.univ (fun b _ c _ ↦ hGsymm b c) (fun b _ ↦ hGrow b) u
  rw [hnorm]
  refine (le_abs_self _).trans (h.trans ?_)
  rw [mul_assoc R]
  refine mul_le_mul_of_nonneg_left (hunorm.trans_eq ?_) hR.le
  rw [Finset.sum_coe_sort Λ fun b ↦ v b ^ 2]

/-- The sequences with large separation are interpolating. -/
theorem exists_isInterpolating_of_separated (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ A : ℝ, 0 < A ∧ ∀ Λ : ℕ → Finset (Rn n), (∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1) →
      (∀ k : ℕ, 1 ≤ k → (Λ k : Set (Rn n)).Pairwise fun b c ↦ A / k ≤ ballDist b c) →
        IsInterpolating (ballMeasure n a) K Λ := by
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  obtain ⟨A₀, C₀, -, hC₀, hint⟩ := exists_interpolant_of_separated hn ha hK
  refine ⟨max A₀ 4, lt_max_of_lt_right (by norm_num), fun Λ hΛB hsep ↦ ?_⟩
  have hA : 0 < max A₀ 4 := lt_max_of_lt_right (by norm_num)
  -- the left inequality: interpolation
  have hRF : IsRieszFischer (ballMeasure n a) K Λ := by
    refine isRieszFischer_of_interpolant hμ hK ⟨max C₀ 1, by positivity, fun k hk v ↦ ?_⟩
    have hv0 : 0 ≤ ∑ b ∈ Λ k, v b ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hk with rfl | hk2
    · -- in degree one there is at most one point
      rcases (Λ 1).eq_empty_or_nonempty with h0 | ⟨b, hb⟩
      · refine ⟨0, zero_mem _, by simp [h0], ?_⟩
        simp [h0]
      have h1 : Λ 1 = {b} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hb, fun c hc ↦ ?_⟩
        by_contra hne
        have h := (hsep 1 le_rfl hc hb hne).trans (ballDist_mem_Icc c b).2
        rw [Nat.cast_one, div_one] at h
        linarith [Real.pi_lt_four, le_max_right A₀ 4]
      have hKb : 0 < K 1 b b := hK.diag_pos hμ 1 b
      have hs : √(K 1 b b) ^ 2 = K 1 b b := Real.sq_sqrt hKb.le
      have hs0 : √(K 1 b b) ≠ 0 := (Real.sqrt_pos.2 hKb).ne'
      refine ⟨(v b / √(K 1 b b)) • K 1 b, Submodule.smul_mem _ _ ((hK 1).mem b), ?_, ?_⟩
      · intro c hc
        rw [h1, Finset.mem_singleton] at hc
        rw [hc, Pi.smul_apply, smul_eq_mul]
        field_simp
        rw [hs]
      · have e : ∫ x, ((v b / √(K 1 b b)) • K 1 b) x ^ 2 ∂ballMeasure n a = v b ^ 2 := by
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
          rw [integral_const_mul, ← (hK 1).diag_eq b, div_pow, hs, div_mul_cancel₀ _ hKb.ne']
        rw [e, h1, Finset.sum_singleton]
        exact le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _)
    obtain ⟨p, hp, hval, hnorm⟩ := hint k hk2 (Λ k) (hΛB k) (fun b hb c hc hbc ↦
      (div_le_div_of_nonneg_right (le_max_left _ _) k.cast_nonneg).trans (hsep k hk hb hc hbc)) v
    exact ⟨p, hp, hval, hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hv0)⟩
  -- the right inequality: the sequence is a Bessel sequence
  obtain ⟨C₁, hC₁, hlow⟩ := hRF
  obtain ⟨C₂, hsum⟩ := exists_sum_le_succ_ball hn ha hK hΛB ⟨max A₀ 4, hA, hsep⟩
  refine ⟨max C₁ (max C₂ 1), lt_max_of_lt_left hC₁, fun k hk c ↦ ?_⟩
  have h0 : 0 ≤ ∑ b ∈ Λ k, c b ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · exact (mul_le_mul_of_nonneg_right (inv_anti₀ hC₁ (le_max_left _ _)) h0).trans (hlow k hk c)
  have h2 : 0 < max C₂ 1 := lt_max_of_lt_right one_pos
  have h3 := (bessel_iff hμ hK h2 k (Λ k)).2 (fun p hp ↦
    (hsum k hk p (polySpace_mono k.le_succ hp)).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (integral_nonneg fun x ↦ sq_nonneg _))) c
  exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)

/-- **The Remark after Theorem 8 fails for interpolating sequences and open sets.** -/
theorem exists_isOpen_lt_limsup (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ (Λ : ℕ → Finset (Rn n)) (U : Set (Rn n)), (∀ k, (Λ k : Set (Rn n)) ⊆ ball 0 1) ∧
      IsInterpolating (ballMeasure n a) K Λ ∧ IsOpen U ∧ U ⊆ ball 0 1 ∧
        ballEquilibrium n U <
          limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ U).ncard : ℝ≥0∞) / dimPoly n k) atTop := by
  classical
  have : n ≠ 0 := by omega
  have : Nontrivial (Rn n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨A, hA, hinterp⟩ := exists_isInterpolating_of_separated hn ha hK
  -- maximal separated sets in the open ball
  have hmax : ∀ k : ℕ, ∃ F : Finset (Rn n), (F : Set (Rn n)) ⊆ ball 0 1 ∧
      (1 ≤ k → ((F : Set (Rn n)).Pairwise fun b c ↦ A / k ≤ ballDist b c) ∧
        ∀ x ∈ ball (0 : Rn n) 1, ∃ b ∈ F, ballDist x b < A / k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨∅, by simp, fun h ↦ absurd h (by omega)⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨F, hF, hsep, hcov⟩ := exists_separated_cover (isCompact_closedBall (0 : Rn n) 1)
      ball_subset_closedBall continuous_ballDist (fun x hx ↦ ballDist_self hx) ballDist_comm
      (div_pos hA hk0)
    exact ⟨F, hF, fun _ ↦ ⟨hsep, hcov⟩⟩
  choose Λ hΛ hΛ' using hmax
  -- they have at least `c dim P_k` points
  obtain ⟨Cd, hCd, hdim⟩ := exists_dimPoly_bounds n
  set c : ℝ := ((2 * A) ^ n * Cd)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hcard : ∀ k : ℕ, 1 ≤ k → c * dimPoly n k ≤ (Λ k).card := by
    intro k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (1 / 2 : ℝ) ^ n ≤ (Λ k).card * (A / k) ^ n := by
      refine pow_le_card_mul_pow (Λ k) (by positivity) (by norm_num) fun x hx ↦ ?_
      have hx1 : x ∈ ball (0 : Rn n) 1 := closedBall_subset_ball (by norm_num) hx
      obtain ⟨b, hb, hxb⟩ := (hΛ' k hk).2 x hx1
      exact mem_biUnion hb ((dist_le_ballDist (ball_subset_closedBall hx1)
        (ball_subset_closedBall (hΛ k hb))).trans_lt hxb)
    have h2 : (k : ℝ) ^ n ≤ (2 * A) ^ n * (Λ k).card := by
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 * k) ^ n)
      have e1 : (2 * (k : ℝ)) ^ n * (1 / 2) ^ n = (k : ℝ) ^ n := by
        rw [← mul_pow]
        congr 1
        ring
      have e2 : (2 * (k : ℝ)) ^ n * ((Λ k).card * (A / k) ^ n) = (2 * A) ^ n * (Λ k).card := by
        rw [mul_left_comm, ← mul_pow, mul_comm ((2 * A) ^ n)]
        congr 2
        field_simp
      rwa [e1, e2] at h3
    rw [hc, inv_mul_le_iff₀ (by positivity)]
    refine (hdim k hk).2.trans ?_
    rw [mul_comm ((2 * A) ^ n), mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hCd.le
  -- an open set of small measure that contains all the points
  have := isProbabilityMeasure_ballEquilibrium hn
  set P : Set (Rn n) := ⋃ k, (Λ k : Set (Rn n))
  have hPc : P.Countable := countable_iUnion fun k ↦ (Λ k).finite_toSet.countable
  have hP0 : ballEquilibrium n P = 0 :=
    (ballEquilibrium_absolutelyContinuous n).trans Measure.restrict_le_self.absolutelyContinuous
      (hPc.measure_zero volume)
  obtain ⟨U, hPU, hUo, hUm⟩ := P.exists_isOpen_lt_of_lt (μ := ballEquilibrium n)
    (ENNReal.ofReal c) (by rw [hP0]; exact ENNReal.ofReal_pos.2 hc0)
  refine ⟨Λ, U ∩ ball 0 1, hΛ, ?_, hUo.inter isOpen_ball, inter_subset_right, ?_⟩
  · exact hinterp Λ (fun k ↦ (hΛ k).trans ball_subset_closedBall) fun k hk ↦ (hΛ' k hk).1
  refine ((measure_mono inter_subset_left).trans_lt hUm).trans_le
    (le_limsup_of_frequently_le' (Eventually.frequently ?_))
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hsub : (Λ k : Set (Rn n)) ∩ (U ∩ ball 0 1) = Λ k :=
    inter_eq_left.2 (subset_inter ((subset_iUnion (fun k ↦ (Λ k : Set (Rn n))) k).trans hPU) (hΛ k))
  have : (0 : ℝ) < dimPoly n k := by exact_mod_cast dimPoly_pos n k
  rw [hsub, ncard_coe_finset, ENNReal.le_div_iff_mul_le
    (Or.inl (by exact_mod_cast (dimPoly_pos n k).ne')) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.ofReal_natCast (dimPoly n k), ← ENNReal.ofReal_natCast (Λ k).card,
    ← ENNReal.ofReal_mul hc0.le]
  exact ENNReal.ofReal_le_ofReal (hcard k hk)

end PolyInterp
