/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Domain.Metric
import PolyInterp.Hilbert.Density

/-!
# Localized kernels and reproducing kernels in a convex domain

The kernels of Petrushev and Xu for Lebesgue measure (`a = 1 / 2`) in the adapted balls of a convex
domain, the peak polynomials made of one-dimensional kernels in a cube, and Theorem 3: the estimate
of the reproducing kernel on the diagonal. See `blueprint/E_domain.md`.

## Implementation notes

* The cube of `exists_cube` is enlarged to side `2 L`, so that in the first coordinate the
  one-dimensional points are in `[0, 1]`, where the height is Lipschitz in the square root of the
  distance to the tangent hyperplane.
* NOTEBOOK: in the proof of Theorem 6 the paper takes the one-dimensional kernel of degree `k` in
  each variable, which gives a polynomial of degree `2 k n`; here the degree is `⌊k / (2 n)⌋`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)} {φ : ℝ → ℝ}

/-- The kernel `L_k^{1/2}` for the ball of centre `p` and radius `r` with Lebesgue measure. -/
def scaledKernel (φ : ℝ → ℝ) (k : ℕ) (p : Rn n) (r : ℝ) (x y : Rn n) : ℝ :=
  (r ^ n * ballMass n (1 / 2))⁻¹ * locKernel (1 / 2) φ k (r⁻¹ • (x - p)) (r⁻¹ • (y - p))

/-- Change of variables from the ball of centre `p` and radius `r` to the unit ball. -/
private lemma setIntegral_ball_scale (p : Rn n) {r : ℝ} (hr : 0 < r) (f : Rn n → ℝ) :
    ∫ y in ball p r, f (r⁻¹ • (y - p)) = r ^ n * ∫ z in ball (0 : Rn n) 1, f z := by
  have h : ∀ y, (ball p r).indicator (fun y ↦ f (r⁻¹ • (y - p))) y =
      (ball (0 : Rn n) 1).indicator f (r⁻¹ • (y - p)) := by
    intro y
    have hiff : y ∈ ball p r ↔ r⁻¹ • (y - p) ∈ ball (0 : Rn n) 1 := by
      rw [mem_ball, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_lt_iff₀ hr, mul_one, dist_eq_norm]
    by_cases hy : y ∈ ball p r
    · rw [indicator_of_mem hy, indicator_of_mem (hiff.1 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hiff.2 hy)]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  simp_rw [h]
  rw [integral_sub_right_eq_self fun y ↦ (ball (0 : Rn n) 1).indicator f (r⁻¹ • y),
    Measure.integral_comp_inv_smul_of_nonneg _ _ hr.le, finrank_euclideanSpace_fin, smul_eq_mul]

/-- The measure `μ_{1/2}` is Lebesgue measure on the open unit ball. -/
private lemma ballMeasure_half (n : ℕ) :
    ballMeasure n (1 / 2) = volume.restrict (ball (0 : Rn n) 1) := by
  have h : (fun x : Rn n ↦ ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ ((1 : ℝ) / 2 - 1 / 2))) = 1 := by
    funext x
    simp
  rw [ballMeasure, h, withDensity_one]
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero
  · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]

/-- The polynomial `q` in the coordinates of the unit ball. -/
private lemma comp_scale_mem_polySpace {k : ℕ} {q : Rn n → ℝ} (hq : q ∈ polySpace n k)
    (p : Rn n) (r : ℝ) : (fun z ↦ q (r • z + p)) ∈ polySpace n k :=
  comp_affine_mem_polySpace hq (r • ContinuousLinearMap.id ℝ (Rn n)) p

/-- The kernel is continuous in the second variable. -/
private lemma continuous_locKernel_snd (a : ℝ) (φ : ℝ → ℝ) (k : ℕ) (x : Rn n) :
    Continuous fun y ↦ locKernel a φ k x y := by
  have h := (continuous_locKernel (n := n) a φ k).comp
    (continuous_const.prodMk continuous_id : Continuous fun y : Rn n ↦ (x, y))
  simpa only [Function.comp_def, id] using h

/-- The kernel of an adapted ball is continuous in the second variable. -/
theorem continuous_scaledKernel (φ : ℝ → ℝ) (k : ℕ) (p : Rn n) (r : ℝ) (x : Rn n) :
    Continuous fun y ↦ scaledKernel φ k p r x y := by
  unfold scaledKernel
  exact continuous_const.mul ((continuous_locKernel_snd (1 / 2) φ k (r⁻¹ • (x - p))).comp
    (by fun_prop : Continuous fun y : Rn n ↦ r⁻¹ • (y - p)))

/-- The kernel reproduces the polynomials of degree at most `k`. -/
theorem setIntegral_scaledKernel_mul (hn : 1 ≤ n) (hφ : IsCutoff φ) {k : ℕ} (hk : 1 ≤ k)
    {q : Rn n → ℝ} (hq : q ∈ polySpace n k) (p : Rn n) {r : ℝ} (hr : 0 < r) (x : Rn n) :
    ∫ y in ball p r, scaledKernel φ k p r x y * q y = q x := by
  set x' := r⁻¹ • (x - p)
  have hback : ∀ y : Rn n, r • (r⁻¹ • (y - p)) + p = y := fun y ↦ by
    rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
  have h := integral_locKernel_mul (a := 1 / 2) hn (by norm_num) hφ
    (comp_scale_mem_polySpace hq p r) x'
  rw [ballMeasure_half] at h
  rw [show q x = q (r • x' + p) from congrArg q (hback x).symm, ← h]
  have h2 := setIntegral_ball_scale p hr
    fun z ↦ locKernel (1 / 2) φ k x' z * q (r • z + p)
  simp only [hback] at h2
  simp only [scaledKernel, mul_assoc]
  rw [integral_const_mul, h2, mul_inv, mul_assoc, mul_left_comm, inv_mul_cancel_left₀]
  exact (pow_pos hr n).ne'

/-- The distance to the boundary is bounded on a smooth convex domain. -/
private lemma exists_bdDist_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Ω, bdDist Ω x ≤ D := by
  refine ⟨diam (closure Ω), diam_nonneg, fun x hx ↦ ?_⟩
  obtain ⟨b, ν, hν, hb, hxb, -⟩ := hΩ.exists_support hn hx
  have h0 : 0 ≤ bdDist Ω x := infDist_nonneg
  have h : dist x b = bdDist Ω x := by
    have e : x - b = -(bdDist Ω x • ν) := by
      conv_lhs => arg 1; rw [hxb]
      abel
    rw [dist_eq_norm, e, norm_neg, norm_smul, hν, mul_one, Real.norm_of_nonneg h0]
  rw [← h]
  exact dist_le_diam_of_mem hΩ.isBounded.closure (subset_closure hx) (frontier_subset_closure hb)

/-- A point is in its adapted ball, which in the coordinates of the unit ball is this. -/
private lemma norm_scaled_le {p y : Rn n} {r : ℝ} (hr : 0 < r) (hy : y ∈ ball p r) :
    r⁻¹ • (y - p) ∈ closedBall (0 : Rn n) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    inv_mul_le_iff₀ hr, mul_one, ← dist_eq_norm]
  exact (mem_ball.1 hy).le

/-- A point of the domain belongs to its adapted balls. -/
private lemma mem_ball_of_isAdaptedBall (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {r C₀ : ℝ} (hr : 0 < r) {x p : Rn n} (hx : x ∈ Ω) (h : IsAdaptedBall Ω r C₀ x p) :
    x ∈ ball p r := by
  have := h.sub_dist_eq
  have h0 : 0 < min r (bdDist Ω x) := lt_min hr (hΩ.bdDist_pos hn hx)
  rw [mem_ball]
  linarith

/-- The size of the ball at the centre `x` is comparable to the size of the domain. -/
private lemma exists_ballSize_domainSize (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) {r : ℝ}
    (hr : 0 < r) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω, ∀ p, IsAdaptedBall Ω r C₀ x p →
      ballSize n (1 / 2) k (r⁻¹ • (x - p)) ≤ C * domainSize Ω k x := by
  obtain ⟨D, _, hbd⟩ := exists_bdDist_le hn hΩ
  set M : ℝ := max 1 (max (√r) (√D))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := one_pos.trans_le hM1
  refine ⟨M, hM0, fun k hk x hx p hp ↦ ?_⟩
  have : (0 : ℝ) < k := by exact_mod_cast hk
  set x' := r⁻¹ • (x - p) with hx'
  set d := bdDist Ω x with hd
  have hd0 : 0 < d := hΩ.bdDist_pos hn hx
  have hdD : d ≤ D := hbd x hx
  have := mem_ball_of_isAdaptedBall hn hΩ hr hx hp
  set t : ℝ := min r d / r with ht
  have ht0 : 0 ≤ t := div_nonneg (le_min hr.le hd0.le) hr.le
  have ht1 : t ≤ 1 := (div_le_one hr).2 (min_le_left _ _)
  have hnorm : ‖x'‖ = 1 - t := by
    rw [hx', norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm, ht, hd,
      ← hp.sub_dist_eq]
    field_simp
    ring
  have hh : √t ≤ height x' := by
    refine Real.sqrt_le_sqrt ?_
    rw [hnorm]
    nlinarith
  -- `√d` is at most `M √t`
  have hsd : √d ≤ M * √t := by
    have e : √(min r d) = √t * √r := by
      rw [← Real.sqrt_mul ht0, ht, div_mul_cancel₀ _ hr.ne']
    rcases le_total r d with h | h
    · rw [min_eq_left h] at e ht
      have h1 : t = 1 := by rw [ht, div_self hr.ne']
      rw [h1, Real.sqrt_one, mul_one]
      exact (Real.sqrt_le_sqrt hdD).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [min_eq_right h] at e
      rw [e, mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.sqrt_nonneg _)
  have hden : √d + 1 / k ≤ M * (height x' + 1 / k) := by
    rw [mul_add]
    exact add_le_add (hsd.trans (mul_le_mul_of_nonneg_left hh hM0.le))
      (le_mul_of_one_le_left (by positivity) hM1)
  have hpos : (0 : ℝ) < height x' + 1 / k :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
  have hpos' : (0 : ℝ) < √d + 1 / k :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
  have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [ballSize, domainSize, ← hd, h1, Real.rpow_one, mul_div_assoc', div_le_div_iff₀ hpos hpos']
  calc (k : ℝ) ^ n * (√d + 1 / k) ≤ (k : ℝ) ^ n * (M * (height x' + 1 / k)) := by gcongr
    _ = M * (k : ℝ) ^ n * (height x' + 1 / k) := by ring

/-- The decay factors of two comparable distances are comparable, for every real exponent. -/
private lemma inv_one_add_rpow_le {s t C : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hC : 1 ≤ C)
    (hst : s ≤ C * t) (hts : t ≤ C * s) (γ : ℝ) :
    ((1 + t) ^ γ)⁻¹ ≤ C ^ |γ| * ((1 + s) ^ γ)⁻¹ := by
  have hC0 : 0 < C := one_pos.trans_le hC
  have hs1 : (0 : ℝ) < 1 + s := by linarith
  have ht1 : (0 : ℝ) < 1 + t := by linarith
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ C * b → ∀ e : ℝ, 0 ≤ e →
      (1 + a) ^ e ≤ C ^ e * (1 + b) ^ e := by
    intro a b ha hb hab e he
    rw [← Real.mul_rpow hC0.le (by linarith)]
    refine Real.rpow_le_rpow (by linarith) ?_ he
    rw [mul_add, mul_one]
    exact add_le_add hC hab
  have hps := Real.rpow_pos_of_pos hs1 γ
  have hpt := Real.rpow_pos_of_pos ht1 γ
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpt hps, one_mul]
  rcases le_total 0 γ with hγ | hγ
  · rw [abs_of_nonneg hγ]
    exact key s t hs ht hst γ hγ
  · rw [abs_of_nonpos hγ]
    have h := key t s ht hs hts (-γ) (neg_nonneg.2 hγ)
    rw [Real.rpow_neg ht1.le, Real.rpow_neg hs1.le, inv_eq_one_div, div_le_iff₀ hpt,
      mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hps, one_mul] at h
    exact h

/-- The distances of `Ω` and of an adapted ball, at the scale `1 / k`, with a constant `≥ 1`. -/
private lemma IsAdaptedBall.comparison {r C₀ : ℝ} {x p y : Rn n} (h : IsAdaptedBall Ω r C₀ x p)
    (hy : y ∈ ball p r) :
    modelDist Ω x y ≤ max C₀ 1 * scaledDist p r x y ∧
      scaledDist p r x y ≤ max C₀ 1 * modelDist Ω x y := by
  have h1 : 0 ≤ scaledDist p r x y := (ballDist_mem_Icc _ _).1
  have h2 : 0 ≤ modelDist Ω x y := add_nonneg dist_nonneg (abs_nonneg _)
  exact ⟨(h.modelDist_le y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1),
    (h.scaledDist_le y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2)⟩

/-- The two-point size in the unit ball is controlled by the size at the first point. -/
private lemma sqrt_ballSize_mul_le {k : ℕ} (hk : 1 ≤ k) {x y : Rn n}
    (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    √(ballSize n (1 / 2) k x * ballSize n (1 / 2) k y) ≤
      ballSize n (1 / 2) k x * (1 + k * ballDist x y) ^ ((1 : ℝ) / 2) := by
  have hVx := ballSize_pos (n := n) (1 / 2) hk x
  have ht : (0 : ℝ) ≤ 1 + k * ballDist x y :=
    add_nonneg zero_le_one (mul_nonneg k.cast_nonneg (ballDist_mem_Icc x y).1)
  have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have h := ballSize_le_mul (n := n) (a := 1 / 2) (by norm_num) hk hx hy
  rw [h1, Real.rpow_one] at h
  refine (Real.sqrt_le_left (mul_nonneg hVx.le (Real.rpow_nonneg ht _))).2 ?_
  rw [mul_pow, ← Real.rpow_mul_natCast ht, Nat.cast_ofNat,
    show (1 : ℝ) / 2 * 2 = 1 by norm_num, Real.rpow_one, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hVx.le

/-- The kernel of the adapted ball of `x` decays away from `x`. -/
theorem exists_abs_scaledKernel_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) (hφ : IsCutoff φ)
    {r C₀ : ℝ} (hr : 0 < r) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω, ∀ p, IsAdaptedBall Ω r C₀ x p → ∀ y ∈ ball p r,
      |scaledKernel φ k p r x y| ≤ C * domainSize Ω k x / (1 + k * modelDist Ω x y) ^ γ := by
  obtain ⟨Cl, hCl, hdec⟩ := exists_abs_locKernel_le (n := n) (a := 1 / 2) hn (by norm_num) hφ
    (γ + 1 / 2)
  obtain ⟨Cv, hCv, hsize⟩ := exists_ballSize_domainSize hn hΩ hr C₀
  have hm : 0 < (r ^ n * ballMass n (1 / 2))⁻¹ :=
    inv_pos.2 (mul_pos (pow_pos hr n) (ballMass_pos hn (by norm_num)))
  set M : ℝ := max C₀ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨(r ^ n * ballMass n (1 / 2))⁻¹ * Cl * Cv * M ^ |γ|, by positivity,
    fun k hk x hx p hp y hy ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx' := norm_scaled_le hr (mem_ball_of_isAdaptedBall hn hΩ hr hx hp)
  have hy' := norm_scaled_le hr hy
  obtain ⟨h1, h2⟩ := hp.comparison hy
  rw [← hM] at h1 h2
  set x' := r⁻¹ • (x - p) with hx'def
  set y' := r⁻¹ • (y - p) with hy'def
  set σ := ballDist x' y' with hσ
  change modelDist Ω x y ≤ M * σ at h1
  change σ ≤ M * modelDist Ω x y at h2
  have hσ0 : 0 ≤ σ := (ballDist_mem_Icc x' y').1
  have hρ0 : 0 ≤ modelDist Ω x y := add_nonneg dist_nonneg (abs_nonneg _)
  have ht : (0 : ℝ) < 1 + k * σ := by positivity
  have := ballSize_pos (n := n) (1 / 2) hk x'
  have hdom := domainSize_pos Ω hk x
  have hL : |locKernel (1 / 2) φ k x' y'| ≤
      Cl * ballSize n (1 / 2) k x' * ((1 + k * σ) ^ γ)⁻¹ := by
    refine (hdec k hk x' hx' y' hy').trans ?_
    rw [← hσ, Real.rpow_add ht]
    have hs := sqrt_ballSize_mul_le (n := n) hk hx' hy'
    rw [← hσ] at hs
    calc _ ≤ Cl * (ballSize n (1 / 2) k x' * (1 + k * σ) ^ ((1 : ℝ) / 2)) /
          ((1 + k * σ) ^ γ * (1 + k * σ) ^ ((1 : ℝ) / 2)) := by gcongr
      _ = _ := by
          rw [← mul_assoc, mul_div_mul_right _ _ (Real.rpow_pos_of_pos ht _).ne', div_eq_mul_inv]
  have hdecay : ((1 + k * σ) ^ γ)⁻¹ ≤ M ^ |γ| * ((1 + k * modelDist Ω x y) ^ γ)⁻¹ := by
    refine inv_one_add_rpow_le (mul_nonneg hk0.le hρ0) (mul_nonneg hk0.le hσ0) hM1 ?_ ?_ γ
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h1 hk0.le
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h2 hk0.le
  rw [scaledKernel, abs_mul, abs_of_pos hm, ← hx'def, ← hy'def, div_eq_mul_inv]
  calc (r ^ n * ballMass n (1 / 2))⁻¹ * |locKernel (1 / 2) φ k x' y'|
      ≤ (r ^ n * ballMass n (1 / 2))⁻¹ * (Cl * (Cv * domainSize Ω k x) *
          (M ^ |γ| * ((1 + k * modelDist Ω x y) ^ γ)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left (hL.trans ?_) hm.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hsize k hk x hx p hp) hCl.le) hdecay
          (inv_nonneg.2 (Real.rpow_nonneg ht.le _)) (by positivity)
    _ = _ := by ring_nf

/-- The Lipschitz estimate of the kernel of the adapted ball of `x` near `x`. -/
theorem exists_abs_scaledKernel_sub_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hφ : IsCutoff φ) {r C₀ : ℝ} (hr : 0 < r) (γ : ℝ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω, ∀ p, IsAdaptedBall Ω r C₀ x p →
      ∀ z ∈ ball p r, modelDist Ω x z ≤ δ / k → ∀ y ∈ ball p r,
        |scaledKernel φ k p r x y - scaledKernel φ k p r z y| ≤
          C * (k * modelDist Ω x z) * domainSize Ω k x / (1 + k * modelDist Ω x y) ^ γ := by
  obtain ⟨Cl, hCl, hsub⟩ := exists_abs_locKernel_sub_le (n := n) (a := 1 / 2) hn (by norm_num)
    hφ (γ + 1 / 2)
  obtain ⟨Cv, hCv, hsize⟩ := exists_ballSize_domainSize hn hΩ hr C₀
  have hm : 0 < (r ^ n * ballMass n (1 / 2))⁻¹ :=
    inv_pos.2 (mul_pos (pow_pos hr n) (ballMass_pos hn (by norm_num)))
  set M : ℝ := max C₀ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := one_pos.trans_le hM1
  refine ⟨(r ^ n * ballMass n (1 / 2))⁻¹ * Cl * M * Cv * M ^ |γ|, M⁻¹, by positivity,
    inv_pos.2 hM0, fun k hk x hx p hp z hz hxz y hy ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx' := norm_scaled_le hr (mem_ball_of_isAdaptedBall hn hΩ hr hx hp)
  have hy' := norm_scaled_le hr hy
  have hz' := norm_scaled_le hr hz
  obtain ⟨h1, h2⟩ := hp.comparison hy
  obtain ⟨-, h3⟩ := hp.comparison hz
  rw [← hM] at h1 h2 h3
  set x' := r⁻¹ • (x - p) with hx'def
  set y' := r⁻¹ • (y - p) with hy'def
  set z' := r⁻¹ • (z - p) with hz'def
  set σ := ballDist y' x' with hσ
  set τ := ballDist z' x' with hτ
  have h1' : modelDist Ω x y ≤ M * σ := by rw [hσ, ballDist_comm]; exact h1
  have h2' : σ ≤ M * modelDist Ω x y := by rw [hσ, ballDist_comm]; exact h2
  have h3' : τ ≤ M * modelDist Ω x z := by rw [hτ, ballDist_comm]; exact h3
  have hσ0 : 0 ≤ σ := (ballDist_mem_Icc y' x').1
  have hτ0 : 0 ≤ τ := (ballDist_mem_Icc z' x').1
  have hρ0 : 0 ≤ modelDist Ω x y := add_nonneg dist_nonneg (abs_nonneg _)
  have hρz : 0 ≤ modelDist Ω x z := add_nonneg dist_nonneg (abs_nonneg _)
  have hτk : τ ≤ 1 / k := by
    refine h3'.trans ?_
    refine (mul_le_mul_of_nonneg_left hxz hM0.le).trans_eq ?_
    rw [mul_div_assoc', mul_inv_cancel₀ hM0.ne']
  have ht : (0 : ℝ) < 1 + k * σ := by positivity
  have hV := ballSize_pos (n := n) (1 / 2) hk x'
  have hdom := domainSize_pos Ω hk x
  have hL : |locKernel (1 / 2) φ k x' y' - locKernel (1 / 2) φ k z' y'| ≤
      Cl * (k * τ) * ballSize n (1 / 2) k x' * ((1 + k * σ) ^ γ)⁻¹ := by
    have h := hsub k hk y' hy' x' hx' z' hz' hτk
    rw [locKernel_comm _ φ k y' z', locKernel_comm _ φ k y' x', ← hτ, ← hσ] at h
    rw [abs_sub_comm]
    refine h.trans ?_
    have hs := sqrt_ballSize_mul_le (n := n) hk hx' hy'
    rw [ballDist_comm x', ← hσ, mul_comm (ballSize _ _ _ x')] at hs
    rw [Real.rpow_add ht]
    calc _ ≤ Cl * (k * τ) * (ballSize n (1 / 2) k x' * (1 + k * σ) ^ ((1 : ℝ) / 2)) /
          ((1 + k * σ) ^ γ * (1 + k * σ) ^ ((1 : ℝ) / 2)) := by gcongr
      _ = _ := by
          rw [← mul_assoc, mul_div_mul_right _ _ (Real.rpow_pos_of_pos ht _).ne', div_eq_mul_inv]
  have hdecay : ((1 + k * σ) ^ γ)⁻¹ ≤ M ^ |γ| * ((1 + k * modelDist Ω x y) ^ γ)⁻¹ := by
    refine inv_one_add_rpow_le (mul_nonneg hk0.le hρ0) (mul_nonneg hk0.le hσ0) hM1 ?_ ?_ γ
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h1' hk0.le
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h2' hk0.le
  have hkτ : k * τ ≤ M * (k * modelDist Ω x z) := by
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left h3' hk0.le
  rw [scaledKernel, scaledKernel, ← mul_sub, abs_mul, abs_of_pos hm, ← hx'def, ← hy'def,
    ← hz'def, div_eq_mul_inv]
  calc (r ^ n * ballMass n (1 / 2))⁻¹ *
        |locKernel (1 / 2) φ k x' y' - locKernel (1 / 2) φ k z' y'|
      ≤ (r ^ n * ballMass n (1 / 2))⁻¹ * (Cl * (M * (k * modelDist Ω x z)) *
          (Cv * domainSize Ω k x) * (M ^ |γ| * ((1 + k * modelDist Ω x y) ^ γ)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left (hL.trans ?_) hm.le
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hkτ hCl.le)
          (hsize k hk x hx p hp) hV.le (by positivity)) hdecay
          (inv_nonneg.2 (Real.rpow_nonneg ht.le _)) (by positivity)
    _ = _ := by ring_nf

/-- A product of polynomials of degree at most `d`. -/
private lemma prod_mem_polySpace {ι : Type*} (s : Finset ι) (f : ι → Rn n → ℝ) (d : ℕ)
    (h : ∀ i ∈ s, f i ∈ polySpace n d) :
    (fun y ↦ ∏ i ∈ s, f i y) ∈ polySpace n (s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_mem_polySpace (n := n) 1 0
  | insert a s ha ih =>
    have := mul_mem_polySpace (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    rwa [add_mul, one_mul, add_comm]

/-- Integrals over `ℝ¹` are integrals over the line. -/
private lemma integral_single_one (G : Rn 1 → ℝ) :
    ∫ u : ℝ, G (EuclideanSpace.single 0 u) = ∫ w, G w := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have h' := h.integral_comp ((MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding)
    fun u ↦ G (EuclideanSpace.single 0 u)
  refine h'.symm.trans (integral_congr_ae (Eventually.of_forall fun w ↦ congrArg G ?_))
  ext i
  rw [Subsingleton.elim i 0]
  simp

/-- The integral over a segment is the integral over the ball of `ℝ¹`, scaled. -/
private lemma setIntegral_Icc_single (G : Rn 1 → ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ s in Icc (-L) L, G (EuclideanSpace.single 0 (s / L)) =
      L * ∫ w in closedBall (0 : Rn 1) 1, G w := by
  have h : ∀ s : ℝ, (Icc (-L) L).indicator (fun s ↦ G (EuclideanSpace.single 0 (s / L))) s =
      (closedBall (0 : Rn 1) 1).indicator G (EuclideanSpace.single 0 (s / L)) := by
    intro s
    have hiff : s ∈ Icc (-L) L ↔ EuclideanSpace.single 0 (s / L) ∈ closedBall (0 : Rn 1) 1 := by
      rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_div, abs_of_pos hL,
        div_le_one hL, abs_le, mem_Icc]
    by_cases hs : s ∈ Icc (-L) L
    · rw [indicator_of_mem hs, indicator_of_mem (hiff.1 hs)]
    · rw [indicator_of_notMem hs, indicator_of_notMem (mt hiff.2 hs)]
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_closedBall]
  simp_rw [h]
  rw [Measure.integral_comp_div fun u ↦
      (closedBall (0 : Rn 1) 1).indicator G (EuclideanSpace.single 0 u),
    integral_single_one, abs_of_pos hL, smul_eq_mul]

/-- The integral of a product of functions of the coordinates, over a set which is in a cube in
some orthonormal coordinates. -/
private lemma setIntegral_prod_le {S : Set (Rn n)} (hS : MeasurableSet S) (e : Rn n ≃ₗᵢ[ℝ] Rn n)
    (c : Rn n) {L : ℝ} (hmem : ∀ y ∈ S, ∀ i, e y i + c i ∈ Icc (-L) L) (g : Fin n → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) (hg0 : ∀ i s, 0 ≤ g i s) :
    ∫ y in S, ∏ i, g i (e y i + c i) ≤ ∏ i, ∫ s in Icc (-L) L, g i s := by
  set G : (Fin n → ℝ) → ℝ := fun t ↦ ∏ i, (Icc (-L) L).indicator (g i) (t i) with hG
  have hGi : Integrable G := Integrable.fintype_prod fun i ↦
    (integrable_indicator_iff measurableSet_Icc).2 (hg i).continuousOn.integrableOn_Icc
  have hT : MeasurePreserving (fun y : Rn n ↦ e y + c) :=
    (measurePreserving_add_right volume c).comp e.measurePreserving
  have hTe : MeasurableEmbedding (fun y : Rn n ↦ e y + c) :=
    (e.toHomeomorph.trans (Homeomorph.addRight c)).measurableEmbedding
  have hof := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hofe := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
  have hmp := hof.comp hT
  have hemb := hofe.comp hTe
  have hi : Integrable fun y : Rn n ↦ G (fun i ↦ (e y + c) i) :=
    (hmp.integrable_comp_emb hemb).2 hGi
  have hval : ∫ y : Rn n, G (fun i ↦ (e y + c) i) = ∏ i, ∫ s in Icc (-L) L, g i s := by
    refine (hmp.integral_comp hemb G).trans ?_
    rw [hG, integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_congr rfl fun i _ ↦ integral_indicator measurableSet_Icc
  rw [← hval]
  have heq : ∫ y in S, ∏ i, g i (e y i + c i) = ∫ y in S, G (fun i ↦ (e y + c) i) := by
    refine setIntegral_congr_fun hS fun y hy ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    exact (indicator_of_mem (hmem y hy i) (g i)).symm
  rw [heq]
  exact setIntegral_le_integral hi (Eventually.of_forall fun y ↦
    Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun s _ ↦ hg0 i s) _)

/-- The properties of the one-dimensional kernels that are used for the peak polynomials: the lower
bound near the diagonal and the estimate of the norm. -/
private lemma exists_line_kernel (hφ : IsCutoff φ) :
    ∃ A εA B : ℝ, 0 < A ∧ 0 < εA ∧ 0 < B ∧ ∀ j : ℕ, 1 ≤ j → ∀ X ∈ closedBall (0 : Rn 1) 1,
      (∀ T ∈ closedBall (0 : Rn 1) 1, ballDist X T ≤ εA / j →
        ballSize 1 (1 / 2) j X ≤ A * locKernel (1 / 2) φ j X T) ∧
      ∫ w in closedBall (0 : Rn 1) 1, locKernel (1 / 2) φ j X w ^ 2 ≤
        B * ballSize 1 (1 / 2) j X := by
  have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have hμ := isAdmissible_ballMeasure (n := 1) le_rfl ha
  obtain ⟨K, hK, -⟩ := hμ.exists_isPolyKernel
  obtain ⟨Cn', ε, hCn, hε, hε1, hnear⟩ := exists_locKernel_bounds_near (n := 1) le_rfl ha hφ
  obtain ⟨Cd, hCd, hdiag⟩ := exists_diag_bounds_ball (n := 1) le_rfl ha hK
  have hm := ballMass_pos (n := 1) le_rfl ha
  refine ⟨2 * Cn', ε, ballMass 1 (1 / 2) ^ 2 * (Cd * 4), by positivity, hε, by positivity,
    fun j hj X hX ↦ ⟨fun T hT hXT ↦ ?_, ?_⟩⟩
  · have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hlow := (hnear j hj X hX T hT hXT).1
    have hsl := ballSize_le_mul (n := 1) ha hj hT hX
    rw [h1, Real.rpow_one, ballDist_comm] at hsl
    have hle : j * ballDist X T ≤ 1 := ((le_div_iff₀' hj0).1 hXT).trans hε1
    have hVT := ballSize_pos (n := 1) (1 / 2) hj T
    have h2 : ballSize 1 (1 / 2) j X ≤ ballSize 1 (1 / 2) j T * 2 :=
      hsl.trans (mul_le_mul_of_nonneg_left (by linarith) hVT.le)
    rw [inv_mul_le_iff₀ hCn] at hlow
    linarith
  · have hnorm := (diag_le_integral_locKernel_sq_le_diag (n := 1) le_rfl ha hφ hK j X).2
    have h2j : 1 ≤ 2 * j := by omega
    have hd := (hdiag (2 * j) h2j X hX).2
    have hmu : ballMeasure 1 (1 / 2) = volume.restrict (closedBall (0 : Rn 1) 1) := by
      rw [ballMeasure_half]
      refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
      · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]
      · rw [closedBall_sdiff_ball]
        exact Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero
    have h24 : ballSize 1 (1 / 2) (2 * j) X ≤ 4 * ballSize 1 (1 / 2) j X := by
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hh : 0 ≤ height X := Real.sqrt_nonneg _
      rw [ballSize, ballSize, h1, Real.rpow_one, Real.rpow_one, pow_one, pow_one, Nat.cast_mul,
        Nat.cast_ofNat, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have e : (1 : ℝ) / j = 2 * (1 / (2 * j)) := by ring
      have : (0 : ℝ) ≤ 1 / (2 * j) := by positivity
      have : height X + 1 / j ≤ 2 * (height X + 1 / (2 * j)) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg zero_le_two hj0.le)]
    have h := hnorm.trans (hd.trans (mul_le_mul_of_nonneg_left h24 hCd.le))
    rw [hmu, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
    exact h.trans_eq (by ring)

/-- The function `u √(2 - u²)` is Lipschitz on `[0, 1]`. -/
private lemma abs_mul_sqrt_sub_le {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |u * √(2 - u ^ 2) - v * √(2 - v ^ 2)| ≤ 2 * |u - v| := by
  have key : ∀ w ∈ Icc (0 : ℝ) 1, w ≤ w * √(2 - w ^ 2) ∧ (w * √(2 - w ^ 2)) ^ 2 =
      w ^ 2 * (2 - w ^ 2) := by
    intro w hw
    have h2 : w ^ 2 ≤ 1 := pow_le_one₀ hw.1 hw.2
    refine ⟨le_mul_of_one_le_right hw.1 (Real.one_le_sqrt.2 (by linarith)), ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  obtain ⟨hA, hA2⟩ := key u hu
  obtain ⟨hB, hB2⟩ := key v hv
  set A := u * √(2 - u ^ 2)
  set B := v * √(2 - v ^ 2)
  rcases (add_nonneg hu.1 hv.1).eq_or_lt with h0 | h0
  · have hu0 : u = 0 := by linarith [hu.1, hv.1]
    have hv0 : v = 0 := by linarith [hu.1, hv.1]
    simp [A, B, hu0, hv0]
  have hAB : 0 < A + B := by linarith
  refine le_of_mul_le_mul_right ?_ hAB
  have e : (A - B) * (A + B) = (u - v) * ((u + v) * (2 - u ^ 2 - v ^ 2)) := by
    linear_combination hA2 - hB2
  have h2 : 0 ≤ 2 - u ^ 2 - v ^ 2 := by
    have := pow_le_one₀ (n := 2) hu.1 hu.2
    have := pow_le_one₀ (n := 2) hv.1 hv.2
    linarith
  calc |A - B| * (A + B) = |(A - B) * (A + B)| := by rw [abs_mul, abs_of_pos hAB]
    _ = |u - v| * ((u + v) * (2 - u ^ 2 - v ^ 2)) := by
        rw [e, abs_mul, abs_of_nonneg (mul_nonneg h0.le h2)]
    _ ≤ |u - v| * ((A + B) * 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact mul_le_mul (add_le_add hA hB) (by nlinarith [sq_nonneg u, sq_nonneg v]) h2 hAB.le
    _ = 2 * |u - v| * (A + B) := by ring

/-- The height of the point `1 - s` of the line. -/
private lemma height_single_one_sub {s : ℝ} (hs : 0 ≤ s) :
    height (EuclideanSpace.single (0 : Fin 1) (1 - s)) = √s * √(2 - √s ^ 2) := by
  rw [height, PiLp.norm_single, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs, ← Real.sqrt_mul hs]
  congr 1
  ring

/-- The anisotropic distance in the first coordinate of the cube: the points `1 - d / L` and
`1 - τ / L` of the line. -/
private lemma ballDist_single_le {d τ L : ℝ} (hd : 0 ≤ d) (hτ : 0 ≤ τ) (hdL : d ≤ L) (hτL : τ ≤ L)
    (hL : 1 ≤ L) :
    ballDist (EuclideanSpace.single (0 : Fin 1) (1 - d / L))
      (EuclideanSpace.single 0 (1 - τ / L)) ≤ 5 * |√τ - √d| := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hunit : ∀ t : ℝ, 0 ≤ t → t ≤ L →
      EuclideanSpace.single (0 : Fin 1) (1 - t / L) ∈ closedBall (0 : Rn 1) 1 := by
    intro t ht htL
    have h1 : t / L ≤ 1 := (div_le_one hL0).2 htL
    have h2 : 0 ≤ t / L := div_nonneg ht hL0.le
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  set Δ := |√τ - √d| with hΔ
  have hΔ0 : 0 ≤ Δ := abs_nonneg _
  have hsd : √d ≤ √L := Real.sqrt_le_sqrt hdL
  have hst : √τ ≤ √L := Real.sqrt_le_sqrt hτL
  have hsL1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have hsL : √L ^ 2 = L := Real.sq_sqrt hL0.le
  -- the distance of the points
  have h1 : |(1 - d / L) - (1 - τ / L)| ≤ 2 * Δ := by
    have e : (1 - d / L) - (1 - τ / L) = (√τ - √d) * (√τ + √d) / L := by
      have : (√τ - √d) * (√τ + √d) = τ - d := by
        linear_combination Real.sq_sqrt hτ - Real.sq_sqrt hd
      rw [this]
      ring
    rw [e, abs_div, abs_mul, abs_of_pos hL0,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg τ) (Real.sqrt_nonneg d)), ← hΔ,
      div_le_iff₀ hL0]
    have : √τ + √d ≤ 2 * L := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hΔ0]
  -- the distance of the heights
  have h2 : |√(d / L) - √(τ / L)| ≤ Δ := by
    rw [Real.sqrt_div hd, Real.sqrt_div hτ, ← sub_div, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg L), abs_sub_comm, ← hΔ]
    exact div_le_self hΔ0 hsL1
  have hIcc : ∀ t : ℝ, t ≤ L → √(t / L) ∈ Icc (0 : ℝ) 1 := fun t htL ↦
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 ((div_le_one hL0).2 htL)⟩
  have h3 : |height (EuclideanSpace.single (0 : Fin 1) (1 - d / L)) -
      height (EuclideanSpace.single (0 : Fin 1) (1 - τ / L))| ≤ 2 * Δ := by
    rw [height_single_one_sub (div_nonneg hd hL0.le), height_single_one_sub (div_nonneg hτ hL0.le)]
    exact (abs_mul_sqrt_sub_le (hIcc d hdL) (hIcc τ hτL)).trans
      (mul_le_mul_of_nonneg_left h2 zero_le_two)
  have h := (chord_bounds (hunit d hd hdL) (hunit τ hτ hτL)).1
  rw [PiLp.dist_single_same, Real.dist_eq] at h
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at h4 h5
  rw [sq_abs] at h
  have h6 := (ballDist_mem_Icc (EuclideanSpace.single (0 : Fin 1) (1 - d / L))
    (EuclideanSpace.single 0 (1 - τ / L))).1
  have h7 : 2 / Real.pi * ballDist (EuclideanSpace.single (0 : Fin 1) (1 - d / L))
      (EuclideanSpace.single 0 (1 - τ / L)) ≤ 3 * Δ := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    nlinarith [sq_nonneg Δ]
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h7
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- The size of the domain is bounded in bounded degrees. -/
private lemma domainSize_le_pow {k : ℕ} (hk : 1 ≤ k) (x : Rn n) :
    domainSize Ω k x ≤ (k : ℝ) ^ (n + 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h : (1 : ℝ) / k ≤ √(bdDist Ω x) + 1 / k := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  rw [domainSize, div_le_iff₀ (lt_of_lt_of_le (by positivity) h), pow_succ, mul_assoc]
  refine le_mul_of_one_le_right (by positivity) ?_
  refine le_of_eq_of_le (mul_one_div_cancel hk0.ne').symm ?_
  exact mul_le_mul_of_nonneg_left h hk0.le

/-- The cube of `exists_cube`, seen as a product of segments, and the distances in each
coordinate: in coordinates, `x` and the points `y` of `Ω` are points of the unit segment. -/
private lemma exists_cube_coord (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ L M : ℝ, 1 ≤ L ∧ 0 < M ∧ ∀ x ∈ Ω, ∃ (e : Rn n ≃ₗᵢ[ℝ] Rn n) (c : Rn n) (i₀ : Fin n),
      (∀ y ∈ Ω, ∀ i, |e y i + c i| ≤ L) ∧
      (∀ y ∈ Ω, ∀ i, ballDist (EuclideanSpace.single (0 : Fin 1) ((e x i + c i) / L))
        (EuclideanSpace.single 0 ((e y i + c i) / L)) ≤ M * modelDist Ω x y) ∧
      height (EuclideanSpace.single (0 : Fin 1) ((e x i₀ + c i₀) / L)) ≤ 2 * √(bdDist Ω x) := by
  obtain ⟨L, C, hL, _, hcube⟩ := hΩ.exists_cube hn
  obtain ⟨Cr, hCr, hlip⟩ := ballDist_le_mul_dist (n := 1) (r := 1 / 2) (by norm_num)
  have : 0 < L := one_pos.trans_le hL
  refine ⟨2 * L, max Cr (5 * C), by linarith, lt_max_of_lt_left hCr, fun x hx ↦ ?_⟩
  obtain ⟨e, c, i₀, hmem, hdist, hxd, hrest⟩ := hcube x hx
  set c' : Rn n := c + EuclideanSpace.single i₀ L with hc'
  have h0 : ∀ y : Rn n, e y i₀ + c' i₀ = 2 * L - (L - (e y i₀ + c i₀)) := fun y ↦ by
    simp only [hc', PiLp.add_apply, PiLp.single_apply, ite_true]
    ring
  have hne : ∀ y : Rn n, ∀ i ≠ i₀, e y i + c' i = e y i + c i := fun y i hi ↦ by
    simp [hc', hi]
  have hτ : ∀ y ∈ Ω, L - (e y i₀ + c i₀) ∈ Icc 0 (2 * L) := fun y hy ↦ by
    have h := hmem y hy i₀
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have h2L : 0 < 2 * L := by linarith
  have hb : ∀ y : Rn n, (e y i₀ + c' i₀) / (2 * L) = 1 - (L - (e y i₀ + c i₀)) / (2 * L) :=
    fun y ↦ by rw [h0, sub_div, div_self h2L.ne']
  have hhalf : ∀ y ∈ Ω, ∀ i ≠ i₀,
      EuclideanSpace.single (0 : Fin 1) ((e y i + c' i) / (2 * L)) ∈ closedBall 0 (1 / 2) := by
    intro y hy i hi
    have h := hmem y hy i
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, hne y i hi, abs_div,
      abs_of_pos h2L, div_le_iff₀ h2L]
    have : |e y i + c i| ≤ L := abs_le.2 ⟨h.1.le, h.2.le⟩
    linarith
  have hd := hτ x hx
  rw [hxd] at hd
  refine ⟨e, c', i₀, fun y hy i ↦ ?_, fun y hy i ↦ ?_, ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [h0, abs_le]
      have h := hτ y hy
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · rw [hne y i hi]
      have h := hmem y hy i
      exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hρ : 0 ≤ modelDist Ω x y := add_nonneg dist_nonneg (abs_nonneg _)
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [hb x, hb y, hxd]
      have hτy := hτ y hy
      refine (ballDist_single_le hd.1 hτy.1 hd.2 hτy.2 (by linarith)).trans ?_
      refine (mul_le_mul_of_nonneg_left (hdist y hy).2 (by norm_num)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hρ
    · refine (hlip _ (hhalf x hx i hi) _ (hhalf y hy i hi)).trans ?_
      refine mul_le_mul (le_max_left _ _) ?_ dist_nonneg (le_max_of_le_left hCr.le)
      rw [PiLp.dist_single_same, Real.dist_eq, hne x i hi, hne y i hi, ← sub_div, abs_div,
        abs_of_pos h2L, add_sub_add_right_eq_sub]
      have h1 : |e x i - e y i| ≤ dist x y := by
        rw [← e.dist_map x y, dist_eq_norm, ← Real.norm_eq_abs, ← PiLp.sub_apply]
        exact PiLp.norm_apply_le _ i
      exact (div_le_self (abs_nonneg _) (by linarith)).trans
        (h1.trans (le_add_of_nonneg_right (abs_nonneg _)))
  · rw [hb x, hxd, height_single_one_sub (div_nonneg hd.1 h2L.le)]
    have h1 : √(bdDist Ω x / (2 * L)) ≤ √(bdDist Ω x) :=
      Real.sqrt_le_sqrt (div_le_self hd.1 (by linarith))
    have h2 : √(2 - √(bdDist Ω x / (2 * L)) ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      exact (sub_le_self _ (sq_nonneg _)).trans (by norm_num)
    exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)

/-- The product of the sizes of the one-dimensional kernels is at least the size of the domain. -/
private lemma domainSize_le_prod_ballSize {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hjk : k ≤ 4 * n * j) (x : Rn n) (X : Fin n → Rn 1) (i₀ : Fin n)
    (hX : height (X i₀) ≤ 2 * √(bdDist Ω x)) :
    domainSize Ω k x ≤ (16 * (n : ℝ) ^ 2) ^ n * ∏ i, ballSize 1 (1 / 2) j (X i) := by
  have hn : 1 ≤ n := by
    have := i₀.isLt
    omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h4 : (k : ℝ) ≤ 4 * n * j := by exact_mod_cast hjk
  set s := √(bdDist Ω x) + 1 / k with hs
  have hs0 : 0 < s := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
  set w : ℝ := k / (16 * n ^ 2) with hw
  have hw0 : 0 ≤ w := by positivity
  have hV : ∀ i, ballSize 1 (1 / 2) j (X i) = j / (height (X i) + 1 / j) := fun i ↦ by
    rw [ballSize, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, pow_one]
  have hj1 : (1 : ℝ) / j ≤ 4 * n * (1 / k) := by
    rw [mul_one_div, div_le_div_iff₀ hj0 hk0, one_mul]
    exact h4
  have hwj : w * (4 * n) ≤ j := by
    rw [hw, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 4 * n by positivity)]
  have hfac : ∀ i, w * (if i = i₀ then s⁻¹ else 1) ≤ ballSize 1 (1 / 2) j (X i) := by
    intro i
    have hh : 0 ≤ height (X i) := Real.sqrt_nonneg _
    have hden : 0 < height (X i) + 1 / j := add_pos_of_nonneg_of_pos hh (by positivity)
    rw [hV, le_div_iff₀ hden]
    split_ifs with hi
    · subst hi
      have h1 : height (X i) + 1 / j ≤ 4 * n * s := by
        rw [hs, mul_add]
        refine add_le_add (hX.trans ?_) hj1
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      calc w * s⁻¹ * (height (X i) + 1 / j) ≤ w * s⁻¹ * (4 * n * s) := by
            exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hw0 (inv_nonneg.2 hs0.le))
        _ = w * (4 * n) := by field_simp
        _ ≤ j := hwj
    · have h1 : height (X i) ≤ 1 := by
        rw [height, Real.sqrt_le_one]
        linarith [sq_nonneg ‖X i‖]
      have h2 : (1 : ℝ) / j ≤ 1 := by
        rw [div_le_one hj0]
        exact_mod_cast hj
      rw [mul_one]
      exact (mul_le_mul_of_nonneg_left (show height (X i) + 1 / j ≤ 4 * n by linarith) hw0).trans
        hwj
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun i ↦ w * (if i = i₀ then s⁻¹ else 1))
    (fun i _ ↦ mul_nonneg hw0 (by split_ifs <;> positivity)) fun i _ ↦ hfac i
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite_eq' Finset.univ i₀, ite_eq_left (Finset.mem_univ _)] at h
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [domainSize, ← hs, hw, div_pow, div_eq_mul_inv (G := ℝ)]
  field_simp

/-- The products of one-dimensional kernels in orthonormal coordinates are polynomials. -/
private lemma prod_line_mem_polySpace (φ : ℝ → ℝ) (j : ℕ) (e : Rn n ≃ₗᵢ[ℝ] Rn n) (c : Rn n)
    (L : ℝ) (X : Fin n → Rn 1) (a : Fin n → ℝ) :
    (fun y ↦ ∏ i, a i * locKernel (1 / 2) φ j (X i)
      (EuclideanSpace.single 0 ((e y i + c i) / L))) ∈ polySpace n (n * (2 * j)) := by
  have hfac : ∀ i ∈ Finset.univ, (fun y ↦ a i * locKernel (1 / 2) φ j (X i)
      (EuclideanSpace.single 0 ((e y i + c i) / L))) ∈ polySpace n (2 * j) := by
    intro i _
    set T : Rn n →L[ℝ] Rn 1 := L⁻¹ • (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i ∘L
      (e.toContinuousLinearEquiv : Rn n →L[ℝ] Rn n)).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have h := Submodule.smul_mem _ (a i) (comp_affine_mem_polySpace
      (locKernel_mem_polySpace (1 / 2) φ j (X i)) T (EuclideanSpace.single 0 (c i / L)))
    have eq : (fun y ↦ a i * locKernel (1 / 2) φ j (X i)
        (EuclideanSpace.single 0 ((e y i + c i) / L))) = a i • fun y ↦
          locKernel (1 / 2) φ j (X i) (T y + EuclideanSpace.single 0 (c i / L)) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      congr 2
      ext m
      rw [Subsingleton.elim m 0]
      simp [T, div_eq_inv_mul, mul_add]
    rw [eq]
    exact h
  have h := prod_mem_polySpace Finset.univ _ _ hfac
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- The peak polynomials in the degrees `k ≥ 2 n`. -/
private lemma exists_peak_large (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ k : ℕ, 2 * n ≤ k → ∀ x ∈ Ω, ∃ q ∈ polySpace n k,
      (∀ y ∈ distBall (modelDist Ω) Ω x (ε / k), 1 ≤ q y) ∧
        ∫ y in Ω, q y ^ 2 ≤ C / domainSize Ω k x := by
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨A, εA, B, hA, hεA, hB, hline⟩ := exists_line_kernel hφ
  obtain ⟨L, M, hL, hM, hcube⟩ := exists_cube_coord hn hΩ
  have hL0 : 0 < L := one_pos.trans_le hL
  refine ⟨(A ^ 2 * L * B) ^ n * (16 * (n : ℝ) ^ 2) ^ n, εA / M, by positivity, by positivity,
    fun k hk x hx ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have : (0 : ℝ) < k := by exact_mod_cast hk1
  set j := k / (2 * n)
  have hj1 : 1 ≤ j := (Nat.one_le_div_iff (by omega)).2 hk
  have hjk : 2 * n * j ≤ k := Nat.mul_div_le k (2 * n)
  have hkj : k ≤ 4 * n * j := by
    have h1 : k < 2 * n * (j + 1) := Nat.lt_mul_div_succ k (by omega)
    have h2 : 2 * n * 1 ≤ 2 * n * j := Nat.mul_le_mul_left _ hj1
    nlinarith
  have hjk' : j ≤ k := Nat.div_le_self _ _
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  obtain ⟨e, c, i₀, hmem, hρ, hh⟩ := hcube x hx
  set X : Fin n → Rn 1 := fun i ↦ EuclideanSpace.single 0 ((e x i + c i) / L)
  have hunit : ∀ y ∈ Ω, ∀ i,
      EuclideanSpace.single (0 : Fin 1) ((e y i + c i) / L) ∈ closedBall (0 : Rn 1) 1 := by
    intro y hy i
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_div, abs_of_pos hL0,
      div_le_one hL0]
    exact hmem y hy i
  have hX : ∀ i, X i ∈ closedBall (0 : Rn 1) 1 := hunit x hx
  set V : Fin n → ℝ := fun i ↦ ballSize 1 (1 / 2) j (X i)
  have hV : ∀ i, 0 < V i := fun i ↦ ballSize_pos _ hj1 _
  set ℓ : Fin n → ℝ → ℝ := fun i t ↦
    A / V i * locKernel (1 / 2) φ j (X i) (EuclideanSpace.single 0 (t / L)) with hℓ
  have hℓc : ∀ i, Continuous (ℓ i) := fun i ↦ by
    refine continuous_const.mul ((continuous_locKernel_snd (1 / 2) φ j (X i)).comp ?_)
    have e : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (t / L)) =
        fun t ↦ (t / L) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext t
      ext m
      rw [Subsingleton.elim m 0]
      simp
    rw [e]
    exact (continuous_id.div_const L).smul continuous_const
  refine ⟨fun y ↦ ∏ i, ℓ i (e y i + c i), ?_, ?_, ?_⟩
  · refine polySpace_mono ?_ (prod_line_mem_polySpace φ j e c L X fun i ↦ A / V i)
    calc n * (2 * j) = 2 * n * j := by ring
      _ ≤ k := hjk
  · rintro y ⟨hy, hxy⟩
    refine Finset.one_le_prod₀ fun i _ ↦ ?_
    have hdist : ballDist (X i) (EuclideanSpace.single 0 ((e y i + c i) / L)) ≤ εA / j := by
      refine (hρ y hy i).trans ?_
      refine (mul_le_mul_of_nonneg_left hxy.le hM.le).trans ?_
      rw [mul_div_assoc', mul_div_cancel₀ _ hM.ne']
      exact div_le_div_of_nonneg_left hεA.le hj0 (by exact_mod_cast hjk')
    have h := (hline j hj1 (X i) (hX i)).1 _ (hunit y hy i) hdist
    change 1 ≤ ℓ i (e y i + c i)
    rw [hℓ]
    dsimp only
    rw [div_mul_eq_mul_div, one_le_div (hV i)]
    exact h
  · have hmemI : ∀ y ∈ Ω, ∀ i, e y i + c i ∈ Icc (-L) L := fun y hy i ↦ abs_le.1 (hmem y hy i)
    have h1 := setIntegral_prod_le hΩ.isOpen.measurableSet e c hmemI (fun i s ↦ ℓ i s ^ 2)
      (fun i ↦ (hℓc i).pow 2) (fun _ _ ↦ sq_nonneg _)
    have h2 : ∀ i, ∫ s in Icc (-L) L, ℓ i s ^ 2 ≤ A ^ 2 * L * B * (V i)⁻¹ := by
      intro i
      simp only [hℓ, mul_pow]
      rw [integral_const_mul,
        setIntegral_Icc_single (fun w ↦ locKernel (1 / 2) φ j (X i) w ^ 2) hL0]
      have h := (hline j hj1 (X i) (hX i)).2
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hL0.le)
        (sq_nonneg _)).trans_eq ?_
      change (A / V i) ^ 2 * (L * (B * V i)) = _
      have := (hV i).ne'
      field_simp
    have h3 := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ ↦ integral_nonneg fun s ↦ sq_nonneg (ℓ i s)) fun i _ ↦ h2 i
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib] at h3
    have h4 := domainSize_le_prod_ballSize (Ω := Ω) hk1 hj1 hkj x X i₀ hh
    change domainSize Ω k x ≤ _ * ∏ i, V i at h4
    have hP : 0 < ∏ i, V i := Finset.prod_pos fun i _ ↦ hV i
    have hdom := domainSize_pos Ω hk1 x
    simp only [← Finset.prod_pow]
    refine (h1.trans h3).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ hP hdom, mul_assoc ((A ^ 2 * L * B) ^ n)]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **Peak polynomials.** The products of one-dimensional kernels in a cube that contains `Ω`, used
in the proof of the necessity in Theorem 6. -/
theorem IsSmoothConvexDomain.exists_peak (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω, ∃ q ∈ polySpace n k,
      (∀ y ∈ distBall (modelDist Ω) Ω x (ε / k), 1 ≤ q y) ∧
        ∫ y in Ω, q y ^ 2 ≤ C / domainSize Ω k x := by
  obtain ⟨C, ε, hC, hε, h⟩ := exists_peak_large hn hΩ
  set C' : ℝ := volume.real Ω * (2 * (n : ℝ)) ^ (n + 1)
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨C + C', ε, by positivity, hε, fun k hk x hx ↦ ?_⟩
  have hdom := domainSize_pos Ω hk x
  rcases le_or_gt (2 * n) k with hkn | hkn
  · obtain ⟨q, hq, h1, h2⟩ := h k hkn x hx
    exact ⟨q, hq, h1, h2.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC'0) hdom.le)⟩
  refine ⟨fun _ ↦ 1, const_mem_polySpace 1 k, fun _ _ ↦ le_rfl, ?_⟩
  simp only [one_pow]
  rw [le_div_iff₀ hdom, setIntegral_const, smul_eq_mul, mul_one]
  refine le_trans ?_ (le_add_of_nonneg_left hC.le)
  refine mul_le_mul_of_nonneg_left ((domainSize_le_pow hk x).trans ?_) measureReal_nonneg
  exact pow_le_pow_left₀ k.cast_nonneg (by exact_mod_cast hkn.le) _

/-- **Theorem 3**, with the function `domainSize`. -/
theorem IsSmoothConvexDomain.exists_diag_bounds (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel (volume.restrict Ω) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω,
      C⁻¹ * domainSize Ω k x ≤ K k x x ∧ K k x x ≤ C * domainSize Ω k x := by
  have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hμ := hΩ.isAdmissible
  have hμb := isAdmissible_ballMeasure (n := n) hn ha
  obtain ⟨Kb, hKb, -⟩ := hμb.exists_isPolyKernel
  obtain ⟨Cd, hCd, hdiag⟩ := exists_diag_bounds_ball hn ha hKb
  obtain ⟨r, C₀, hr, -, had⟩ := hΩ.exists_isAdaptedBall hn
  obtain ⟨Cv, hCv, hsize⟩ := exists_ballSize_domainSize hn hΩ hr C₀
  obtain ⟨Cp, ε, hCp, hε, hpeak⟩ := hΩ.exists_peak hn
  set C₂ : ℝ := Cd * Cv * (r ^ n)⁻¹ with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨Cp + C₂, by positivity, fun k hk x hx ↦ ⟨?_, ?_⟩⟩
  · -- the peak polynomial
    have : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨q, hq, h1, h2⟩ := hpeak k hk x hx
    have hxx : x ∈ distBall (modelDist Ω) Ω x (ε / k) := by
      refine ⟨hx, ?_⟩
      simp only [modelDist, dist_self, sub_self, abs_zero, add_zero]
      positivity
    have h3 := (hK k).sq_le (hμ.isL2Space k) hq x
    have hdom := domainSize_pos Ω hk x
    have hKx := hK.diag_pos hμ k x
    have h4 : 1 ≤ K k x x * (Cp / domainSize Ω k x) :=
      (one_le_pow₀ (h1 x hxx)).trans (h3.trans (mul_le_mul_of_nonneg_left h2 hKx.le))
    rw [mul_div_assoc', le_div_iff₀ hdom, one_mul] at h4
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h4.trans (by
      rw [mul_comm (K k x x)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂0.le) hKx.le)
  · -- comparison with the kernel of the adapted ball
    obtain ⟨p, hp⟩ := had x hx
    set q : Rn n → ℝ := K k x
    have hq : q ∈ polySpace n k := (hK k).mem x
    have hqc := continuous_of_mem_polySpace hq
    have hdiag_eq : K k x x = ∫ y in Ω, q y ^ 2 := (hK k).diag_eq x
    have hKx := hK.diag_pos hμ k x
    set x' := r⁻¹ • (x - p)
    have hx'1 := norm_scaled_le hr (mem_ball_of_isAdaptedBall hn hΩ hr hx hp)
    have hback : ∀ y : Rn n, r • (r⁻¹ • (y - p)) + p = y := fun y ↦ by
      rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
    have h1 := (hKb k).sq_le (hμb.isL2Space k) (comp_scale_mem_polySpace hq p r) x'
    have h2 := setIntegral_ball_scale p hr fun z ↦ q (r • z + p) ^ 2
    simp only [hback] at h2
    rw [ballMeasure_half] at h1
    rw [show q (r • x' + p) = q x from congrArg q (hback x)] at h1
    have h3 : ∫ y in ball p r, q y ^ 2 ≤ ∫ y in Ω, q y ^ 2 :=
      setIntegral_mono_set ((hμ.integrable (hqc.pow 2)))
        (Eventually.of_forall fun y ↦ sq_nonneg _) (Eventually.of_forall hp.subset)
    have h4 : ∫ z in ball (0 : Rn n) 1, q (r • z + p) ^ 2 ≤ (r ^ n)⁻¹ * K k x x := by
      rw [le_inv_mul_iff₀ (pow_pos hr n), ← h2, hdiag_eq]
      exact h3
    have h5 : Kb k x' x' ≤ Cd * (Cv * domainSize Ω k x) :=
      ((hdiag k hk x' hx'1).2).trans (mul_le_mul_of_nonneg_left (hsize k hk x hx p hp) hCd.le)
    have hKb0 := (hKb.diag_pos hμb k x').le
    have h6 : K k x x * K k x x ≤ C₂ * domainSize Ω k x * K k x x := by
      rw [← sq]
      refine h1.trans ((mul_le_mul h5 h4 (integral_nonneg fun _ ↦ sq_nonneg _)
        (hKb0.trans h5)).trans_eq ?_)
      rw [hC₂]
      ring
    refine (le_of_mul_le_mul_right h6 hKx).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCp.le) (domainSize_pos Ω hk x).le

end PolyInterp
