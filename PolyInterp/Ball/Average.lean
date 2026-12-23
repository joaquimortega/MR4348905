/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Hilbert.PolySpace
public import PolyInterp.Zonal.Basic

import PolyInterp.Ball.Slicing
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Averages of zonal functions on the ball

For a polynomial `g` in one variable, the kernel
`T_g(x, y) = ∫ g(⟨x, y⟩ + u √(1 - |x|²) √(1 - |y|²)) dτ_a(u)` on the unit ball, where
`τ_a` is the probability measure on `[-1, 1]` with density
`c (1 - u²)^{a - 1}`, and half the sum of the masses at `±1` for `a = 0`. The main result is
`exists_integral_mul_zonalKer`: the integral of `T_g(x, ·)` against a polynomial for the measure
`μ_a` is a one-variable integral for the weight of the Gegenbauer polynomials with parameter
`a + (n - 1) / 2`. The reproducing kernels of the ball (Xu) and the kernels of Petrushev and Xu are
of this form. See `blueprint/C_ball.md`.

The changes of variables are in `PolyInterp.Ball.Slicing`.

## Implementation notes

* `exists_integral_mul_zonalKer` is proved first for `a > 0` with the additional bound
  `|Q| ≤ max |q|` on `[-1, 1]` (`exists_reduction_of_pos`); the case `a = 0` is the limit along
  `a = 1 / (j + 1)`.
* The moments of `τ_a` tend to `1` as `a → 0⁺` by the estimate `|∫ u^{2i} dτ_a - 1| ≤ 4 i a`,
  instead of the formula with the Pochhammer symbols.
* The rotation that sends the last vector of the basis to the point over `x` is a reflection.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

open Polynomial

variable {n : ℕ} {a : ℝ}

/-- The last coordinate `√(1 - |x|²)` of the point of the sphere of `ℝⁿ⁺¹` over the point `x` of the
ball. -/
def height (x : Rn n) : ℝ := √(1 - ‖x‖ ^ 2)

/-- The height is nonnegative. -/
theorem height_nonneg (x : Rn n) : 0 ≤ height x := Real.sqrt_nonneg _

/-- The square of the height of a point of the ball. -/
theorem height_sq {x : Rn n} (hx : x ∈ closedBall 0 1) : height x ^ 2 = 1 - ‖x‖ ^ 2 := by
  rw [mem_closedBall_zero_iff] at hx
  exact Real.sq_sqrt (by nlinarith [norm_nonneg x])

/-- The parameter `α = a + n / 2 - 1` of the Jacobi polynomials that correspond to `μ_a` in
dimension `n`. -/
def ballParam (n : ℕ) (a : ℝ) : ℝ := a + n / 2 - 1

/-- In positive dimension and for `a ≥ 0` the parameter is at least `-1 / 2`. -/
theorem neg_half_le_ballParam (hn : 1 ≤ n) (ha : 0 ≤ a) : -1 / 2 ≤ ballParam n a := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold ballParam
  linarith

/-- The total mass of a Jacobi measure with parameters larger than `-1` is positive. -/
theorem jacobiMeasure_real_univ_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    0 < (jacobiMeasure α β).real univ := by
  rw [jacobiMeasure_real_univ hα hβ]
  exact mul_pos (by positivity) (ProbabilityTheory.beta_pos (by linarith) (by linarith))

/-- The probability measure `τ_a` on `[-1, 1]`. -/
def latMeasure (a : ℝ) : Measure ℝ :=
  if a = 0 then (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))
  else (jacobiMeasure (a - 1) (a - 1) univ)⁻¹ • jacobiMeasure (a - 1) (a - 1)

/-- `τ_a` is a probability measure. -/
theorem isProbabilityMeasure_latMeasure (ha : 0 ≤ a) : IsProbabilityMeasure (latMeasure a) := by
  unfold latMeasure
  split_ifs with h
  · refine ⟨?_⟩
    simp only [smul_apply, add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  · have h1 : -1 < a - 1 := by
      have := lt_of_le_of_ne ha (Ne.symm h)
      linarith
    have := isFiniteMeasure_jacobiMeasure h1 h1
    have h0 : jacobiMeasure (a - 1) (a - 1) univ ≠ 0 := by
      rw [jacobiMeasure_univ h1 h1, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos (by positivity) (ProbabilityTheory.beta_pos (by linarith) (by linarith))
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)

/-- `τ_a` is carried by `[-1, 1]`. -/
theorem ae_mem_latMeasure (a : ℝ) : ∀ᵐ u ∂latMeasure a, u ∈ Icc (-1 : ℝ) 1 := by
  unfold latMeasure
  split_ifs with h
  · refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _
    · exact (ae_dirac_iff measurableSet_Icc).2 (by norm_num)
    · exact (ae_dirac_iff measurableSet_Icc).2 (by norm_num)
  · exact Measure.ae_smul_measure
      ((ae_mem_Ioo_jacobiMeasure _ _).mono fun _ hu ↦ Ioo_subset_Icc_self hu) _

/-- The integral for `τ_0` is the mean of the values at `±1`. -/
theorem integral_latMeasure_zero (f : ℝ → ℝ) :
    ∫ u, f u ∂latMeasure 0 = 2⁻¹ * (f 1 + f (-1)) := by
  rw [latMeasure, ite_eq_left rfl, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]

/-- For `a ≠ 0` the integral for `τ_a` is the normalized integral for the Jacobi measure. -/
theorem integral_latMeasure_of_ne (ha : a ≠ 0) (f : ℝ → ℝ) :
    ∫ u, f u ∂latMeasure a = ((jacobiMeasure (a - 1) (a - 1)).real univ)⁻¹ *
      ∫ u, f u ∂jacobiMeasure (a - 1) (a - 1) := by
  rw [latMeasure, ite_eq_right ha, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    measureReal_def]

/-- The kernel `T_g(x, y)` for points of the ball. -/
def zonalAvg (a : ℝ) (g : ℝ[X]) (x y : Rn n) : ℝ :=
  ∫ u, g.eval (⟪x, y⟫ + u * (height x * height y)) ∂latMeasure a

/-- The polynomial in `x` and `y` that coincides with `T_g(x, y)` on the ball: the odd powers of `u`
have integral zero. -/
def zonalKer (a : ℝ) (g : ℝ[X]) (x y : Rn n) : ℝ :=
  ∑ m ∈ Finset.range (g.natDegree + 1), g.coeff m * ∑ i ∈ Finset.range (m / 2 + 1),
    (m.choose (2 * i) : ℝ) * (∫ u, u ^ (2 * i) ∂latMeasure a) * ⟪x, y⟫ ^ (m - 2 * i) *
      ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) ^ i

/-- A continuous function is integrable for `τ_a`. -/
private theorem integrable_latMeasure (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (latMeasure a) := by
  have := isProbabilityMeasure_latMeasure ha
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact .of_bound hf.aestronglyMeasurable C ((ae_mem_latMeasure a).mono fun u hu ↦ hC u hu)

/-- The odd moments of `τ_a` are zero. -/
private theorem integral_pow_latMeasure_of_odd (a : ℝ) {m : ℕ} (hm : Odd m) :
    ∫ u, u ^ m ∂latMeasure a = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · rw [integral_latMeasure_zero, one_pow, hm.neg_one_pow, add_neg_cancel, mul_zero]
  · rw [integral_latMeasure_of_ne h, integral_jacobiMeasure, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    set f : ℝ → ℝ := fun u ↦ ((1 - u) ^ (a - 1) * (1 + u) ^ (a - 1)) • u ^ m with hf
    have hodd : ∀ u, f (-u) = -f u := by
      intro u
      simp only [hf, smul_eq_mul, sub_neg_eq_add, ← sub_eq_add_neg, hm.neg_pow]
      ring
    have h1 := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
    simp_rw [hodd, intervalIntegral.integral_neg, neg_neg] at h1
    rw [show ∫ u in (-1 : ℝ)..1, f u = 0 by linarith, mul_zero]

/-- A sum whose terms of odd index vanish is the sum of the terms of even index. -/
private theorem sum_range_eq_sum_even {m : ℕ} (f : ℕ → ℝ) (hf : ∀ j, Odd j → f j = 0) :
    ∑ j ∈ Finset.range (m + 1), f j = ∑ i ∈ Finset.range (m / 2 + 1), f (2 * i) := by
  rw [← Finset.sum_image (g := fun i ↦ 2 * i) (f := f) (fun _ _ _ _ h ↦ by simpa using h)]
  refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hj' ↦ hf j ?_).symm
  · simp only [Finset.mem_image, Finset.mem_range] at hj ⊢
    omega
  · rw [← Nat.not_even_iff_odd]
    rintro ⟨i, rfl⟩
    refine hj' (Finset.mem_image.2 ⟨i, ?_, by ring⟩)
    simp only [Finset.mem_range] at hj ⊢
    omega

/-- The two kernels coincide on the ball. -/
theorem zonalKer_eq_zonalAvg (ha : 0 ≤ a) (g : ℝ[X]) {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) : zonalKer a g x y = zonalAvg a g x y := by
  have hpow : ∀ m : ℕ, ∫ u, (⟪x, y⟫ + u * (height x * height y)) ^ m ∂latMeasure a =
      ∑ i ∈ Finset.range (m / 2 + 1), (m.choose (2 * i) : ℝ) *
        (∫ u, u ^ (2 * i) ∂latMeasure a) * ⟪x, y⟫ ^ (m - 2 * i) *
          ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) ^ i := by
    intro m
    have e : ∀ u : ℝ, (⟪x, y⟫ + u * (height x * height y)) ^ m =
        ∑ j ∈ Finset.range (m + 1), u ^ j *
          ((height x * height y) ^ j * ⟪x, y⟫ ^ (m - j) * (m.choose j : ℝ)) := by
      intro u
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [e]
    rw [integral_finsetSum _ fun j _ ↦ integrable_latMeasure ha (by fun_prop)]
    simp_rw [integral_mul_const]
    rw [sum_range_eq_sum_even _ fun j hj ↦ by rw [integral_pow_latMeasure_of_odd a hj, zero_mul]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_mul (height x * height y), mul_pow (height x), height_sq hx, height_sq hy]
    ring
  rw [zonalAvg, zonalKer]
  simp_rw [eval_eq_sum_range]
  rw [integral_finsetSum _ fun m _ ↦ integrable_latMeasure ha (by fun_prop)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, hpow]

/-- The kernel is symmetric. -/
theorem zonalKer_comm (a : ℝ) (g : ℝ[X]) (x y : Rn n) : zonalKer a g x y = zonalKer a g y x := by
  simp only [zonalKer, real_inner_comm x y, mul_comm (1 - ‖x‖ ^ 2)]

/-- The kernel is linear in `g`. -/
theorem zonalKer_sum {ι : Type*} (a : ℝ) (s : Finset ι) (c : ι → ℝ) (g : ι → ℝ[X]) (x y : Rn n) :
    zonalKer a (∑ i ∈ s, C (c i) * g i) x y = ∑ i ∈ s, c i * zonalKer a (g i) x y := by
  set t : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range (m / 2 + 1),
    (m.choose (2 * i) : ℝ) * (∫ u, u ^ (2 * i) ∂latMeasure a) * ⟪x, y⟫ ^ (m - 2 * i) *
      ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) ^ i
  have h : ∀ p : ℝ[X], zonalKer a p x y = lsum (fun m ↦ LinearMap.mulRight ℝ (t m)) p := by
    intro p
    rw [lsum_apply, sum_over_range _ (fun _ ↦ map_zero _)]
    rfl
  simp_rw [h, ← smul_eq_C_mul, map_sum, map_smul, smul_eq_mul]

/-- As a function of `y` the kernel is a polynomial of degree at most the degree of `g`. -/
theorem zonalKer_mem_polySpace (a : ℝ) {g : ℝ[X]} {N : ℕ} (hg : g.natDegree ≤ N) (x : Rn n) :
    zonalKer a g x ∈ polySpace n N := by
  have e : zonalKer a g x = ∑ m ∈ Finset.range (g.natDegree + 1), g.coeff m •
      ∑ i ∈ Finset.range (m / 2 + 1),
        ((m.choose (2 * i) : ℝ) * (∫ u, u ^ (2 * i) ∂latMeasure a) * (1 - ‖x‖ ^ 2) ^ i) •
          fun y : Rn n ↦ ⟪x, y⟫ ^ (m - 2 * i) * (1 - ‖y‖ ^ 2) ^ i := by
    funext y
    simp only [zonalKer, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring
  rw [e]
  refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ <|
    Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
  rw [Finset.mem_range] at hm hi
  have h1 : (fun y : Rn n ↦ ⟪x, y⟫ ^ (m - 2 * i)) ∈ polySpace n (1 * (m - 2 * i)) := by
    simpa using polynomial_comp_mem_polySpace (q := X ^ (m - 2 * i)) (natDegree_X_pow_le _)
      (inner_mem_polySpace x)
  have h2 : (fun y : Rn n ↦ 1 - ‖y‖ ^ 2) ∈ polySpace n 2 :=
    Submodule.sub_mem _ (const_mem_polySpace 1 2) norm_sq_mem_polySpace
  have h3 : (fun y : Rn n ↦ (1 - ‖y‖ ^ 2) ^ i) ∈ polySpace n (2 * i) := by
    simpa using polynomial_comp_mem_polySpace (q := X ^ i) (natDegree_X_pow_le _) h2
  exact polySpace_mono (by omega) (mul_mem_polySpace h1 h3)

/-- The kernel is continuous. -/
theorem continuous_zonalKer (a : ℝ) (g : ℝ[X]) :
    Continuous fun p : Rn n × Rn n ↦ zonalKer a g p.1 p.2 := by
  unfold zonalKer
  fun_prop

/-- The argument of `g` in the definition of `T_g` is in `[-1, 1]`. -/
theorem inner_add_mul_height_mem {x y : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1)
    {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : ⟪x, y⟫ + u * (height x * height y) ∈ Icc (-1 : ℝ) 1 := by
  have key : |⟪x, y⟫| + height x * height y ≤ 1 := by
    refine (add_le_add_left (abs_real_inner_le_norm x y) _).trans ?_
    nlinarith [height_sq hx, height_sq hy, sq_nonneg (‖x‖ - ‖y‖),
      sq_nonneg (height x - height y)]
  have h0 : 0 ≤ height x * height y := mul_nonneg (height_nonneg x) (height_nonneg y)
  have h1 : |u * (height x * height y)| ≤ height x * height y := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_left h0 (abs_le.2 hu)
  exact abs_le.1 ((abs_add_le _ _).trans ((add_le_add_right h1 _).trans key))

/-- A bound of `g` on `[-1, 1]` is a bound of the kernel on the ball. -/
theorem abs_zonalKer_le (ha : 0 ≤ a) {g : ℝ[X]} {M : ℝ}
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, |g.eval t| ≤ M) {x y : Rn n}
    (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) : |zonalKer a g x y| ≤ M := by
  have := isProbabilityMeasure_latMeasure ha
  rw [zonalKer_eq_zonalAvg ha g hx hy, zonalAvg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans_eq (by simp)
  exact (ae_mem_latMeasure a).mono fun u hu ↦ hg _ (inner_add_mul_height_mem hx hy hu)

/-- The density of `μ_a`, `a ≥ 0`, is integrable on the closed ball. -/
private theorem integrableOn_ballDensity (hn : 1 ≤ n) (ha : 0 ≤ a) :
    IntegrableOn (fun x : Rn n ↦ (1 - ‖x‖ ^ 2) ^ (a - 1 / 2)) (closedBall 0 1) :=
  (integrableOn_one_sub_norm_sq_rpow hn (by linarith)).congr_set_ae
    (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero _ _ one_ne_zero)

/-- The measure `μ_a` is finite, positive and carried by the ball. -/
theorem isAdmissible_ballMeasure (hn : 1 ≤ n) (ha : 0 ≤ a) : IsAdmissible (ballMeasure n a) := by
  have : IsFiniteMeasure (ballMeasure n a) :=
    isFiniteMeasure_withDensity_ofReal (integrableOn_ballDensity hn ha).hasFiniteIntegral
  refine isAdmissible_of_absolutelyContinuous (isCompact_closedBall (0 : Rn n) 1) ?_
    (isOpen_ball (x := (0 : Rn n)) (ε := 1)) ⟨0, mem_ball_self one_pos⟩ ?_
  · refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self, measure_empty]
  · have h : volume.restrict (ball (0 : Rn n) 1) ≪ (volume.restrict (ball (0 : Rn n) 1)).withDensity
        fun x ↦ ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ (a - 1 / 2)) := by
      refine withDensity_absolutelyContinuous' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [mem_ball_zero_iff] at hx
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact Real.rpow_pos_of_pos (by nlinarith [norm_nonneg x]) _
    refine h.trans (Measure.absolutelyContinuous_of_le ?_)
    rw [ballMeasure, ← restrict_withDensity measurableSet_ball,
      ← restrict_withDensity measurableSet_closedBall]
    exact Measure.restrict_mono ball_subset_closedBall le_rfl

/-- The total mass of `μ_a`. -/
def ballMass (n : ℕ) (a : ℝ) : ℝ := (ballMeasure n a).real univ

/-- The total mass of `μ_a` is positive. -/
theorem ballMass_pos (hn : 1 ≤ n) (ha : 0 ≤ a) : 0 < ballMass n a := by
  have := (isAdmissible_ballMeasure hn ha).isFiniteMeasure
  refine ENNReal.toReal_pos (fun h ↦ ?_) (measure_ne_top _ _)
  have h0 : volume.restrict (closedBall (0 : Rn n) 1) ≪ ballMeasure n a := by
    refine withDensity_absolutelyContinuous' (by fun_prop) ?_
    rw [Measure.restrict_congr_set
      (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero (0 : Rn n) 1 one_ne_zero)]
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball_zero_iff] at hx
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos (by nlinarith [norm_nonneg x]) _
  have h1 := h0 (Measure.measure_univ_eq_zero.1 h ▸ rfl : ballMeasure n a univ = 0)
  rw [Measure.restrict_apply_univ] at h1
  exact (measure_closedBall_pos volume (0 : Rn n) one_pos).ne' h1

/-- `μ_a` is carried by the open ball. -/
theorem ae_mem_ball_ballMeasure (n : ℕ) (a : ℝ) : ∀ᵐ x ∂ballMeasure n a, x ∈ ball 0 1 := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  rw [Measure.restrict_congr_set
    (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero (0 : Rn n) 1 one_ne_zero)]
  exact ae_restrict_mem measurableSet_ball

/-- `μ_a` is carried by the closed ball. -/
theorem restrict_closedBall_ballMeasure (n : ℕ) (a : ℝ) :
    (ballMeasure n a).restrict (closedBall 0 1) = ballMeasure n a :=
  Measure.restrict_eq_self_of_ae_mem
    ((ae_mem_ball_ballMeasure n a).mono fun _ hx ↦ ball_subset_closedBall hx)

/-- An integral with respect to `μ_a`. -/
theorem integral_ballMeasure (a : ℝ) (f : Rn n → ℝ) :
    ∫ x, f x ∂ballMeasure n a = ∫ x in closedBall 0 1, (1 - ‖x‖ ^ 2) ^ (a - 1 / 2) * f x := by
  rw [ballMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_closedBall fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff] at hx
  have h : 0 ≤ (1 - ‖x‖ ^ 2) ^ (a - 1 / 2) :=
    Real.rpow_nonneg (by nlinarith [norm_nonneg x]) _
  simp only [ENNReal.toReal_ofReal h, smul_eq_mul]

/-! ### The reduction to one variable for `a > 0` -/

/-- The integral for the Jacobi measure with equal parameters, with the weight `(1 - t²)^α`. -/
private theorem integral_jacobiMeasure_self (α : ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂jacobiMeasure α α = ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ α * f t := by
  rw [integral_jacobiMeasure]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [smul_eq_mul, ← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]
  congr 2
  ring

/-- Lift to the ball of `ℝⁿ⁺¹`, rotation and slices: the integral of `T_g(x, ·) q` for `μ_a` is a
one-variable integral of `g` against the integrals of `q` over the slices. -/
private theorem integral_zonalKer_mul_eq (hn : 1 ≤ n) (ha : 0 < a) {x : Rn n}
    (hx : x ∈ closedBall 0 1) (T : (Rn n × ℝ) ≃ₗ[ℝ] (Rn n × ℝ))
    (hT : ∀ p, ⟪x, (T p).1⟫ + height x * (T p).2 = p.2)
    (hTint : ∀ F : Rn n × ℝ → ℝ, ∫ p, F p * ballWeight n a p = ∫ p, F (T p) * ballWeight n a p)
    {q : Rn n → ℝ} (hq : Continuous q) (g : ℝ[X]) :
    ∫ y, zonalKer a g x y * q y ∂ballMeasure n a =
      ((jacobiMeasure (a - 1) (a - 1)).real univ)⁻¹ *
        ∫ t, g.eval t * (∫ η in ball (0 : Rn n) 1,
          q (T (√(1 - t ^ 2) • η, t)).1 * (1 - ‖η‖ ^ 2) ^ (a - 1))
          ∂jacobiMeasure (ballParam n a) (ballParam n a) := by
  set F : Rn n × ℝ → ℝ := fun p ↦ g.eval (⟪x, p.1⟫ + height x * p.2) * q p.1 with hF
  have hFc : Continuous F := by fun_prop
  have hFT : Continuous fun p ↦ F (T p) :=
    hFc.comp T.toContinuousLinearEquiv.continuous
  have h1 : ∫ y, zonalKer a g x y * q y ∂ballMeasure n a =
      ((jacobiMeasure (a - 1) (a - 1)).real univ)⁻¹ * ∫ p, F p * ballWeight n a p := by
    rw [integral_ballMeasure, integral_mul_ballWeight_eq_lift hn ha hFc,
      setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero _ _ one_ne_zero),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    rw [zonalKer_eq_zonalAvg ha.le g hx (ball_subset_closedBall hy), zonalAvg,
      integral_latMeasure_of_ne ha.ne']
    have e : ∫ u, F (y, u * √(1 - ‖y‖ ^ 2)) ∂jacobiMeasure (a - 1) (a - 1) =
        (∫ u, g.eval (⟪x, y⟫ + u * (height x * height y))
          ∂jacobiMeasure (a - 1) (a - 1)) * q y := by
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      simp only [hF, height, mul_left_comm]
    rw [e]
    ring
  rw [h1, hTint, integral_mul_ballWeight_eq_slice hn ha hFT, integral_jacobiMeasure_self]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  have e : a - 1 + n / 2 = ballParam n a := by unfold ballParam; ring
  rw [e, ← integral_const_mul (g.eval t)]
  refine congrArg _ (integral_congr_ae (.of_forall fun η ↦ ?_))
  simp only [hF, hT, mul_assoc]

/-- The integral of the kernel of the constant polynomial `1` is the total mass. -/
private theorem integral_zonalKer_one (ha : 0 ≤ a) {x : Rn n} (hx : x ∈ closedBall 0 1) :
    ∫ y, zonalKer a 1 x y * 1 ∂ballMeasure n a = ballMass n a := by
  have := isProbabilityMeasure_latMeasure ha
  rw [ballMass, ← mul_one ((ballMeasure n a).real univ), ← smul_eq_mul, ← integral_const]
  refine integral_congr_ae ((ae_mem_ball_ballMeasure n a).mono fun y hy ↦ ?_)
  dsimp only
  rw [zonalKer_eq_zonalAvg ha 1 hx (ball_subset_closedBall hy), zonalAvg, mul_one]
  simp only [eval_one, integral_const, probReal_univ, one_smul]

/-- The Jacobi parameter is larger than `-1`. -/
private theorem neg_one_lt_ballParam (hn : 1 ≤ n) (ha : 0 ≤ a) : -1 < ballParam n a := by
  have := neg_half_le_ballParam hn ha
  linarith

/-- The reduction to one variable for `a > 0`, with the bound `|Q| ≤ M` on `[-1, 1]` if `|q| ≤ M` on
the ball. -/
private theorem exists_reduction_of_pos (hn : 1 ≤ n) (ha : 0 < a) {k : ℕ} {q : Rn n → ℝ}
    (hq : q ∈ polySpace n k) {x : Rn n} (hx : x ∈ closedBall 0 1) {M : ℝ}
    (hM : ∀ y ∈ closedBall (0 : Rn n) 1, |q y| ≤ M) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k ∧ Q.eval 1 = q x ∧ (∀ t ∈ Icc (-1 : ℝ) 1, |Q.eval t| ≤ M) ∧
      ∀ g : ℝ[X], (ballMass n a)⁻¹ * ∫ y, zonalKer a g x y * q y ∂ballMeasure n a =
        ((jacobiMeasure (ballParam n a) (ballParam n a)).real univ)⁻¹ *
          ∫ t, g.eval t * Q.eval t ∂jacobiMeasure (ballParam n a) (ballParam n a) := by
  have hqc := continuous_of_mem_polySpace hq
  obtain ⟨p, hpk, rfl⟩ := mem_polySpace_iff.1 hq
  have hxh : ‖x‖ ^ 2 + height x ^ 2 = 1 := by rw [height_sq hx]; ring
  obtain ⟨T, hT0, hTn, hT, hTint⟩ := exists_rotation a hxh
  obtain ⟨Q₀, hQk, hQ⟩ := exists_slicePoly hn ha p hpk
    ((LinearMap.fst ℝ (Rn n) ℝ).comp T.toLinearMap)
  change ∀ s ∈ Icc (-1 : ℝ) 1, Q₀.eval s = ∫ η in ball (0 : Rn n) 1,
    polyFun n p (T (√(1 - s ^ 2) • η, s)).1 * (1 - ‖η‖ ^ 2) ^ (a - 1) at hQ
  set I := ∫ η in ball (0 : Rn n) 1, (1 - ‖η‖ ^ 2) ^ (a - 1) with hI
  have hwi : IntegrableOn (fun η : Rn n ↦ (1 - ‖η‖ ^ 2) ^ (a - 1)) (ball 0 1) :=
    integrableOn_one_sub_norm_sq_rpow hn (by linarith)
  have hw : ∀ η ∈ ball (0 : Rn n) 1, 0 < (1 - ‖η‖ ^ 2) ^ (a - 1) := fun η hη ↦ by
    rw [mem_ball_zero_iff] at hη
    exact Real.rpow_pos_of_pos (by nlinarith [norm_nonneg η]) _
  have hI0 : 0 < I := by
    rw [hI, setIntegral_pos_iff_support_of_nonneg_ae _ hwi]
    · refine (measure_ball_pos volume (0 : Rn n) one_pos).trans_le (measure_mono fun η hη ↦ ?_)
      exact ⟨(hw η hη).ne', hη⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball] with η hη using (hw η hη).le
  have hQle : ∀ t ∈ Icc (-1 : ℝ) 1, |Q₀.eval t| ≤ M * I := by
    intro t ht
    rw [hQ t ht, ← Real.norm_eq_abs, hI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hwi.const_mul M) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
    rw [norm_mul, Real.norm_of_nonneg (hw η hη).le]
    refine mul_le_mul_of_nonneg_right (hM _ ?_) (hw η hη).le
    have ht0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h2 := hTn (√(1 - t ^ 2) • η, t)
    dsimp only at h2
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0] at h2
    rw [mem_ball_zero_iff] at hη
    have h3 : ‖η‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg η]
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
    nlinarith [sq_nonneg (T (√(1 - t ^ 2) • η, t)).2, mul_le_mul_of_nonneg_left h3 ht0]
  set J := jacobiMeasure (ballParam n a) (ballParam n a) with hJ
  set c := (jacobiMeasure (a - 1) (a - 1)).real univ with hc
  -- the constants: the case `g = q = 1`
  have hmass : ballMass n a = c⁻¹ * (J.real univ * I) := by
    have h := integral_zonalKer_mul_eq hn ha hx T hT hTint (q := fun _ ↦ 1) continuous_const 1
    rw [integral_zonalKer_one ha.le hx] at h
    rw [h]
    simp only [eval_one, one_mul, ← hI, integral_const, smul_eq_mul, ← hJ, ← hc]
  have hc0 : c ≠ 0 := fun h ↦ (ballMass_pos hn ha.le).ne' (by rw [hmass, h]; simp)
  refine ⟨C I⁻¹ * Q₀, (natDegree_C_mul_le _ _).trans hQk, ?_, fun t ht ↦ ?_, fun g ↦ ?_⟩
  · have h1 : polyFun n p x * I = Q₀.eval 1 := by
      rw [hQ 1 (by norm_num), hI, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      simp [hT0]
    rw [eval_mul, eval_C, ← h1]
    field_simp
  · rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.2 hI0), inv_mul_le_iff₀ hI0, mul_comm I]
    exact hQle t ht
  · have h := integral_zonalKer_mul_eq hn ha hx T hT hTint hqc g
    have e : ∫ t, g.eval t * (∫ η in ball (0 : Rn n) 1,
        polyFun n p (T (√(1 - t ^ 2) • η, t)).1 * (1 - ‖η‖ ^ 2) ^ (a - 1)) ∂J =
        ∫ t, g.eval t * Q₀.eval t ∂J := by
      refine integral_congr_ae ((ae_mem_Ioo_jacobiMeasure _ _).mono fun t ht ↦ ?_)
      dsimp only
      rw [hQ t (Ioo_subset_Icc_self ht)]
    rw [← hJ, ← hc, e] at h
    have e2 : ∫ t, g.eval t * (C I⁻¹ * Q₀).eval t ∂J = I⁻¹ * ∫ t, g.eval t * Q₀.eval t ∂J := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [eval_mul, eval_C]
      ring
    rw [h, e2, hmass]
    field_simp

/-! ### The limit `a → 0⁺` -/

/-- The moments of `τ_a` are close to one for `a` small. -/
private theorem abs_integral_pow_latMeasure_sub_one_le (ha : 0 < a) (ha1 : a ≤ 1) (i : ℕ) :
    |∫ u, u ^ (2 * i) ∂latMeasure a - 1| ≤ 4 * i * a := by
  have h1 : -1 < a - 1 := by linarith
  have := isFiniteMeasure_jacobiMeasure h1 h1
  set w : ℝ → ℝ := fun u ↦ (1 - u ^ 2) ^ (a - 1) with hw
  set Z := (jacobiMeasure (a - 1) (a - 1)).real univ with hZ
  have hwint : IntegrableOn w (Ioo (-1) 1) := by
    refine ((integrable_jacobiMeasure_iff (α := a - 1) (β := a - 1)).1
      (integrable_const (1 : ℝ))).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul, mul_one, hw]
    rw [← Real.mul_rpow (by linarith [hu.2]) (by linarith [hu.1])]
    congr 1
    ring
  have hZw : Z = ∫ u in Ioo (-1 : ℝ) 1, w u := by
    rw [hZ, ← mul_one ((jacobiMeasure (a - 1) (a - 1)).real univ), ← smul_eq_mul,
      ← integral_const, integral_jacobiMeasure_self]
    simp [hw]
  have hw0 : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ w u := fun u hu ↦
    Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
  -- the total mass is large
  have hZlow : 1 / (2 * a) ≤ Z := by
    have hint : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (a - 1) / 2) (Ioo 0 1) := by
      have h : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (a - 1)) volume 0 1 := by
        simpa using ((intervalIntegral.intervalIntegrable_rpow' h1 (a := 0) (b := 1)).comp_sub_left
          1).symm
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h).div_const 2
    have hval : ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (a - 1) / 2 = 1 / (2 * a) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (a - 1)) 1, sub_self, sub_zero,
        integral_rpow (.inl h1), sub_add_cancel, Real.one_rpow, Real.zero_rpow ha.ne']
      field_simp
      ring
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (-1) 1 := Ioo_subset_Ioo_left (by norm_num)
    rw [← hval, hZw]
    refine (setIntegral_mono_on hint (hwint.mono_set hsub) measurableSet_Ioo fun u hu ↦ ?_).trans
      (setIntegral_mono_set hwint ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall hw0))
        (Eventually.of_forall hsub))
    have h2 : 0 ≤ 1 - u := by linarith [hu.2]
    have h3 : (1 / 2 : ℝ) ≤ (1 + u) ^ (a - 1) := by
      have h4 : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 ^ (a - 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      rw [Real.rpow_neg_one, inv_eq_one_div] at h4
      exact h4.trans (Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) (by linarith [hu.2])
        (by linarith))
    have e : w u = (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) := by
      change (1 - u ^ 2) ^ (a - 1) = _
      rw [← Real.mul_rpow h2 (by linarith [hu.1]), show (1 - u) * (1 + u) = 1 - u ^ 2 by ring]
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg h2 _)
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZlow
  -- the difference with one is bounded
  have hpw : IntegrableOn (fun u ↦ w u * u ^ (2 * i)) (Ioo (-1) 1) := by
    refine hwint.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (abs_le.2 ⟨hu.1.le, hu.2.le⟩)
  have hdiff : |∫ u in Ioo (-1 : ℝ) 1, (w u * u ^ (2 * i) - w u)| ≤ 2 * i := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := (i : ℝ)) measure_Ioo_lt_top
      fun u hu ↦ ?_).trans_eq ?_
    · have h2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have h3 : u ^ 2 ≤ 1 := by linarith
      have h4 : (u ^ 2) ^ i ≤ 1 := pow_le_one₀ (sq_nonneg u) h3
      have h5 : 1 - (u ^ 2) ^ i ≤ i * (1 - u ^ 2) := by
        have := one_add_mul_le_pow (a := u ^ 2 - 1) (by nlinarith [sq_nonneg u]) i
        rw [add_sub_cancel] at this
        linarith
      have h6 : w u * (1 - u ^ 2) ≤ 1 := by
        have e : w u * (1 - u ^ 2) = (1 - u ^ 2) ^ a := by
          rw [hw]
          dsimp only
          rw [← Real.rpow_add_one h2.ne', sub_add_cancel]
        rw [e]
        exact Real.rpow_le_one h2.le (by nlinarith [sq_nonneg u]) ha.le
      have hwu := hw0 u hu
      rw [pow_mul, show w u * (u ^ 2) ^ i - w u = -(w u * (1 - (u ^ 2) ^ i)) by ring, norm_neg,
        Real.norm_of_nonneg (mul_nonneg hwu (by linarith))]
      calc w u * (1 - (u ^ 2) ^ i) ≤ w u * (i * (1 - u ^ 2)) := by gcongr
        _ = i * (w u * (1 - u ^ 2)) := by ring
        _ ≤ i := mul_le_of_le_one_right (Nat.cast_nonneg i) h6
    · rw [Real.volume_real_Ioo_of_le (by norm_num)]
      ring
  have e : ∫ u, u ^ (2 * i) ∂latMeasure a - 1 =
      Z⁻¹ * ∫ u in Ioo (-1 : ℝ) 1, (w u * u ^ (2 * i) - w u) := by
    rw [integral_latMeasure_of_ne ha.ne', integral_jacobiMeasure_self, ← hZ,
      integral_sub hpw hwint, ← hZw, mul_sub, inv_mul_cancel₀ hZ0.ne']
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hZ0), inv_mul_le_iff₀ hZ0]
  refine hdiff.trans ?_
  rw [div_le_iff₀ (by positivity)] at hZlow
  nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- The moments of `τ_a` for `a = 1 / (j + 1)` tend to those of `τ_0`. -/
private theorem tendsto_integral_pow_latMeasure (i : ℕ) :
    Tendsto (fun j : ℕ ↦ ∫ u, u ^ (2 * i) ∂latMeasure (1 / ((j : ℝ) + 1))) atTop
      (𝓝 (∫ u, u ^ (2 * i) ∂latMeasure 0)) := by
  have h0 : ∫ u, u ^ (2 * i) ∂latMeasure 0 = 1 := by
    rw [integral_latMeasure_zero, one_pow, (even_two_mul i).neg_one_pow]
    norm_num
  rw [h0, ← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (a := fun j : ℕ ↦ 4 * i * (1 / ((j : ℝ) + 1))) (fun j ↦ ?_) ?_
  · refine abs_integral_pow_latMeasure_sub_one_le (by positivity) ?_ i
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * i : ℝ)

/-- The kernels for `a = 1 / (j + 1)` tend to the kernel for `a = 0`. -/
private theorem tendsto_zonalKer (g : ℝ[X]) (x y : Rn n) :
    Tendsto (fun j : ℕ ↦ zonalKer (1 / ((j : ℝ) + 1)) g x y) atTop (𝓝 (zonalKer 0 g x y)) := by
  unfold zonalKer
  refine tendsto_finsetSum _ fun m _ ↦ (tendsto_finsetSum _ fun i _ ↦ ?_).const_mul _
  exact (((tendsto_integral_pow_latMeasure i).const_mul _).mul_const _).mul_const _

/-- The integrals of `T_g(x, ·) q` for `μ_a`, `a = 1 / (j + 1)`, tend to the integral for `μ_0`. -/
private theorem tendsto_integral_zonalKer_mul (hn : 1 ≤ n) (g : ℝ[X]) {x : Rn n}
    (hx : x ∈ closedBall 0 1) {q : Rn n → ℝ} (hq : Continuous q) :
    Tendsto (fun j : ℕ ↦ ∫ y, zonalKer (1 / ((j : ℝ) + 1)) g x y * q y
        ∂ballMeasure n (1 / ((j : ℝ) + 1))) atTop
      (𝓝 (∫ y, zonalKer 0 g x y * q y ∂ballMeasure n 0)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Rn n) 1).exists_bound_of_continuousOn
    hq.continuousOn
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    g.continuous.continuousOn
  simp_rw [integral_ballMeasure]
  refine tendsto_integral_of_dominated_convergence
    (fun y ↦ (1 - ‖y‖ ^ 2) ^ ((0 : ℝ) - 1 / 2) * (G * M)) (fun j ↦ ?_)
    ((integrableOn_ballDensity hn le_rfl).mul_const _) (fun j ↦ ?_) ?_
  · have h1 : Measurable fun y : Rn n ↦ zonalKer (1 / ((j : ℝ) + 1)) g x y :=
      ((continuous_zonalKer _ g).comp (Continuous.prodMk_right x)).measurable
    have h2 : Measurable fun y : Rn n ↦ (1 - ‖y‖ ^ 2) ^ (1 / ((j : ℝ) + 1) - 1 / 2) := by
      fun_prop
    exact (h2.mul (h1.mul hq.measurable)).aestronglyMeasurable
  all_goals
    rw [Measure.restrict_congr_set
      (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero (0 : Rn n) 1 one_ne_zero)]
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hy' := ball_subset_closedBall hy
    rw [mem_ball_zero_iff] at hy
    have h0 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  · have h1 : (1 - ‖y‖ ^ 2) ^ (1 / ((j : ℝ) + 1) - 1 / 2) ≤ (1 - ‖y‖ ^ 2) ^ ((0 : ℝ) - 1 / 2) := by
      refine Real.rpow_le_rpow_of_exponent_ge h0 (by nlinarith [sq_nonneg ‖y‖]) ?_
      have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
      linarith
    have h2 : |zonalKer (1 / ((j : ℝ) + 1)) g x y| ≤ G :=
      abs_zonalKer_le (by positivity) hG hx hy'
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
    exact mul_le_mul h1 (mul_le_mul h2 (hM y hy') (norm_nonneg _) ((abs_nonneg _).trans h2))
      (by positivity) (Real.rpow_nonneg h0.le _)
  · refine Tendsto.mul ?_ ((tendsto_zonalKer g x y).mul_const _)
    exact (Real.continuousAt_const_rpow h0.ne').tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.sub_const _)

/-- The total mass of `μ_a` is continuous as `a → 0⁺`, along `a = 1 / (j + 1)`. -/
private theorem tendsto_ballMass (hn : 1 ≤ n) :
    Tendsto (fun j : ℕ ↦ ballMass n (1 / ((j : ℝ) + 1))) atTop (𝓝 (ballMass n 0)) := by
  have h := tendsto_integral_zonalKer_mul (n := n) hn 1 (x := 0)
    (mem_closedBall_self zero_le_one) (q := fun _ ↦ 1) continuous_const
  rw [integral_zonalKer_one le_rfl (mem_closedBall_self zero_le_one)] at h
  exact h.congr fun j ↦ integral_zonalKer_one (by positivity) (mem_closedBall_self zero_le_one)

/-- Dominated convergence for the Jacobi measures with parameter `ballParam n (b j)`, `b j → 0⁺`. -/
private theorem tendsto_integral_jacobi (hn : 1 ≤ n) {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hb0 : Tendsto b atTop (𝓝 0)) {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} {B : ℝ}
    (hf : ∀ j, Continuous (f j)) (hB : ∀ j, ∀ t ∈ Ioo (-1 : ℝ) 1, |f j t| ≤ B)
    (hlim : ∀ t, Tendsto (fun j ↦ f j t) atTop (𝓝 (f₀ t))) :
    Tendsto (fun j : ℕ ↦ ∫ t, f j t
        ∂jacobiMeasure (ballParam n (b j)) (ballParam n (b j))) atTop
      (𝓝 (∫ t, f₀ t ∂jacobiMeasure (ballParam n 0) (ballParam n 0))) := by
  have h0 := neg_one_lt_ballParam (n := n) hn le_rfl
  have := isFiniteMeasure_jacobiMeasure h0 h0
  have hint : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ ballParam n 0) (Ioo (-1) 1) := by
    refine ((integrable_jacobiMeasure_iff (α := ballParam n 0) (β := ballParam n 0)).1
      (integrable_const (1 : ℝ))).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul, mul_one]
    rw [← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]
    congr 1
    ring
  simp_rw [integral_jacobiMeasure_self]
  refine tendsto_integral_of_dominated_convergence
    (fun t ↦ (1 - t ^ 2) ^ ballParam n 0 * B) (fun j ↦ ?_) (hint.mul_const _) (fun j ↦ ?_) ?_
  · exact ((by fun_prop : Measurable fun t : ℝ ↦
      (1 - t ^ 2) ^ ballParam n (b j)).aestronglyMeasurable).mul
      (hf j).aestronglyMeasurable
  all_goals
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  · rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg h1.le _)]
    refine mul_le_mul ?_ (hB j t ht) (norm_nonneg _) (Real.rpow_nonneg h1.le _)
    refine Real.rpow_le_rpow_of_exponent_ge h1 (by nlinarith [sq_nonneg t]) ?_
    have := hb j
    unfold ballParam
    linarith
  · refine Tendsto.mul ?_ (hlim t)
    refine (Real.continuousAt_const_rpow h1.ne').tendsto.comp ?_
    exact (hb0.add_const _).sub_const _

/-- A sequence of polynomials of degree at most `k`, bounded on `[-1, 1]`, has a subsequence that
converges pointwise to a polynomial of degree at most `k`. -/
private theorem exists_subseq_tendsto_eval {k : ℕ} {M : ℝ} (Q : ℕ → ℝ[X])
    (hk : ∀ j, (Q j).natDegree ≤ k) (hM : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, |(Q j).eval t| ≤ M) :
    ∃ (Q₀ : ℝ[X]) (φ : ℕ → ℕ), StrictMono φ ∧ Q₀.natDegree ≤ k ∧
      ∀ t, Tendsto (fun j ↦ (Q (φ j)).eval t) atTop (𝓝 (Q₀.eval t)) := by
  set v : Fin (k + 1) → ℝ := fun i ↦ (i : ℝ) / (k + 1) with hv
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin (k + 1))) := by
    intro i _ j _ h
    simp only [hv, div_left_inj₀ hk1.ne', Nat.cast_inj] at h
    exact Fin.ext h
  have hmem : ∀ i, v i ∈ Icc (-1 : ℝ) 1 := by
    intro i
    have h0 : 0 ≤ v i := by positivity
    have h1 : v i ≤ 1 := by
      rw [hv, div_le_one hk1]
      exact_mod_cast i.isLt.le
    exact ⟨by linarith, h1⟩
  have hrepr : ∀ p : ℝ[X], p.natDegree ≤ k →
      p = Lagrange.interpolate Finset.univ v fun i ↦ p.eval (v i) := by
    intro p hp
    refine Lagrange.eq_interpolate hinj ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  obtain ⟨w, -, φ, hφ, hw⟩ := (isCompact_univ_pi fun _ : Fin (k + 1) ↦
    isCompact_Icc (a := -M) (b := M)).tendsto_subseq (x := fun j i ↦ (Q j).eval (v i))
    fun j i _ ↦ abs_le.1 (hM j _ (hmem i))
  refine ⟨Lagrange.interpolate Finset.univ v w, φ, hφ, ?_, fun t ↦ ?_⟩
  · refine natDegree_le_of_degree_le ((Lagrange.degree_interpolate_le _ hinj).trans ?_)
    simp
  · have h : ∀ r : Fin (k + 1) → ℝ, (Lagrange.interpolate Finset.univ v r).eval t =
        ∑ i, r i * (Lagrange.basis Finset.univ v i).eval t := by
      intro r
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      simp
    have e : ∀ j, (Q (φ j)).eval t =
        ∑ i, (Q (φ j)).eval (v i) * (Lagrange.basis Finset.univ v i).eval t := by
      intro j
      conv_lhs => rw [hrepr _ (hk (φ j))]
      exact h _
    simp only [e, h]
    exact tendsto_finsetSum _ fun i _ ↦ (tendsto_pi_nhds.1 hw i).mul_const _

/-- **Reduction to one variable.** For a point `x` of the ball and a polynomial `q` of degree at
most `k` there is a polynomial `Q` in one variable of degree at most `k`, with `Q(1) = q(x)`, such
that the integral of `T_g(x, ·) q` is that of `g Q`, for normalized measures and all `g`. -/
theorem exists_integral_mul_zonalKer (hn : 1 ≤ n) (ha : 0 ≤ a) {k : ℕ} {q : Rn n → ℝ}
    (hq : q ∈ polySpace n k) {x : Rn n} (hx : x ∈ closedBall 0 1) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k ∧ Q.eval 1 = q x ∧ ∀ g : ℝ[X],
      (ballMass n a)⁻¹ * ∫ y, zonalKer a g x y * q y ∂ballMeasure n a =
        ((jacobiMeasure (ballParam n a) (ballParam n a)).real univ)⁻¹ *
          ∫ t, g.eval t * Q.eval t ∂jacobiMeasure (ballParam n a) (ballParam n a) := by
  have hqc := continuous_of_mem_polySpace hq
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Rn n) 1).exists_bound_of_continuousOn
    hqc.continuousOn
  rcases eq_or_lt_of_le ha with rfl | ha'
  swap
  · obtain ⟨Q, h1, h2, -, h3⟩ := exists_reduction_of_pos hn ha' hq hx hM
    exact ⟨Q, h1, h2, h3⟩
  choose Q hQk hQ1 hQM hQ using fun j : ℕ ↦ exists_reduction_of_pos hn
    (a := 1 / ((j : ℝ) + 1)) (by positivity) hq hx hM
  obtain ⟨Q₀, φ, hφ, hk0, hlim⟩ := exists_subseq_tendsto_eval Q hQk hQM
  have hφ' := hφ.tendsto_atTop
  refine ⟨Q₀, hk0, ?_, fun g ↦ ?_⟩
  · exact tendsto_nhds_unique (hlim 1) (by simp only [hQ1]; exact tendsto_const_nhds)
  have h0 := neg_one_lt_ballParam (n := n) hn le_rfl
  -- the left sides converge
  have hL := ((tendsto_ballMass hn).inv₀ (ballMass_pos hn le_rfl).ne').mul
    (tendsto_integral_zonalKer_mul hn g hx hqc)
  have hsub : Tendsto (fun j : ℕ ↦ 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ'
  have hb : ∀ j : ℕ, (0 : ℝ) ≤ 1 / ((φ j : ℝ) + 1) := fun j ↦ by positivity
  -- the total masses of the Jacobi measures converge
  have hJ := tendsto_integral_jacobi (n := n) hn hb hsub (f := fun _ _ ↦ 1) (f₀ := fun _ ↦ 1)
    (B := 1) (fun _ ↦ continuous_const) (fun _ _ _ ↦ by simp) (fun _ ↦ tendsto_const_nhds)
  simp only [integral_const, smul_eq_mul, mul_one] at hJ
  have hJ0 := (jacobiMeasure_real_univ_pos h0 h0).ne'
  -- the integrals against `g Q` converge
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    g.continuous.continuousOn
  have hR := tendsto_integral_jacobi (n := n) hn hb hsub
    (f := fun j t ↦ g.eval t * (Q (φ j)).eval t) (f₀ := fun t ↦ g.eval t * Q₀.eval t)
    (B := G * M) (fun j ↦ by fun_prop) (fun j t ht ↦ by
      have ht' := Ioo_subset_Icc_self ht
      rw [abs_mul]
      exact mul_le_mul (hG t ht') (hQM _ t ht') (abs_nonneg _) ((norm_nonneg _).trans (hG t ht')))
    (fun t ↦ (hlim t).const_mul _)
  refine tendsto_nhds_unique (hL.comp hφ') (((hJ.inv₀ hJ0).mul hR).congr fun j ↦ ?_)
  exact (hQ (φ j) g).symm

end PolyInterp
