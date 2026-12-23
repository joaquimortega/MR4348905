/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Defs
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality

import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Changes of variables on the unit ball of `ℝⁿ⁺¹`

The unit ball of `ℝⁿ⁺¹`, seen as a subset of `ℝⁿ × ℝ`, with the weight `(1 - |Y|²)^{a - 1}`:

* `integral_mul_ballWeight_eq_lift`: the integral over the fibres of the projection to the ball of
  `ℝⁿ`;
* `integral_mul_ballWeight_eq_slice`: the integral over the slices `Y = (√(1 - s²) η, s)`;
* `exists_rotation`: a rotation of `ℝⁿ⁺¹` that sends the last vector of the basis to a given unit
  vector;
* `exists_slicePoly`: the integral of a polynomial over the slice at height `s` is a polynomial in
  `s` of no larger degree.

They are the changes of variables of the proof of `exists_integral_mul_zonalKer`, see
`blueprint/C_ball.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

open Polynomial

variable {n : ℕ} {a : ℝ}

/-- For `b > -1` the function `(1 - |x|²)^b` is integrable on the unit ball. -/
theorem integrableOn_one_sub_norm_sq_rpow (hn : 1 ≤ n) {b : ℝ} (hb : -1 < b) :
    IntegrableOn (fun x : Rn n ↦ (1 - ‖x‖ ^ 2) ^ b) (ball 0 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [integrableOn_fun_norm_addHaar volume (f := fun r ↦ (1 - r ^ 2) ^ b)]
  have h1 : IntegrableOn (fun y : ℝ ↦ (1 - y) ^ b + 1) (Ioo 0 1) := by
    have h : IntervalIntegrable (fun y : ℝ ↦ (1 - y) ^ b) volume 0 1 := by
      simpa using ((intervalIntegral.intervalIntegrable_rpow' hb (a := 0) (b := 1)).comp_sub_left
        1).symm
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h).add
      (integrableOn_const (by simp)))
  refine Integrable.mono' h1 (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  obtain ⟨hy0, hy1⟩ := hy
  have h2 : 0 < 1 - y ^ 2 := by nlinarith
  have h3 : (1 - y ^ 2) ^ b ≤ (1 - y) ^ b + 1 := by
    rcases le_or_gt 0 b with hb0 | hb0
    · have := Real.rpow_le_one h2.le (by nlinarith) hb0
      linarith [Real.rpow_nonneg (show 0 ≤ 1 - y by linarith) b]
    · have := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1 - y)
        (show 1 - y ≤ 1 - y ^ 2 by nlinarith) hb0.le
      linarith
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h2.le _))]
  calc y ^ (Module.finrank ℝ (Rn n) - 1) * (1 - y ^ 2) ^ b
      ≤ 1 * (1 - y ^ 2) ^ b := by
        gcongr
        exact pow_le_one₀ hy0.le hy1.le
    _ ≤ (1 - y) ^ b + 1 := by rwa [one_mul]

/-- The open unit ball of `ℝⁿ⁺¹`, as a subset of `ℝⁿ × ℝ`. -/
def ballProd (n : ℕ) : Set (Rn n × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1}

/-- The weight `(1 - |Y|²)^{a - 1}` on the unit ball of `ℝⁿ⁺¹`, zero outside. -/
def ballWeight (n : ℕ) (a : ℝ) : Rn n × ℝ → ℝ :=
  (ballProd n).indicator fun p ↦ (1 - ‖p.1‖ ^ 2 - p.2 ^ 2) ^ (a - 1)

/-- The unit ball of `ℝⁿ⁺¹` is measurable. -/
private theorem measurableSet_ballProd : MeasurableSet (ballProd n) :=
  measurableSet_lt (by fun_prop) measurable_const

/-- The weight is measurable. -/
private theorem measurable_ballWeight : Measurable (ballWeight n a) :=
  Measurable.indicator (by fun_prop) measurableSet_ballProd

/-- The weight is nonnegative. -/
private theorem ballWeight_nonneg (p : Rn n × ℝ) : 0 ≤ ballWeight n a p := by
  refine indicator_nonneg (fun p hp ↦ Real.rpow_nonneg ?_ _) p
  have : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 := hp
  linarith

/-- The substitution `v = u h` in a fibre. -/
private theorem fiber_eq (a : ℝ) (f : Rn n × ℝ → ℝ) {y : Rn n} (hy : ‖y‖ < 1) (u : ℝ) :
    f (y, √(1 - ‖y‖ ^ 2) * u) * ballWeight n a (y, √(1 - ‖y‖ ^ 2) * u) =
      (1 - ‖y‖ ^ 2) ^ (a - 1) * (Ioo (-1 : ℝ) 1).indicator
        (fun u ↦ ((1 - u) ^ (a - 1) * (1 + u) ^ (a - 1)) * f (y, u * √(1 - ‖y‖ ^ 2))) u := by
  have h0 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hs : √(1 - ‖y‖ ^ 2) ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt h0.le
  have hiff : (y, √(1 - ‖y‖ ^ 2) * u) ∈ ballProd n ↔ u ∈ Ioo (-1 : ℝ) 1 := by
    have e : ‖y‖ ^ 2 + (√(1 - ‖y‖ ^ 2) * u) ^ 2 < 1 ↔ u ^ 2 < 1 := by
      rw [mul_pow, hs]
      constructor <;> intro h <;> nlinarith
    exact e.trans (by rw [sq_lt_one_iff_abs_lt_one, abs_lt, mem_Ioo])
  by_cases hu : u ∈ Ioo (-1 : ℝ) 1
  · rw [ballWeight, indicator_of_mem (hiff.2 hu), indicator_of_mem hu]
    have h1 : 0 ≤ 1 - u := by linarith [hu.2]
    have h2 : 0 ≤ 1 + u := by linarith [hu.1]
    have e : 1 - ‖y‖ ^ 2 - (√(1 - ‖y‖ ^ 2) * u) ^ 2 = (1 - ‖y‖ ^ 2) * ((1 - u) * (1 + u)) := by
      rw [mul_pow, hs]; ring
    rw [e, Real.mul_rpow h0.le (mul_nonneg h1 h2), Real.mul_rpow h1 h2, mul_comm u]
    ring
  · rw [ballWeight, indicator_of_notMem (hiff.not.2 hu), indicator_of_notMem hu]
    simp

/-- The integral of `f` times the weight over the fibre above `y`, `|y| < 1`. -/
private theorem integral_fiber (a : ℝ) (f : Rn n × ℝ → ℝ) {y : Rn n} (hy : ‖y‖ < 1) :
    ∫ v, f (y, v) * ballWeight n a (y, v) =
      (1 - ‖y‖ ^ 2) ^ (a - 1 / 2) *
        ∫ u, f (y, u * √(1 - ‖y‖ ^ 2)) ∂jacobiMeasure (a - 1) (a - 1) := by
  have h0 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hh : 0 < √(1 - ‖y‖ ^ 2) := Real.sqrt_pos.2 h0
  have h := Measure.integral_comp_mul_left
    (fun v ↦ f (y, v) * ballWeight n a (y, v)) (√(1 - ‖y‖ ^ 2))
  rw [abs_of_pos (inv_pos.2 hh), smul_eq_mul] at h
  rw [show ∫ v, f (y, v) * ballWeight n a (y, v) = √(1 - ‖y‖ ^ 2) *
      ∫ u, f (y, √(1 - ‖y‖ ^ 2) * u) * ballWeight n a (y, √(1 - ‖y‖ ^ 2) * u) by
    rw [h, mul_inv_cancel_left₀ hh.ne']]
  simp_rw [fiber_eq a f hy]
  rw [integral_const_mul, integral_indicator measurableSet_Ioo, integral_jacobiMeasure]
  simp_rw [smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]
  congr 1
  ring

/-- The weight vanishes outside the open ball. -/
private theorem ballWeight_eq_zero {p : Rn n × ℝ} (h : 1 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2) :
    ballWeight n a p = 0 :=
  indicator_of_notMem (s := ballProd n) (not_lt.2 h) _

/-- For `a > 0` the weight is integrable on each fibre. -/
private theorem integrable_fiber (ha : 0 < a) {y : Rn n} (hy : ‖y‖ < 1) :
    Integrable fun v ↦ ballWeight n a (y, v) := by
  have hh : √(1 - ‖y‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [norm_nonneg y])).ne'
  rw [← integrable_comp_mul_left_iff _ hh]
  have e := fun u ↦ fiber_eq a (fun _ ↦ (1 : ℝ)) hy u
  simp only [one_mul, mul_one] at e
  simp_rw [e]
  refine Integrable.const_mul ?_ _
  rw [integrable_indicator_iff measurableSet_Ioo]
  have : IsFiniteMeasure (jacobiMeasure (a - 1) (a - 1)) :=
    isFiniteMeasure_jacobiMeasure (by linarith) (by linarith)
  simpa [smul_eq_mul] using
    (integrable_jacobiMeasure_iff (α := a - 1) (β := a - 1)).1 (integrable_const (1 : ℝ))

/-- The weight is integrable for `a > 0`. -/
theorem integrable_ballWeight (hn : 1 ≤ n) (ha : 0 < a) : Integrable (ballWeight n a) := by
  rw [Measure.volume_eq_prod, integrable_prod_iff measurable_ballWeight.aestronglyMeasurable]
  constructor
  · filter_upwards with y
    rcases lt_or_ge ‖y‖ 1 with hy | hy
    · exact integrable_fiber ha hy
    · have : (fun v ↦ ballWeight n a (y, v)) = fun _ ↦ 0 := by
        funext v
        exact ballWeight_eq_zero (p := (y, v)) (show 1 ≤ ‖y‖ ^ 2 + v ^ 2 by nlinarith [sq_nonneg v])
      rw [this]
      exact integrable_zero _ _ _
  · have hI := (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_one_sub_norm_sq_rpow (n := n) hn (b := a - 1 / 2) (by linarith))
    refine (hI.mul_const (∫ _, (1 : ℝ) ∂jacobiMeasure (a - 1) (a - 1))).congr ?_
    filter_upwards with y
    simp_rw [Real.norm_of_nonneg (ballWeight_nonneg _)]
    rcases lt_or_ge ‖y‖ 1 with hy | hy
    · have h := integral_fiber a (fun _ ↦ (1 : ℝ)) hy
      simp only [one_mul] at h
      rw [indicator_of_mem (mem_ball_zero_iff.2 hy), h]
    · have : (fun v ↦ ballWeight n a (y, v)) = fun _ ↦ 0 := by
        funext v
        exact ballWeight_eq_zero (p := (y, v)) (show 1 ≤ ‖y‖ ^ 2 + v ^ 2 by nlinarith [sq_nonneg v])
      rw [indicator_of_notMem (by simpa using hy), this]
      simp

/-- The product of a continuous function and the weight is integrable. -/
theorem integrable_mul_ballWeight (hn : 1 ≤ n) (ha : 0 < a) {F : Rn n × ℝ → ℝ}
    (hF : Continuous F) : Integrable fun p ↦ F p * ballWeight n a p := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Rn n) 1).prod
    (isCompact_closedBall (0 : ℝ) 1)).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.mono' ((integrable_ballWeight (n := n) hn ha).const_mul C)
    (hF.aestronglyMeasurable.mul measurable_ballWeight.aestronglyMeasurable) ?_
  filter_upwards with p
  by_cases hp : p ∈ ballProd n
  · have h : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 := hp
    have h1 : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, sq_nonneg p.2]
    have h2 : |p.2| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖p.1‖]) zero_le_one
    rw [norm_mul, Real.norm_of_nonneg (ballWeight_nonneg p)]
    exact mul_le_mul_of_nonneg_right (hC p ⟨by simpa using h1, by simpa using h2⟩)
      (ballWeight_nonneg p)
  · simp [ballWeight, indicator_of_notMem hp]

/-- **Lift.** The integral on the ball of `ℝⁿ⁺¹` computed along the fibres of the projection. -/
theorem integral_mul_ballWeight_eq_lift (hn : 1 ≤ n) (ha : 0 < a) {F : Rn n × ℝ → ℝ}
    (hF : Continuous F) :
    ∫ p, F p * ballWeight n a p =
      ∫ y in ball (0 : Rn n) 1, (1 - ‖y‖ ^ 2) ^ (a - 1 / 2) *
        ∫ u, F (y, u * √(1 - ‖y‖ ^ 2)) ∂jacobiMeasure (a - 1) (a - 1) := by
  have h := integrable_mul_ballWeight hn ha hF
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod _ h, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · rw [indicator_of_mem (mem_ball_zero_iff.2 hy)]
    exact integral_fiber a F hy
  · rw [indicator_of_notMem (by simpa using hy)]
    have : (fun v ↦ F (y, v) * ballWeight n a (y, v)) = fun _ ↦ 0 := by
      funext v
      rw [ballWeight_eq_zero (p := (y, v)) (show 1 ≤ ‖y‖ ^ 2 + v ^ 2 by nlinarith [sq_nonneg v]),
        mul_zero]
    simp [this]

/-- The integral of `F` times the weight over the slice at height `s ∈ (-1, 1)`. -/
private theorem integral_slice (a : ℝ) (F : Rn n × ℝ → ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ∫ y, F (y, s) * ballWeight n a (y, s) =
      (1 - s ^ 2) ^ (a - 1 + n / 2) *
        ∫ η in ball (0 : Rn n) 1, F (√(1 - s ^ 2) • η, s) * (1 - ‖η‖ ^ 2) ^ (a - 1) := by
  have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  set r := √(1 - s ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 h0
  have hr2 : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h0.le
  have hpt : ∀ η : Rn n, F (r • η, s) * ballWeight n a (r • η, s) =
      (1 - s ^ 2) ^ (a - 1) * (ball (0 : Rn n) 1).indicator
        (fun η ↦ F (r • η, s) * (1 - ‖η‖ ^ 2) ^ (a - 1)) η := by
    intro η
    have hn2 : ‖r • η‖ ^ 2 = (1 - s ^ 2) * ‖η‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, mul_pow, hr2]
    have hiff : (r • η, s) ∈ ballProd n ↔ η ∈ ball (0 : Rn n) 1 := by
      have e : ‖r • η‖ ^ 2 + s ^ 2 < 1 ↔ ‖η‖ ^ 2 < 1 := by
        rw [hn2]
        constructor <;> intro h <;> nlinarith
      exact e.trans (by rw [sq_lt_one_iff₀ (norm_nonneg _), mem_ball_zero_iff])
    by_cases hη : η ∈ ball (0 : Rn n) 1
    · rw [ballWeight, indicator_of_mem (hiff.2 hη), indicator_of_mem hη]
      have h1 : 0 ≤ 1 - ‖η‖ ^ 2 := by
        rw [mem_ball_zero_iff] at hη
        nlinarith [norm_nonneg η]
      have e : 1 - ‖r • η‖ ^ 2 - s ^ 2 = (1 - s ^ 2) * (1 - ‖η‖ ^ 2) := by
        rw [hn2]; ring
      simp only [e, Real.mul_rpow h0.le h1]
      ring
    · rw [ballWeight, indicator_of_notMem (hiff.not.2 hη), indicator_of_notMem hη]
      simp
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun y : Rn n ↦ F (y, s) * ballWeight n a (y, s)) r (hR := hr0.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at h
  rw [show ∫ y, F (y, s) * ballWeight n a (y, s) =
      r ^ n * ∫ η, F (r • η, s) * ballWeight n a (r • η, s) by
    rw [h, mul_inv_cancel_left₀ (pow_ne_zero _ hr0.ne')]]
  simp_rw [hpt]
  rw [integral_const_mul, integral_indicator measurableSet_ball, ← mul_assoc]
  congr 1
  rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
  congr 1
  ring

/-- **Slices.** The integral on the ball of `ℝⁿ⁺¹` computed along the slices
`(√(1 - s²) η, s)`. -/
theorem integral_mul_ballWeight_eq_slice (hn : 1 ≤ n) (ha : 0 < a) {F : Rn n × ℝ → ℝ}
    (hF : Continuous F) :
    ∫ p, F p * ballWeight n a p =
      ∫ s in Ioo (-1 : ℝ) 1, (1 - s ^ 2) ^ (a - 1 + n / 2) *
        ∫ η in ball (0 : Rn n) 1, F (√(1 - s ^ 2) • η, s) * (1 - ‖η‖ ^ 2) ^ (a - 1) := by
  have h := integrable_mul_ballWeight hn ha hF
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod_symm _ h, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  by_cases hs : s ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hs]
    exact integral_slice a F hs
  · rw [indicator_of_notMem hs]
    have h1 : 1 ≤ s ^ 2 := by
      rw [one_le_sq_iff_one_le_abs]
      by_contra h
      exact hs (abs_lt.1 (not_le.1 h))
    have : (fun y : Rn n ↦ F (y, s) * ballWeight n a (y, s)) = fun _ ↦ 0 := by
      funext y
      rw [ballWeight_eq_zero (p := (y, s)) (show 1 ≤ ‖y‖ ^ 2 + s ^ 2 by nlinarith [sq_nonneg ‖y‖]),
        mul_zero]
    simp [this]

/-- **Rotation.** For a unit vector `(x, h)` of `ℝⁿ⁺¹` there is a linear isometry that sends the
last vector of the basis to it; it preserves the volume and the weight. -/
theorem exists_rotation (a : ℝ) {x : Rn n} {h : ℝ} (hx : ‖x‖ ^ 2 + h ^ 2 = 1) :
    ∃ T : (Rn n × ℝ) ≃ₗ[ℝ] (Rn n × ℝ), T (0, 1) = (x, h) ∧
      (∀ p, ‖(T p).1‖ ^ 2 + (T p).2 ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2) ∧
      (∀ p, ⟪x, (T p).1⟫ + h * (T p).2 = p.2) ∧
      ∀ F : Rn n × ℝ → ℝ, ∫ p, F p * ballWeight n a p = ∫ p, F (T p) * ballWeight n a p := by
  set e : WithLp 2 (Rn n × ℝ) := WithLp.toLp 2 (0, 1) with he
  set X : WithLp 2 (Rn n × ℝ) := WithLp.toLp 2 (x, h) with hX
  have hsq : ∀ q : WithLp 2 (Rn n × ℝ), ‖q‖ ^ 2 = ‖q.ofLp.1‖ ^ 2 + q.ofLp.2 ^ 2 := by
    intro q
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rfl
  have hnorm : ‖e‖ = ‖X‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [hsq, hsq]
    simp [he, hX, hx]
  set O : WithLp 2 (Rn n × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (Rn n × ℝ) := (ℝ ∙ (e - X))ᗮ.reflection
  have hOe : O e = X := Submodule.reflection_sub hnorm
  set L := WithLp.linearEquiv 2 ℝ (Rn n × ℝ)
  set T : (Rn n × ℝ) ≃ₗ[ℝ] (Rn n × ℝ) := L.symm ≪≫ₗ O.toLinearEquiv ≪≫ₗ L
  have hTp : ∀ p, T p = (O (WithLp.toLp 2 p)).ofLp := fun p ↦ rfl
  have hTn : ∀ p, ‖(T p).1‖ ^ 2 + (T p).2 ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
    intro p
    rw [hTp, ← hsq, O.norm_map, hsq]
  refine ⟨T, ?_, hTn, fun p ↦ ?_, fun F ↦ ?_⟩
  · rw [hTp, ← he, hOe]
  · have h1 : ⟪X, O (WithLp.toLp 2 p)⟫ = ⟪e, WithLp.toLp 2 p⟫ := by
      rw [← hOe, O.inner_map_map]
    simp only [WithLp.prod_inner_apply, hX, he, inner_zero_left, zero_add] at h1
    rw [hTp]
    simpa [mul_comm] using h1
  · have hmp : MeasurePreserving T volume volume :=
      (WithLp.volume_preserving_ofLp (Rn n) ℝ).comp
        (O.measurePreserving.comp (WithLp.volume_preserving_toLp (Rn n) ℝ))
    have hme : MeasurableEmbedding T :=
      T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [← hmp.integral_comp hme]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    have hw : ballWeight n a (T p) = ballWeight n a p := by
      have hmem : T p ∈ ballProd n ↔ p ∈ ballProd n := by
        change _ < (1 : ℝ) ↔ _ < (1 : ℝ)
        rw [hTn]
      by_cases hp : p ∈ ballProd n
      · rw [ballWeight, indicator_of_mem hp, indicator_of_mem (hmem.2 hp)]
        simp only [sub_sub, hTn]
      · rw [ballWeight, indicator_of_notMem hp, indicator_of_notMem (hmem.not.2 hp)]
    simp only [hw]

/-- The integral of a monomial of odd degree for the weight `(1 - |η|²)^{a - 1}` is zero. -/
private theorem integral_monomial_eq_zero_of_odd (a : ℝ) (d : Fin n → ℕ) (hd : Odd (∑ i, d i)) :
    ∫ η in ball (0 : Rn n) 1, (∏ i, η i ^ d i) * (1 - ‖η‖ ^ 2) ^ (a - 1) = 0 := by
  set f : Rn n → ℝ := (ball (0 : Rn n) 1).indicator
    fun η ↦ (∏ i, η i ^ d i) * (1 - ‖η‖ ^ 2) ^ (a - 1) with hf
  have hodd : ∀ η, f (-η) = -f η := by
    intro η
    have hprod : ∏ i, (-η) i ^ d i = -∏ i, η i ^ d i := by
      have : ∀ i, (-η) i ^ d i = (-1) ^ d i * η i ^ d i := fun i ↦ by
        rw [PiLp.neg_apply, neg_pow]
      simp_rw [this]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd.neg_one_pow, neg_one_mul]
    by_cases h : η ∈ ball (0 : Rn n) 1
    · have h' : -η ∈ ball (0 : Rn n) 1 := by simpa using h
      rw [hf, indicator_of_mem h, indicator_of_mem h', hprod, norm_neg, neg_mul]
    · have h' : -η ∉ ball (0 : Rn n) 1 := by simpa using h
      rw [hf, indicator_of_notMem h, indicator_of_notMem h', neg_zero]
  have h := integral_neg_eq_self f volume
  simp_rw [hodd, integral_neg] at h
  rw [← integral_indicator measurableSet_ball, ← hf]
  linarith

/-- A polynomial composed with a linear map `(η, s) ↦ L (η, s)`, written as a polynomial in the
variables `s` (`none`) and `η` (`some i`), has no larger degree. -/
private theorem exists_comp_linear {k : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ k)
    (L : (Rn n × ℝ) →ₗ[ℝ] Rn n) :
    ∃ P : MvPolynomial (Option (Fin n)) ℝ, P.totalDegree ≤ k ∧ ∀ (η : Rn n) (s : ℝ),
      MvPolynomial.eval (fun o ↦ o.elim s fun i ↦ η i) P =
        MvPolynomial.eval (fun i ↦ L (η, s) i) p := by
  set l : Fin n → MvPolynomial (Option (Fin n)) ℝ := fun i ↦
    MvPolynomial.C (L (0, 1) i) * MvPolynomial.X none +
      ∑ j, MvPolynomial.C (L (EuclideanSpace.single j 1, 0) i) * MvPolynomial.X (some j) with hl
  have hdeg : ∀ (c : ℝ) (o : Option (Fin n)),
      (MvPolynomial.C c * MvPolynomial.X o : MvPolynomial (Option (Fin n)) ℝ).totalDegree ≤ 1 := by
    intro c o
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X o).le
  have hl1 : ∀ i, (l i).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hdeg _ _) (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ hdeg _ _))
  refine ⟨MvPolynomial.aeval l p, ?_, fun η s ↦ ?_⟩
  · exact (MvPolynomial.totalDegree_aeval_le p fun i _ ↦ hl1 i).trans (by simpa using hp)
  have hL : ∀ i, L (η, s) i = s * L (0, 1) i + ∑ j, η j * L (EuclideanSpace.single j 1, 0) i := by
    intro i
    have e : (η, s) = s • ((0 : Rn n), (1 : ℝ)) + ∑ j, η j • (EuclideanSpace.single j 1, 0) := by
      refine Prod.ext ?_ ?_
      · have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr η
        simpa [Prod.fst_sum] using this.symm
      · simp [Prod.snd_sum]
    conv_lhs => rw [e]
    rw [map_add, map_sum, map_smul]
    simp_rw [map_smul, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul]
  have hev : ∀ i, MvPolynomial.eval (fun o ↦ o.elim s fun i ↦ η i) (l i) = L (η, s) i := by
    intro i
    simp only [hl, map_add, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, hL]
    simp only [Option.elim, mul_comm]
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  simp only [MvPolynomial.aeval_eq_eval, hev]

/-- **Integrals over the slices.** The integral of a polynomial of degree at most `k`, composed with
a linear map, over the slice at height `s` is a polynomial in `s` of degree at most `k`. -/
theorem exists_slicePoly (hn : 1 ≤ n) (ha : 0 < a) {k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ k) (L : (Rn n × ℝ) →ₗ[ℝ] Rn n) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k ∧ ∀ s ∈ Icc (-1 : ℝ) 1, Q.eval s =
      ∫ η in ball (0 : Rn n) 1,
        polyFun n p (L (√(1 - s ^ 2) • η, s)) * (1 - ‖η‖ ^ 2) ^ (a - 1) := by
  obtain ⟨P, hPk, hP⟩ := exists_comp_linear p hp L
  set I : (Option (Fin n) →₀ ℕ) → ℝ := fun d ↦
    ∫ η in ball (0 : Rn n) 1, (∏ i, η i ^ d (some i)) * (1 - ‖η‖ ^ 2) ^ (a - 1) with hI
  set m : (Option (Fin n) →₀ ℕ) → ℕ := fun d ↦ ∑ i, d (some i)
  have hweight : IntegrableOn (fun η : Rn n ↦ (1 - ‖η‖ ^ 2) ^ (a - 1)) (ball 0 1) :=
    integrableOn_one_sub_norm_sq_rpow hn (by linarith)
  have hmono : ∀ d : Option (Fin n) →₀ ℕ, IntegrableOn
      (fun η : Rn n ↦ (∏ i, η i ^ d (some i)) * (1 - ‖η‖ ^ 2) ^ (a - 1)) (ball 0 1) := by
    intro d
    refine hweight.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
    rw [mem_ball_zero_iff] at hη
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((PiLp.norm_apply_le η i).trans hη.le)
  refine ⟨∑ d ∈ P.support with Even (m d),
    C (P.coeff d * I d) * X ^ d none * (1 - X ^ 2) ^ (m d / 2), ?_, fun s hs ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
    rw [Finset.mem_filter] at hd
    have hdk : d none + m d ≤ k := by
      refine le_trans ?_ ((MvPolynomial.le_totalDegree hd.1).trans hPk)
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_option]
    have h2 : ((1 - X ^ 2 : ℝ[X]) ^ (m d / 2)).natDegree ≤ m d := by
      refine natDegree_pow_le.trans ?_
      have : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans (by simp)
      calc _ ≤ m d / 2 * 2 := Nat.mul_le_mul_left _ this
        _ ≤ m d := Nat.div_mul_le_self _ _
    refine natDegree_mul_le.trans (le_trans (Nat.add_le_add ?_ h2) hdk)
    exact natDegree_C_mul_X_pow_le _ _
  have hs0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  set r := √(1 - s ^ 2)
  have hr2 : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hs0
  have hpt : ∀ η : Rn n, polyFun n p (L (r • η, s)) * (1 - ‖η‖ ^ 2) ^ (a - 1) =
      ∑ d ∈ P.support, (P.coeff d * s ^ d none * r ^ m d) *
        ((∏ i, η i ^ d (some i)) * (1 - ‖η‖ ^ 2) ^ (a - 1)) := by
    intro η
    change MvPolynomial.eval (fun i ↦ L (r • η, s) i) p * _ = _
    rw [← hP, MvPolynomial.eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Fintype.prod_option]
    simp only [Option.elim, PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun d _ ↦ (hmono d).const_mul _, eval_finsetSum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_const_mul]
  split_ifs with h
  · have hrm : r ^ m d = (1 - s ^ 2) ^ (m d / 2) := by
      rw [← hr2, ← pow_mul, Nat.two_mul_div_two_of_even h]
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, hrm, hI]
    ring
  · rw [integral_monomial_eq_zero_of_odd a _ (Nat.not_even_iff_odd.1 h), mul_zero]

end PolyInterp
