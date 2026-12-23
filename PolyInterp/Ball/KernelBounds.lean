/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Distance
public import PolyInterp.Zonal.Localized

/-!
# Estimates for the kernels of the ball

The estimates of integrals against the measure `τ_a` and the elementary inequalities for heights and
distances that are used in the proof of (2.4) and (2.5) of the paper. See `blueprint/C_ball.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

open Polynomial

variable {n : ℕ} {a : ℝ}

/-- The height is nonnegative. -/
theorem height_nonneg (x : Rn n) : 0 ≤ height x := Real.sqrt_nonneg _

/-- The square of the height of a point of the ball. -/
theorem height_sq {x : Rn n} (hx : x ∈ closedBall 0 1) : height x ^ 2 = 1 - ‖x‖ ^ 2 := by
  rw [mem_closedBall_zero_iff] at hx
  exact Real.sq_sqrt (by nlinarith [norm_nonneg x])

private lemma integral_latMeasure_of_ne (ha : a ≠ 0) (f : ℝ → ℝ) :
    ∫ u, f u ∂latMeasure a = ((jacobiMeasure (a - 1) (a - 1)).real univ)⁻¹ *
      ∫ u in Ioo (-1) 1, (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) * f u := by
  rw [latMeasure, ite_eq_right ha, integral_smul_measure, integral_jacobiMeasure,
    ENNReal.toReal_inv]
  rfl

private lemma jacobiMeasure_real_pos (ha : 0 < a) :
    0 < (jacobiMeasure (a - 1) (a - 1)).real univ := by
  have h1 : -1 < a - 1 := by linarith
  rw [jacobiMeasure_real_univ h1 h1]
  exact mul_pos (by positivity) (ProbabilityTheory.beta_pos (by linarith) (by linarith))

/-- The primitive of `v ^ (a - 1) (1 + c v) ^ (-a - 1)`. -/
private lemma integral_rpow_mul_rpow_neg_le (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun v : ℝ ↦ v ^ (a - 1) * (1 + c * v) ^ (-a - 1)) (Ioc 0 1) ∧
      ∫ v in (0 : ℝ)..1, v ^ (a - 1) * (1 + c * v) ^ (-a - 1) = (1 + c) ^ (-a) / a := by
  set G : ℝ → ℝ := fun v ↦ (v / (1 + c * v)) ^ a / a
  have hpos : ∀ v ∈ Icc (0 : ℝ) 1, 0 < 1 + c * v := fun v hv ↦ by
    have := mul_nonneg hc hv.1; linarith
  have hcont : ContinuousOn G (Icc 0 1) := by
    refine ((ContinuousOn.div continuousOn_id (by fun_prop) fun v hv ↦ (hpos v hv).ne').rpow_const
      fun _ _ ↦ Or.inr ha.le).div_const _
  have hder : ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G (v ^ (a - 1) * (1 + c * v) ^ (-a - 1)) v := by
    intro v hv
    have h1 := hpos v (Ioo_subset_Icc_self hv)
    have hq : HasDerivAt (fun v : ℝ ↦ v / (1 + c * v)) (((1 + c * v) ^ 2)⁻¹) v := by
      refine ((hasDerivAt_id v).div (((hasDerivAt_id v).const_mul c).const_add 1)
        h1.ne').congr_deriv ?_
      simp only [id_eq]
      ring
    refine ((hq.rpow_const (p := a) (Or.inl (div_pos hv.1 h1).ne')).div_const a).congr_deriv ?_
    have e : (1 + c * v) ^ (-a - 1) = ((1 + c * v) ^ (a - 1))⁻¹ * ((1 + c * v) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← mul_inv, ← Real.rpow_add h1, ← Real.rpow_neg h1.le]
      congr 1
      push_cast
      ring
    rw [Real.div_rpow hv.1.le h1.le, e]
    field_simp
  have hint : IntervalIntegrable (fun v : ℝ ↦ v ^ (a - 1) * (1 + c * v) ^ (-a - 1))
      volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hder fun v hv ↦ ?_)
    have := hpos v (Ioo_subset_Icc_self hv)
    have := hv.1
    positivity
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hder hint]
  simp only [G, mul_one, mul_zero, add_zero, div_one, Real.zero_rpow ha.ne', zero_div,
    sub_zero]
  rw [one_div, Real.inv_rpow (by linarith), Real.rpow_neg (by linarith)]

/-- The part `u > 0` of the integral, after the change of variable `v = 1 - u`. -/
private lemma integral_Ioo_jacobi_inv_pow_le (ha : 0 < a) {m : ℕ} (hm : a + 1 ≤ m) {H : ℝ}
    (hH : 0 ≤ H) :
    ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) * ((1 + H * (1 - u)) ^ m)⁻¹ ≤
      max 1 (2 ^ (a - 1)) * 2 ^ m / a * (1 + H) ^ (-a) := by
  set M : ℝ := max 1 (2 ^ (a - 1))
  have hH1 : 0 < 1 + H := by linarith
  obtain ⟨hg, hgv⟩ := integral_rpow_mul_rpow_neg_le ha (c := 1 + H) hH1.le
  set g : ℝ → ℝ := fun v ↦ v ^ (a - 1) * (1 + (1 + H) * v) ^ (-a - 1) with hgdef
  have hgr : IntegrableOn (fun u ↦ g (1 - u)) (Ioo (0 : ℝ) 1) := by
    have h := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hg).comp_sub_left 1
    rw [sub_zero, sub_self] at h
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h.symm).mono_set
      Ioo_subset_Ioc_self
  have hgi : ∫ u in Ioo (0 : ℝ) 1, g (1 - u) = (1 + (1 + H)) ^ (-a) / a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left g, sub_self, sub_zero, hgv]
  have hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < 1 + H * (1 - u) := fun u hu ↦ by
    have := mul_nonneg hH (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)
    linarith
  have hmono : ∫ u in Ioo (0 : ℝ) 1,
        (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) * ((1 + H * (1 - u)) ^ m)⁻¹ ≤
      ∫ u in Ioo (0 : ℝ) 1, M * 2 ^ m * g (1 - u) := by
    refine integral_mono_of_nonneg ?_ (hgr.const_mul _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h1 : 0 ≤ 1 - u := by linarith [hu.2]
      have h2 : 0 ≤ 1 + u := by linarith [hu.1]
      exact mul_nonneg (by positivity) (inv_nonneg.2 (pow_nonneg (hpos u hu).le _))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h0 := hpos u hu
    set v := 1 - u
    have hv0 : 0 < v := by linarith [hu.2]
    have hv1 : v ≤ 1 := by linarith [hu.1]
    have hM : (1 + u) ^ (a - 1) ≤ M := by
      rcases le_total 0 (a - 1) with h | h
      · exact (Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hu.2]) h).trans
          (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu.1]) h).trans
          (le_max_left _ _)
    have hw : 0 < 1 + (1 + H) * v := by positivity
    have hF : ((1 + H * v) ^ m)⁻¹ ≤ 2 ^ m * (1 + (1 + H) * v) ^ (-a - 1) := by
      have h1 : 1 + (1 + H) * v ≤ 2 * (1 + H * v) := by
        have := mul_nonneg hH hv0.le
        linarith
      have h2 : (1 + (1 + H) * v) ^ (a + 1) ≤ (1 + (1 + H) * v) ^ m := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) hm
      have h3 : (1 + (1 + H) * v) ^ (a + 1) ≤ 2 ^ m * (1 + H * v) ^ m := by
        rw [← mul_pow]
        exact h2.trans (pow_le_pow_left₀ hw.le h1 m)
      rw [show -a - 1 = -(a + 1) by ring, Real.rpow_neg hw.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hw _), inv_mul_le_iff₀ (pow_pos h0 _)]
      linear_combination h3
    calc v ^ (a - 1) * (1 + u) ^ (a - 1) * ((1 + H * v) ^ m)⁻¹
        ≤ v ^ (a - 1) * M * (2 ^ m * (1 + (1 + H) * v) ^ (-a - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM (by positivity)) hF
            (inv_nonneg.2 (pow_nonneg h0.le _)) (by positivity)
      _ = M * 2 ^ m * g v := by simp only [hgdef]; ring
  refine hmono.trans ?_
  rw [integral_const_mul, hgi, mul_div_assoc', div_mul_eq_mul_div]
  gcongr ?_ / _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos hH1 (by linarith) (by linarith)

/-- The decay of the integrals `∫ (1 + H (1 - u))⁻ᵐ dτ_a(u)` for `m ≥ a + 1`. -/
theorem exists_integral_latMeasure_inv_le (ha : 0 ≤ a) {m : ℕ} (hm : a + 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 ≤ H →
      ∫ u, ((1 + H * (1 - u)) ^ m)⁻¹ ∂latMeasure a ≤ C * (1 + H) ^ (-a) := by
  have := isProbabilityMeasure_latMeasure ha
  have hbase : ∀ H : ℝ, 0 ≤ H → ∀ u ∈ Icc (-1 : ℝ) 1, 1 ≤ 1 + H * (1 - u) := fun H hH u hu ↦ by
    have := mul_nonneg hH (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)
    linarith
  rcases ha.eq_or_lt with rfl | ha'
  · refine ⟨1, one_pos, fun H hH ↦ ?_⟩
    rw [neg_zero, Real.rpow_zero, mul_one]
    have h := norm_integral_le_of_norm_le_const (μ := latMeasure 0) (C := 1)
      (f := fun u ↦ ((1 + H * (1 - u)) ^ m)⁻¹) ?_
    · rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    filter_upwards [ae_mem_latMeasure 0] with u hu
    have h1 := hbase H hH u hu
    rw [norm_inv, norm_pow, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  set J := (jacobiMeasure (a - 1) (a - 1)).real univ with hJdef
  have hJ := jacobiMeasure_real_pos ha'
  set M : ℝ := max 1 (2 ^ (a - 1))
  refine ⟨1 + J⁻¹ * (M * 2 ^ m / a), by positivity, fun H hH ↦ ?_⟩
  have hH1 : 0 < 1 + H := by linarith
  set f : ℝ → ℝ := fun u ↦ ((1 + H * (1 - u)) ^ m)⁻¹ with hf
  -- the part `u ≤ 0` is bounded directly, the part `u > 0` after the change `v = 1 - u`
  have hfm : Measurable f := by fun_prop
  have hfI : Integrable f (latMeasure a) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_latMeasure a] with u hu
    have h1 := hbase H hH u hu
    rw [hf, norm_inv, norm_pow, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hsplit := integral_add_compl (μ := latMeasure a) (measurableSet_Iic (a := (0 : ℝ))) hfI
  have hA : ∫ u in Iic 0, f u ∂latMeasure a ≤ (1 + H) ^ (-a) := by
    have hle : ∀ᵐ u ∂latMeasure a, u ∈ Iic (0 : ℝ) → f u ≤ (1 + H) ^ (-a) := by
      filter_upwards with u hu
      have h1 : 1 + H ≤ 1 + H * (1 - u) := by
        have := mul_nonneg hH (by linarith [mem_Iic.1 hu] : (0 : ℝ) ≤ -u)
        linarith
      rw [hf, Real.rpow_neg hH1.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hH1 _) ?_
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : a ≤ (m : ℝ))).trans ?_
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ hH1.le h1 m
    refine (setIntegral_mono_on_ae hfI.integrableOn (integrableOn_const (measure_ne_top _ _))
      measurableSet_Iic hle).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) measureReal_le_one
  have hB : ∫ u in (Iic 0)ᶜ, f u ∂latMeasure a ≤ J⁻¹ * (M * 2 ^ m / a) * (1 + H) ^ (-a) := by
    rw [← integral_indicator measurableSet_Iic.compl, integral_latMeasure_of_ne ha'.ne',
      ← hJdef, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hJ.le)
    have e : ∫ u in Ioo (-1) 1, (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) *
          (Iic (0 : ℝ))ᶜ.indicator f u =
        ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) * f u := by
      have h1 : (fun u ↦ (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) * (Iic (0 : ℝ))ᶜ.indicator f u) =
          (Iic (0 : ℝ))ᶜ.indicator fun u ↦ (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) * f u := by
        funext u
        by_cases hu : u ∈ (Iic (0 : ℝ))ᶜ
        · rw [indicator_of_mem hu, indicator_of_mem hu]
        · rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero]
      have h2 : Ioo (-1 : ℝ) 1 ∩ (Iic 0)ᶜ = Ioo 0 1 := by
        rw [compl_Iic, Ioo_inter_Ioi, max_eq_right (by norm_num)]
      rw [h1, setIntegral_indicator measurableSet_Iic.compl, h2]
    rw [e]
    exact integral_Ioo_jacobi_inv_pow_le ha' hm hH
  rw [← hsplit]
  linear_combination hA + hB

/-- The mass of `τ_a` near `1`. -/
theorem exists_le_latMeasure_real (ha : 0 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Ioc (0 : ℝ) 1, c * s ^ a ≤ (latMeasure a).real (Icc (1 - s) 1) := by
  have := isProbabilityMeasure_latMeasure ha
  rcases ha.eq_or_lt with rfl | ha'
  · refine ⟨2⁻¹, by norm_num, fun s hs ↦ ?_⟩
    rw [Real.rpow_zero, mul_one]
    have h1 : (1 : ℝ) ∈ Icc (1 - s) 1 := ⟨by linarith [hs.1], le_rfl⟩
    have h : (2 : ℝ≥0∞)⁻¹ ≤ latMeasure 0 (Icc (1 - s) 1) := by
      rw [latMeasure, ite_eq_left rfl, smul_apply, add_apply,
        Measure.dirac_apply_of_mem h1, smul_eq_mul]
      exact le_mul_of_one_le_right' le_self_add
    have := ENNReal.toReal_mono (measure_ne_top _ _) h
    rwa [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
  set J := (jacobiMeasure (a - 1) (a - 1)).real univ with hJdef
  have hJ := jacobiMeasure_real_pos ha'
  set M : ℝ := min 1 (2 ^ (a - 1))
  have : 0 < M := lt_min one_pos (by positivity)
  refine ⟨J⁻¹ * M / a, by positivity, fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ 1 - s := by linarith [hs.2]
  rw [← integral_indicator_one measurableSet_Icc, integral_latMeasure_of_ne ha'.ne', ← hJdef]
  have e : J⁻¹ * M / a * s ^ a = J⁻¹ * (M * (s ^ a / a)) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hJ.le)
  have hw : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1)) (Ioo (-1) 1) :=
    integrableOn_jacobiWeight_iff.2 ⟨by linarith, by linarith⟩
  have hsub : Ioo (1 - s) 1 ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left (by linarith)
  have hv : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (a - 1)) (Ioo (1 - s) 1) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s)
      (r := a - 1) (by linarith)).comp_sub_left 1
    rw [sub_zero] at h
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hs.1])).1 h.symm).mono_set
      Ioo_subset_Ioc_self
  have hvi : ∫ u in Ioo (1 - s) 1, (1 - u) ^ (a - 1) = s ^ a / a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [hs.1]),
      intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (a - 1)), sub_self, sub_sub_cancel,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha'.ne', sub_zero]
  have h1 : (∫ u in Ioo (1 - s) 1, M * (1 - u) ^ (a - 1)) ≤
      ∫ u in Ioo (1 - s) 1, (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) := by
    refine setIntegral_mono_on (hv.const_mul _) (hw.mono_set hsub) measurableSet_Ioo
      fun u hu ↦ ?_
    have hu0 : 0 < u := hs0.trans_lt hu.1
    have hMu : M ≤ (1 + u) ^ (a - 1) := by
      rcases le_total 0 (a - 1) with h | h
      · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith) h)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hu.2]) h)
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hMu (Real.rpow_nonneg (by linarith [hu.2]) _)
  rw [integral_const_mul, hvi] at h1
  refine h1.trans ?_
  have e2 : ∫ u in Ioo (1 - s) 1, (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) =
      ∫ u in Ioo (1 - s) 1, (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) *
        (Icc (1 - s) 1).indicator 1 u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [indicator_of_mem (Ioo_subset_Icc_self hu), Pi.one_apply, mul_one]
  rw [e2]
  have hnn : ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1),
      0 ≤ (1 - u) ^ (a - 1) * (1 + u) ^ (a - 1) * (Icc (1 - s) 1).indicator 1 u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h1 : 0 ≤ 1 - u := by linarith [hu.2]
    have h2 : 0 ≤ 1 + u := by linarith [hu.1]
    exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  refine setIntegral_mono_set ?_ hnn (Eventually.of_forall hsub)
  refine (hw.indicator (measurableSet_Icc (a := 1 - s) (b := 1))).congr_fun (fun u _ ↦ ?_)
    measurableSet_Ioo
  by_cases hu : u ∈ Icc (1 - s) 1 <;> simp [hu]

/-- The quantity `1 + k h` varies slowly. -/
theorem one_add_mul_height_le {k : ℝ} (hk : 0 ≤ k) {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) :
    1 + k * height x ≤ (1 + k * height y) * (1 + k * ballDist x y) := by
  have h := (abs_le.1 (abs_height_sub_le hx hy)).2
  have h1 := mul_le_mul_of_nonneg_left h hk
  have h2 : 0 ≤ (k * height y) * (k * ballDist x y) :=
    mul_nonneg (mul_nonneg hk (height_nonneg y)) (mul_nonneg hk (ballDist_mem_Icc x y).1)
  linear_combination h1 + h2

/-- `(1 + k h(x)) (1 + k h(y)) ≤ 2 (1 + k² h(x) h(y)) (1 + k ρ(x, y))`. -/
theorem one_add_mul_height_mul_le {k : ℝ} (hk : 0 ≤ k) {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) :
    (1 + k * height x) * (1 + k * height y) ≤
      2 * (1 + k ^ 2 * (height x * height y)) * (1 + k * ballDist x y) := by
  wlog h : height x ≤ height y generalizing x y
  · have := this hy hx (le_of_not_ge h)
    rw [ballDist_comm, mul_comm (height y)] at this
    linear_combination this
  have h1 := one_add_mul_height_le hk hy hx
  rw [ballDist_comm] at h1
  have hx0 := height_nonneg x
  have hρ := (ballDist_mem_Icc x y).1
  have h2 : (1 + k * height x) ^ 2 ≤ 2 * (1 + k ^ 2 * (height x * height y)) := by
    have h3 := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg k) hx0)
    nlinarith [sq_nonneg (k * height x - 1)]
  calc (1 + k * height x) * (1 + k * height y)
      ≤ (1 + k * height x) * ((1 + k * height x) * (1 + k * ballDist x y)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + k * height x) ^ 2 * (1 + k * ballDist x y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- `1 - cos ρ` controls `ρ²`. -/
private lemma sq_one_add_le (k : ℝ) {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) :
    (1 + k * ballDist x y) ^ 2 ≤ 10 * (1 + k ^ 2 * (1 - Real.cos (ballDist x y))) := by
  have h := (chord_bounds hx hy).1
  rw [← two_mul_one_sub_cos_ballDist hx hy] at h
  set ρ := ballDist x y
  have h2 : ρ ^ 2 / 5 ≤ 1 - Real.cos ρ := by
    refine le_trans ?_ (by linarith : (2 / Real.pi * ρ) ^ 2 / 2 ≤ 1 - Real.cos ρ)
    have hπ : Real.pi ^ 2 ≤ 10 := by
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have e : (2 / Real.pi * ρ) ^ 2 / 2 = ρ ^ 2 * 2 / Real.pi ^ 2 := by ring
    rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
    have := mul_le_mul_of_nonneg_left hπ (sq_nonneg ρ)
    linear_combination this
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg k)
  nlinarith [sq_nonneg (k * ρ - 1)]

private lemma inv_pow_le_rpow {E D γ a : ℝ} (hE : 1 ≤ E) (hD : 0 < D) {m : ℕ} (h : E ^ 2 ≤ 10 * D)
    (hm : γ + a ≤ 2 * m) : (D ^ m)⁻¹ ≤ 10 ^ m * E ^ (-γ - a) := by
  have hE0 : 0 < E := by linarith
  have h2 : E ^ (γ + a) ≤ E ^ (2 * m) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hE ?_
    exact_mod_cast hm
  have h3 : E ^ (γ + a) ≤ 10 ^ m * D ^ m := by
    rw [pow_mul] at h2
    rw [← mul_pow]
    exact h2.trans (pow_le_pow_left₀ (sq_nonneg _) h _)
  rw [show -γ - a = -(γ + a) by ring, Real.rpow_neg hE0.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hE0 _), inv_mul_le_iff₀ (pow_pos hD _)]
  linear_combination h3

private lemma one_add_rpow_neg_le {a H E P : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hE : 0 < E) (hP : 0 < P)
    (h : P ≤ 2 * (1 + H) * E) : (1 + H) ^ (-a) ≤ 2 ^ a * E ^ a / P ^ a := by
  have h1 : 0 < 1 + H := by linarith
  have h3 := Real.rpow_le_rpow hP.le h ha
  rw [Real.mul_rpow (by linarith : (0 : ℝ) ≤ 2 * (1 + H)) hE.le,
    Real.mul_rpow (by norm_num) h1.le] at h3
  rw [Real.rpow_neg h1.le, le_div_iff₀ (Real.rpow_pos_of_pos hP _),
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos h1 _)]
  linear_combination h3

/-- **The integral of the decay.** For every `γ` there is an exponent `m` such that the integral of
`(1 + k² (1 - t_u))⁻ᵐ`, `t_u = ⟨x, y⟩ + u h(x) h(y)`, decays like the kernel. -/
theorem exists_integral_decay (ha : 0 ≤ a) (γ : ℝ) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      ∀ y ∈ closedBall (0 : Rn n) 1,
        ∫ u, ((1 + (k : ℝ) ^ 2 * (1 - (⟪x, y⟫ + u * (height x * height y)))) ^ m)⁻¹
            ∂latMeasure a ≤
          C / (((1 + k * height x) * (1 + k * height y)) ^ a * (1 + k * ballDist x y) ^ γ) := by
  have := isProbabilityMeasure_latMeasure ha
  set m₁ : ℕ := ⌈|γ| + a⌉₊
  set m₂ : ℕ := ⌈a + 1⌉₊
  have hm₁ : |γ| + a ≤ m₁ := Nat.le_ceil _
  obtain ⟨C, hC, hI⟩ := exists_integral_latMeasure_inv_le ha (m := m₂) (Nat.le_ceil _)
  refine ⟨m₁ + m₂, 10 ^ m₁ * C * 2 ^ a, by positivity, fun k hk x hx y hy ↦ ?_⟩
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  set H : ℝ := (k : ℝ) ^ 2 * (height x * height y) with hH
  have hH0 : 0 ≤ H :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (height_nonneg x) (height_nonneg y))
  set A : ℝ := 1 - Real.cos (ballDist x y) with hA
  have hA0 : 0 ≤ A := by linarith [Real.cos_le_one (ballDist x y)]
  set D : ℝ := 1 + (k : ℝ) ^ 2 * A with hD
  have hD0 : 0 < D := by positivity
  -- the two factors separate
  have hpt : ∀ᵐ u ∂latMeasure a,
      ((1 + (k : ℝ) ^ 2 * (1 - (⟪x, y⟫ + u * (height x * height y)))) ^ (m₁ + m₂))⁻¹ ≤
        (D ^ m₁)⁻¹ * ((1 + H * (1 - u)) ^ m₂)⁻¹ := by
    filter_upwards [ae_mem_latMeasure a] with u hu
    have hB : 0 ≤ H * (1 - u) := mul_nonneg hH0 (by linarith [hu.2])
    have e : 1 + (k : ℝ) ^ 2 * (1 - (⟪x, y⟫ + u * (height x * height y))) =
        D + H * (1 - u) := by
      rw [hD, hA, hH, cos_ballDist hx hy]
      ring
    rw [e, ← mul_inv]
    have hAk : 0 ≤ (k : ℝ) ^ 2 * A := mul_nonneg (sq_nonneg _) hA0
    refine inv_anti₀ (mul_pos (pow_pos hD0 _) (pow_pos (by linarith) _)) ?_
    rw [pow_add]
    have h1 : D ≤ D + H * (1 - u) := le_add_of_nonneg_right hB
    have h2 : 1 + H * (1 - u) ≤ D + H * (1 - u) := by rw [hD]; linarith
    exact mul_le_mul (pow_le_pow_left₀ hD0.le h1 _) (pow_le_pow_left₀ (by linarith) h2 _)
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hint : Integrable (fun u ↦ ((1 + H * (1 - u)) ^ m₂)⁻¹) (latMeasure a) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards [ae_mem_latMeasure a] with u hu
    have h1 : 1 ≤ 1 + H * (1 - u) :=
      le_add_of_nonneg_right (mul_nonneg hH0 (by linarith [hu.2]))
    rw [norm_inv, norm_pow, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have h1 := integral_mono_of_nonneg (by
    filter_upwards [ae_mem_latMeasure a] with u hu
    have ht := (inner_add_mul_height_mem hx hy hu).2
    exact inv_nonneg.2 (pow_nonneg (add_nonneg zero_le_one
      (mul_nonneg (sq_nonneg _) (by linarith))) _)) (hint.const_mul _) hpt
  rw [integral_const_mul] at h1
  refine h1.trans ?_
  set E : ℝ := 1 + k * ballDist x y
  have hE1 : 1 ≤ E := le_add_of_nonneg_right (mul_nonneg hk0 (ballDist_mem_Icc x y).1)
  have hE0 : 0 < E := by linarith
  have hF : (D ^ m₁)⁻¹ ≤ 10 ^ m₁ * E ^ (-γ - a) :=
    inv_pow_le_rpow hE1 hD0 (sq_one_add_le k hx hy) (by linarith [le_abs_self γ, abs_nonneg γ])
  set P : ℝ := (1 + k * height x) * (1 + k * height y)
  have hP0 : 0 < P := by
    have := height_nonneg x
    have := height_nonneg y
    positivity
  have hS : (1 + H) ^ (-a) ≤ 2 ^ a * E ^ a / P ^ a :=
    one_add_rpow_neg_le ha hH0 hE0 hP0 (one_add_mul_height_mul_le hk0 hx hy)
  calc (D ^ m₁)⁻¹ * ∫ u, ((1 + H * (1 - u)) ^ m₂)⁻¹ ∂latMeasure a
      ≤ (10 ^ m₁ * E ^ (-γ - a)) * (C * (2 ^ a * E ^ a / P ^ a)) := by
        refine mul_le_mul hF ((hI H hH0).trans (mul_le_mul_of_nonneg_left hS hC.le)) ?_
          (by positivity)
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_mem_latMeasure a] with u hu
        exact inv_nonneg.2 (pow_nonneg (add_nonneg zero_le_one
          (mul_nonneg hH0 (by linarith [hu.2]))) _)
    _ = 10 ^ m₁ * C * 2 ^ a / (P ^ a * E ^ γ) := by
        rw [show -γ - a = -γ + -a by ring, Real.rpow_add hE0, Real.rpow_neg hE0.le,
          Real.rpow_neg hE0.le]
        have := (Real.rpow_pos_of_pos hE0 a).ne'
        field_simp

/-- `|t_x - t_y| ≤ √(2 (1 - t_y)) ρ(x, y) + ρ(x, y)² / 2`. -/
private lemma abs_sub_le_sqrt_mul_add {w x y : Rn n} (hw : w ∈ closedBall 0 1)
    (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    {tx ty : ℝ} (htx : tx = ⟪w, x⟫ + u * (height w * height x))
    (hty : ty = ⟪w, y⟫ + u * (height w * height y)) :
    |tx - ty| ≤ √2 * √(1 - ty) * ballDist x y + ballDist x y ^ 2 / 2 := by
  set X : WithLp 2 (Rn n × ℝ) := WithLp.toLp 2 (x, height x) with hX
  set Y : WithLp 2 (Rn n × ℝ) := WithLp.toLp 2 (y, height y) with hY
  set W : WithLp 2 (Rn n × ℝ) := WithLp.toLp 2 (w, u * height w) with hW
  have hWX : ⟪W, X⟫ = tx := by
    rw [htx, hW, hX]; simp [WithLp.prod_inner_apply]; ring
  have hWY : ⟪W, Y⟫ = ty := by
    rw [hty, hW, hY]; simp [WithLp.prod_inner_apply]; ring
  have hnorm : ∀ z ∈ closedBall (0 : Rn n) 1,
      ‖(WithLp.toLp 2 (z, height z) : WithLp 2 (Rn n × ℝ))‖ ^ 2 = 1 := fun z hz ↦ by
    simp [WithLp.prod_norm_sq_eq_of_L2, height_sq hz]
  have hX1 : ‖X‖ ^ 2 = 1 := hnorm x hx
  have hY1 : ‖Y‖ ^ 2 = 1 := hnorm y hy
  have hW1 : ‖W‖ ^ 2 ≤ 1 := by
    have h1 : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one u).2 (abs_le.2 hu)
    have h2 : ‖W‖ ^ 2 = ‖w‖ ^ 2 + (u * height w) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖w‖ ^ 2 + ‖u * height w‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs]
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (height w))
    rw [h2, mul_pow]
    linarith [height_sq hw]
  set r := ballDist x y
  have hr0 : 0 ≤ r := (ballDist_mem_Icc x y).1
  have hXY : ‖X - Y‖ ^ 2 ≤ r ^ 2 := by
    have h1 : ‖X - Y‖ ^ 2 = dist x y ^ 2 + (height x - height y) ^ 2 := by
      simp [hX, hY, WithLp.prod_norm_sq_eq_of_L2, dist_eq_norm, sq_abs]
    rw [h1]
    exact (chord_bounds hx hy).2
  have hXY' : ‖X - Y‖ ≤ r := (sq_le_sq₀ (norm_nonneg _) hr0).1 hXY
  have : 0 ≤ 1 - ty := by
    have := (inner_add_mul_height_mem hw hy hu).2
    rw [hty]; linarith
  have hWYn : ‖W - Y‖ ≤ √2 * √(1 - ty) := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sub_sq_real, hWY, hY1]
    linarith
  have h1 : tx - ty = ⟪W - Y, X - Y⟫ - ‖X - Y‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right, hWX, hWY,
      real_inner_self_eq_norm_sq, real_inner_comm X Y, hX1, hY1]
    ring
  rw [h1]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hWYn hXY' (norm_nonneg _) (by positivity))
  · rw [abs_of_nonneg (by positivity)]
    linarith

/-- The two inequalities for the arguments `t_x = ⟨w, x⟩ + u h(w) h(x)` and `t_y` in the proof of
the Lipschitz estimate (2.5). -/
theorem abs_sub_le_of_ballDist_le {k : ℝ} (hk : 0 < k) {w x y : Rn n} (hw : w ∈ closedBall 0 1)
    (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) (hxy : ballDist x y ≤ 1 / k) {u : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) {tx ty : ℝ} (htx : tx = ⟪w, x⟫ + u * (height w * height x))
    (hty : ty = ⟪w, y⟫ + u * (height w * height y)) :
    k * |tx - ty| ≤ 4 * (k * ballDist x y) * (1 + k ^ 2 * (1 - ty)) / k ∧
      ∀ ξ ∈ uIcc tx ty, (1 + k ^ 2 * (1 - ty)) / 4 ≤ 1 + k ^ 2 * (1 - ξ) := by
  set r := ballDist x y with hr
  have hr0 : 0 ≤ r := (ballDist_mem_Icc x y).1
  have hty1 : 0 ≤ 1 - ty := by
    have := (inner_add_mul_height_mem hw hy hu).2
    rw [hty]; linarith
  set z : ℝ := k * √(1 - ty) with hz
  have hz0 : 0 ≤ z := by positivity
  have hz2 : z ^ 2 = k ^ 2 * (1 - ty) := by rw [hz, mul_pow, Real.sq_sqrt hty1]
  have hkr : k * r ≤ 1 := by
    rw [le_div_iff₀ hk] at hxy
    linear_combination hxy
  have hkr0 : 0 ≤ k * r := mul_nonneg hk.le hr0
  have hdiff : |tx - ty| ≤ √2 * √(1 - ty) * r + r ^ 2 / 2 :=
    abs_sub_le_sqrt_mul_add hw hx hy hu htx hty
  have h2 : √2 ≤ 71 / 50 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  -- in the variable `z`
  have hk2 : k ^ 2 * |tx - ty| ≤ (k * r) * (√2 * z) + (k * r) ^ 2 / 2 := by
    refine (mul_le_mul_of_nonneg_left hdiff (sq_nonneg k)).trans_eq ?_
    rw [hz]; ring
  have hk3 : k ^ 2 * |tx - ty| ≤ (k * r) * (71 / 50 * z + 1 / 2) := by
    refine hk2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hz0) hkr0
    have h4 := mul_le_mul_of_nonneg_left hkr hkr0
    linear_combination h3 + (1 / 2) * h4
  constructor
  · rw [le_div_iff₀ hk, ← hz2]
    have h3 : (k * r) * (71 / 50 * z + 1 / 2) ≤ (k * r) * (4 * (1 + z ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (z - 1)]) hkr0
    linear_combination hk3 + h3
  · have hq : (1 + z ^ 2) / 4 ≤ 1 + k ^ 2 * (1 - ty) := by
      rw [← hz2]; linarith [sq_nonneg z]
    have htx1 : 0 ≤ 1 - tx := by
      have := (inner_add_mul_height_mem hw hx hu).2
      rw [htx]; linarith
    have hp : (1 + z ^ 2) / 4 ≤ 1 + k ^ 2 * (1 - tx) := by
      have h3 : k ^ 2 * (tx - ty) ≤ k ^ 2 * |tx - ty| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg k)
      have h4 : (k * r) * (71 / 50 * z + 1 / 2) ≤ 1 * (71 / 50 * z + 1 / 2) :=
        mul_le_mul_of_nonneg_right hkr (by positivity)
      have h5 : 0 ≤ k ^ 2 * (1 - tx) := mul_nonneg (sq_nonneg _) htx1
      rcases le_total (z ^ 2) 3 with h | h
      · linarith
      · have h6 : 17 / 10 ≤ z := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h6)]
    intro ξ hξ
    rw [← hz2]
    have hmax : ξ ≤ max tx ty := hξ.2
    rcases le_total tx ty with h | h
    · rw [max_eq_right h] at hmax
      have h3 := mul_le_mul_of_nonneg_left (by linarith : 1 - ty ≤ 1 - ξ) (sq_nonneg k)
      rw [← hz2] at hq h3
      linarith
    · rw [max_eq_left h] at hmax
      have h3 := mul_le_mul_of_nonneg_left (by linarith : 1 - tx ≤ 1 - ξ) (sq_nonneg k)
      linarith

end PolyInterp
