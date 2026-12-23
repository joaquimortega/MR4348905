/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Kernel
public import PolyInterp.Zonal.MehlerHeine
public import PolyInterp.Hilbert.Density

/-!
# The Bergman measures of the ball

The measures `(dim P_k)⁻¹ β_k(μ_a, x) dμ_a(x)` converge to `ballEquilibrium n`, for every `a ≥ 0`.
For `a = 0` the kernel on the diagonal is explicit; the general case follows by comparison.
In the paper this is a case of the theorem of Berman, Boucksom and Witt Nyström. See
`blueprint/G_density.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ}

/-- The integral for `μ_a` is the integral for `μ_0` with the weight `(1 - |y|²)^a`. -/
theorem integral_ballMeasure_eq_integral_zero (n : ℕ) (a : ℝ) (f : Rn n → ℝ) :
    ∫ y, f y ∂ballMeasure n a = ∫ y, (1 - ‖y‖ ^ 2) ^ a * f y ∂ballMeasure n 0 := by
  have hae : closedBall (0 : Rn n) 1 =ᵐ[volume] ball (0 : Rn n) 1 := by
    rw [← ball_union_sphere]
    exact union_ae_eq_left_of_ae_eq_empty
      (ae_eq_empty.2 (Measure.addHaar_sphere_of_ne_zero volume _ one_ne_zero))
  rw [integral_ballMeasure, integral_ballMeasure, setIntegral_congr_set hae,
    setIntegral_congr_set hae]
  refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  have h : 0 < 1 - ‖y‖ ^ 2 := by
    rw [mem_ball_zero_iff] at hy
    nlinarith [norm_nonneg y]
  rw [← mul_assoc, ← Real.rpow_add h]
  ring_nf

/-- The measure `μ_a`, `a ≥ 0`, is at most `μ_0`. -/
theorem ballMeasure_le_ballMeasure_zero (n : ℕ) (ha : 0 ≤ a) :
    ballMeasure n a ≤ ballMeasure n 0 := by
  refine withDensity_mono ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Eventually.of_forall fun x ↦ ?_
    have : x = 0 := Subsingleton.elim _ _
    simp [this]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs : ∀ᵐ x ∂volume.restrict (closedBall (0 : Rn n) 1), x ∈ ball (0 : Rn n) 1 := by
    refine (ae_restrict_iff' measurableSet_closedBall).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.addHaar_sphere_of_ne_zero volume (0 : Rn n) one_ne_zero)] with x hx hx'
    rw [← ball_union_sphere] at hx'
    exact hx'.resolve_right hx
  filter_upwards [hs] with x hx
  rw [mem_ball_zero_iff] at hx
  have h : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge h
    (by nlinarith [sq_nonneg ‖x‖]) (by linarith))

/-- The equilibrium measure of the ball is a probability measure. -/
theorem isProbabilityMeasure_ballEquilibrium (hn : 1 ≤ n) :
    IsProbabilityMeasure (ballEquilibrium n) := by
  have := (isAdmissible_ballMeasure hn (le_refl (0 : ℝ))).isFiniteMeasure
  have h0 : ballMeasure n 0 univ ≠ 0 := fun h ↦ by
    have := ballMass_pos hn (le_refl (0 : ℝ))
    simp [ballMass, measureReal_def, h] at this
  refine ⟨?_⟩
  rw [ballEquilibrium, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)

/-- The kernel on the diagonal for `a = 0`. -/
theorem diag_ball_zero (hn : 1 ≤ n) (hK : IsPolyKernel (ballMeasure n 0) K) (k : ℕ) {x : Rn n}
    (hx : x ∈ closedBall 0 1) :
    K k x x = (2 * ballMass n 0)⁻¹ * ((zonalSum (ballParam n 0) (fun _ ↦ 1) k).eval 1 +
      (zonalSum (ballParam n 0) (fun _ ↦ 1) k).eval (2 * ‖x‖ ^ 2 - 1)) := by
  rw [(hK k).eq_zonalKer hn le_rfl x x, zonalKer_eq_zonalAvg le_rfl _ hx hx]
  have hh : height x * height x = 1 - ‖x‖ ^ 2 := by
    rw [mem_closedBall_zero_iff] at hx
    exact Real.mul_self_sqrt (by nlinarith [norm_nonneg x])
  have h : ∀ g : Polynomial ℝ, zonalAvg 0 g x x =
      2⁻¹ * (g.eval 1 + g.eval (2 * ‖x‖ ^ 2 - 1)) := by
    intro g
    rw [zonalAvg, latMeasure, ite_eq_left rfl, integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac, hh, real_inner_self_eq_norm_sq]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    congr 3 <;> ring
  rw [h, mul_inv]
  ring

/-- The limit of the kernels on the diagonal, for `a = 0`. -/
theorem tendsto_diag_ball_zero (hn : 1 ≤ n) (hK : IsPolyKernel (ballMeasure n 0) K) {x : Rn n}
    (hx : x ∈ ball 0 1) :
    Tendsto (fun k ↦ K k x x / dimPoly n k) atTop (𝓝 (ballMass n 0)⁻¹) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : -1 / 2 ≤ ballParam n 0 := by
    unfold ballParam
    linarith
  set S : ℕ → Polynomial ℝ := fun k ↦ zonalSum (ballParam n 0) (fun _ ↦ 1) k with hS
  have hS1 : Tendsto (fun k ↦ (S k).eval 1 / dimPoly n k) atTop (𝓝 2) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) / k) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have : (k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub hk, Nat.cast_one, sub_div, div_self this]
    have h2 := (tendsto_dimPoly_div (n := n) h1).const_add 1
    rw [one_pow, one_add_one_eq_two] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hd : (dimPoly n k : ℝ) ≠ 0 := by exact_mod_cast (dimPoly_pos n k).ne'
    have hα0 : ballParam n 0 = (n : ℝ) / 2 - 1 := by rw [ballParam, zero_add]
    simp only [hS]
    rw [hα0, eval_one_zonalSum_one hn, ite_eq_right (by omega), ← dimPoly_eq, ← dimPoly_eq, add_div,
      div_self hd]
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  have hx2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  set t : ℝ := 2 * ‖x‖ ^ 2 - 1
  have htm : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg ‖x‖], by linarith⟩
  have h1t : 0 < 1 - t := by linarith
  have hSt : Tendsto (fun k ↦ (S k).eval t / (S k).eval 1) atTop (𝓝 0) := by
    obtain ⟨C, _, h⟩ := exists_one_sub_mul_abs_eval_zonalSum_one_le hα
    refine squeeze_zero_norm' (a := fun k : ℕ ↦ C / (1 - t) / k) ?_
      (tendsto_const_div_atTop_nhds_zero_nat _)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos := eval_one_zonalSum_one_pos hα k
    have h' := h k hk t htm
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    rw [div_right_comm, div_mul_eq_mul_div, le_div_iff₀ h1t, mul_comm]
    exact h'
  have h := ((hS1.mul (hSt.const_add 1)).const_mul (2 * ballMass n 0)⁻¹)
  have hlim : (2 * ballMass n 0)⁻¹ * (2 * (1 + 0)) = (ballMass n 0)⁻¹ := by
    have := (ballMass_pos hn (le_refl (0 : ℝ))).ne'
    field_simp
    ring
  rw [hlim] at h
  refine h.congr fun k ↦ ?_
  have hpos : (S k).eval 1 ≠ 0 := (eval_one_zonalSum_one_pos hα k).ne'
  rw [diag_ball_zero hn hK k (ball_subset_closedBall hx)]
  change _ = (2 * ballMass n 0)⁻¹ * ((S k).eval 1 + (S k).eval t) / dimPoly n k
  field_simp

/-- The kernel on the diagonal is at most `C k^n (1 - |x|²)^{-a}` in the open ball, and at most
`C k^{n + 2a}` in the closed ball. -/
private theorem exists_diag_le_ball (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      K k x x ≤ C * (k : ℝ) ^ ((n : ℝ) + 2 * a) ∧
        (‖x‖ < 1 → (1 - ‖x‖ ^ 2) ^ a * K k x x ≤ C * (k : ℝ) ^ n) := by
  obtain ⟨C, hC, h⟩ := exists_diag_bounds_ball hn ha hK
  refine ⟨C, hC, fun k hk x hx ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hh : 0 ≤ height x := Real.sqrt_nonneg _
  have hb := (h k hk x hx).2
  constructor
  · refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have h1 : (1 / (k : ℝ)) ^ (2 * a) ≤ (height x + 1 / k) ^ (2 * a) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    rw [ballSize, Real.rpow_add hk0, Real.rpow_natCast]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h1).trans_eq ?_
    rw [one_div, Real.inv_rpow hk0.le, div_inv_eq_mul]
  · intro hx1
    have hw : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hwa : 0 < (1 - ‖x‖ ^ 2) ^ a := Real.rpow_pos_of_pos hw a
    have h2 : (1 - ‖x‖ ^ 2) ^ a = height x ^ (2 * a) := by
      rw [height, Real.sqrt_eq_rpow, ← Real.rpow_mul hw.le]
      ring_nf
    have h1 : (1 - ‖x‖ ^ 2) ^ a ≤ (height x + 1 / k) ^ (2 * a) := by
      rw [h2]
      exact Real.rpow_le_rpow hh (le_add_of_nonneg_right (by positivity)) (by linarith)
    have h3 : ballSize n a k x ≤ (k : ℝ) ^ n / (1 - ‖x‖ ^ 2) ^ a :=
      div_le_div_of_nonneg_left (by positivity) hwa h1
    calc (1 - ‖x‖ ^ 2) ^ a * K k x x
        ≤ (1 - ‖x‖ ^ 2) ^ a * (C * ((k : ℝ) ^ n / (1 - ‖x‖ ^ 2) ^ a)) :=
          mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left h3 hC.le)) hwa.le
      _ = C * (k : ℝ) ^ n := by field_simp

/-- The polynomial `(1 - |y - x|² / 4)^j`, which peaks at `x`. -/
private def peakBall (x : Rn n) (j : ℕ) (y : Rn n) : ℝ := (1 - ‖y - x‖ ^ 2 / 4) ^ j

private theorem peakBall_mem (x : Rn n) (j : ℕ) : peakBall x j ∈ polySpace n (2 * j) := by
  have h : (fun y : Rn n ↦ 1 - ‖y - x‖ ^ 2 / 4) ∈ polySpace n 2 := by
    have h : (fun y : Rn n ↦ 1 - ‖y - x‖ ^ 2 / 4) =
        (fun _ ↦ 1 - ‖x‖ ^ 2 / 4) + (2⁻¹ : ℝ) • (fun y ↦ ⟪x, y⟫) -
          (4⁻¹ : ℝ) • fun y ↦ ‖y‖ ^ 2 := by
      funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [norm_sub_sq_real, real_inner_comm]
      ring
    rw [h]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (const_mem_polySpace _ _)
      (Submodule.smul_mem _ _ (polySpace_mono one_le_two (inner_mem_polySpace x))))
      (Submodule.smul_mem _ _ norm_sq_mem_polySpace)
  have := polynomial_comp_mem_polySpace (q := Polynomial.X ^ j) (k := j)
    (Polynomial.natDegree_X_pow_le j) h
  have e : peakBall x j = fun y ↦ (1 - ‖y - x‖ ^ 2 / 4) ^ j := rfl
  rw [e]
  simpa using this

private theorem peakBall_self (x : Rn n) (j : ℕ) : peakBall x j x = 1 := by
  simp [peakBall]

private theorem peakBall_sq_le_one {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) (j : ℕ) : peakBall x j y ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff] at hx hy
  have h2 : ‖y - x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have h4 : ‖y - x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (y - x)]
  refine pow_le_one₀ (pow_nonneg (by linarith) _) (pow_le_one₀ (by linarith) ?_)
  linarith [sq_nonneg ‖y - x‖]

private theorem peakBall_sq_le_of_le {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) {δ : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ ‖y - x‖) (j : ℕ) :
    peakBall x j y ^ 2 ≤ (1 - δ ^ 2 / 4) ^ (2 * j) := by
  rw [mem_closedBall_zero_iff] at hx hy
  have h2 : ‖y - x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have h4 : ‖y - x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (y - x)]
  rw [peakBall, ← pow_mul, mul_comm]
  exact pow_le_pow_left₀ (by linarith) (by nlinarith) _

/-- The upper estimate of the comparison, at one point and one degree. -/
private theorem diag_le_of_peak (hn : 1 ≤ n) (ha : 0 ≤ a) {K K₀ : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n a) K) (hK₀ : IsPolyKernel (ballMeasure n 0) K₀)
    {x : Rn n} (hx : x ∈ closedBall 0 1) {δ m A : ℝ} (hδ : 0 ≤ δ) (hm : 0 < m)
    (hnear : ∀ y ∈ closedBall (0 : Rn n) 1, ‖y - x‖ < δ → m ≤ (1 - ‖y‖ ^ 2) ^ a)
    {k j : ℕ} (hA : ∀ y ∈ closedBall (0 : Rn n) 1, K k y y ≤ A)
    (hδ2 : δ ≤ 2) :
    K k x x ≤ K₀ (k + 2 * j) x x *
      (m⁻¹ + (1 - δ ^ 2 / 4) ^ (2 * j) * (A * ballMass n 0)) := by
  have hμ := isAdmissible_ballMeasure hn ha
  have hμ0 := isAdmissible_ballMeasure hn (le_refl (0 : ℝ))
  have := hμ0.isFiniteMeasure
  set β := K k x x with hβ
  set p := K k x
  have hpm : p ∈ polySpace n k := (hK k).mem x
  have hpc : Continuous p := continuous_of_mem_polySpace hpm
  have hQm := peakBall_mem x j
  have hQc : Continuous (peakBall x j) := continuous_of_mem_polySpace hQm
  have hβpos : 0 < β := hK.diag_pos hμ k x
  have hβ0 : 0 ≤ K₀ (k + 2 * j) x x := (hK₀ _).diag_nonneg x
  have h1 := (hK₀ (k + 2 * j)).sq_le (hμ0.isL2Space _) (mul_mem_polySpace hpm hQm) x
  have hpx : p x * peakBall x j x = β := by rw [peakBall_self, mul_one]
  rw [hpx] at h1
  have hpa : ∫ y, p y ^ 2 ∂ballMeasure n a = β := ((hK k).diag_eq x).symm
  -- the norm for `μ_0` of `p`
  have hp0 : ∫ y, p y ^ 2 ∂ballMeasure n 0 ≤ A * ballMass n 0 * β := by
    have h : ∀ᵐ y ∂ballMeasure n 0, p y ^ 2 ≤ A * β := by
      filter_upwards [ae_mem_ball_ballMeasure n 0] with y hy
      have hy' := ball_subset_closedBall hy
      have h := (hK k).sq_le (hμ.isL2Space k) hpm y
      rw [hpa] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hA y hy') hβpos.le)
    refine (integral_mono_ae (hμ0.integrable (hpc.pow 2)) (integrable_const _) h).trans_eq ?_
    rw [integral_const, smul_eq_mul, ballMass]
    ring
  have hw : Continuous fun y : Rn n ↦ (1 - ‖y‖ ^ 2) ^ a :=
    (continuous_const.sub (continuous_norm.pow 2)).rpow_const fun _ ↦ Or.inr ha
  have h2 : ∫ y, (p y * peakBall x j y) ^ 2 ∂ballMeasure n 0 ≤
      β * (m⁻¹ + (1 - δ ^ 2 / 4) ^ (2 * j) * (A * ballMass n 0)) := by
    set q : ℝ := (1 - δ ^ 2 / 4) ^ (2 * j) with hq
    have hq0 : 0 ≤ q := pow_nonneg (by nlinarith) _
    have hi1 : Integrable (fun y ↦ m⁻¹ * ((1 - ‖y‖ ^ 2) ^ a * p y ^ 2)) (ballMeasure n 0) :=
      (hμ0.integrable (hw.mul (hpc.pow 2))).const_mul _
    have hi2 : Integrable (fun y ↦ q * p y ^ 2) (ballMeasure n 0) :=
      (hμ0.integrable (hpc.pow 2)).const_mul _
    have h : ∀ᵐ y ∂ballMeasure n 0, (p y * peakBall x j y) ^ 2 ≤
        m⁻¹ * ((1 - ‖y‖ ^ 2) ^ a * p y ^ 2) + q * p y ^ 2 := by
      filter_upwards [ae_mem_ball_ballMeasure n 0] with y hy
      have hy' := ball_subset_closedBall hy
      have hw0 : 0 ≤ (1 - ‖y‖ ^ 2) ^ a := by
        refine Real.rpow_nonneg ?_ _
        rw [mem_ball_zero_iff] at hy
        nlinarith [norm_nonneg y]
      rw [mul_pow]
      rcases lt_or_ge ‖y - x‖ δ with hd | hd
      · have h1 : 1 ≤ m⁻¹ * (1 - ‖y‖ ^ 2) ^ a := by
          rw [← div_eq_inv_mul, one_le_div hm]
          exact hnear y hy' hd
        calc p y ^ 2 * peakBall x j y ^ 2 ≤ p y ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (peakBall_sq_le_one hx hy' j) (sq_nonneg _)
          _ ≤ p y ^ 2 * (m⁻¹ * (1 - ‖y‖ ^ 2) ^ a) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ ≤ m⁻¹ * ((1 - ‖y‖ ^ 2) ^ a * p y ^ 2) + q * p y ^ 2 := by
              have := mul_nonneg hq0 (sq_nonneg (p y))
              linarith
      · have h1 : 0 ≤ m⁻¹ * ((1 - ‖y‖ ^ 2) ^ a * p y ^ 2) :=
          mul_nonneg (inv_nonneg.2 hm.le) (mul_nonneg hw0 (sq_nonneg _))
        have h2 := mul_le_mul_of_nonneg_left (peakBall_sq_le_of_le hx hy' hδ hd j)
          (sq_nonneg (p y))
        rw [← hq] at h2
        linarith
    have hi : Integrable (fun y ↦ (p y * peakBall x j y) ^ 2) (ballMeasure n 0) :=
      hμ0.integrable ((hpc.mul hQc).pow 2)
    refine (integral_mono_ae hi (hi1.add hi2) h).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      ← integral_ballMeasure_eq_integral_zero n a (fun y ↦ p y ^ 2), hpa]
    have h3 := mul_le_mul_of_nonneg_left hp0 hq0
    linarith
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hβ0)
  refine le_of_mul_le_mul_left ?_ hβpos
  linarith

/-- The lower estimate of the comparison, at one point and one degree. -/
private theorem diag_zero_le_of_peak (hn : 1 ≤ n) (ha : 0 ≤ a) {K K₀ : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n a) K) (hK₀ : IsPolyKernel (ballMeasure n 0) K₀)
    {x : Rn n} (hx : x ∈ closedBall 0 1) {δ M : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) (hM : 0 ≤ M)
    (hnear : ∀ y ∈ closedBall (0 : Rn n) 1, ‖y - x‖ < δ → (1 - ‖y‖ ^ 2) ^ a ≤ M)
    (k j : ℕ) :
    K₀ k x x ≤ K (k + 2 * j) x x * (M + (1 - δ ^ 2 / 4) ^ (2 * j)) := by
  have hμ := isAdmissible_ballMeasure hn ha
  have hμ0 := isAdmissible_ballMeasure hn (le_refl (0 : ℝ))
  set β := K₀ k x x with hβ
  set p := K₀ k x
  have hpm : p ∈ polySpace n k := (hK₀ k).mem x
  have hpc : Continuous p := continuous_of_mem_polySpace hpm
  have hQm := peakBall_mem x j
  have hQc : Continuous (peakBall x j) := continuous_of_mem_polySpace hQm
  have hβpos : 0 < β := hK₀.diag_pos hμ0 k x
  have h1 := (hK (k + 2 * j)).sq_le (hμ.isL2Space _) (mul_mem_polySpace hpm hQm) x
  have hpx : p x * peakBall x j x = β := by rw [peakBall_self, mul_one]
  rw [hpx] at h1
  have hp0 : ∫ y, p y ^ 2 ∂ballMeasure n 0 = β := ((hK₀ k).diag_eq x).symm
  have hw : Continuous fun y : Rn n ↦ (1 - ‖y‖ ^ 2) ^ a :=
    (continuous_const.sub (continuous_norm.pow 2)).rpow_const fun _ ↦ Or.inr ha
  have h2 : ∫ y, (p y * peakBall x j y) ^ 2 ∂ballMeasure n a ≤
      β * (M + (1 - δ ^ 2 / 4) ^ (2 * j)) := by
    set q : ℝ := (1 - δ ^ 2 / 4) ^ (2 * j) with hq
    have hq0 : 0 ≤ q := pow_nonneg (by nlinarith) _
    rw [integral_ballMeasure_eq_integral_zero n a]
    have h : ∀ᵐ y ∂ballMeasure n 0,
        (1 - ‖y‖ ^ 2) ^ a * (p y * peakBall x j y) ^ 2 ≤ (M + q) * p y ^ 2 := by
      filter_upwards [ae_mem_ball_ballMeasure n 0] with y hy
      have hy' := ball_subset_closedBall hy
      rw [mem_ball_zero_iff] at hy
      have h0 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      have : 0 ≤ (1 - ‖y‖ ^ 2) ^ a := Real.rpow_nonneg h0 _
      have hw1 : (1 - ‖y‖ ^ 2) ^ a ≤ 1 :=
        Real.rpow_le_one h0 (by linarith [sq_nonneg ‖y‖]) ha
      have key : (1 - ‖y‖ ^ 2) ^ a * peakBall x j y ^ 2 ≤ M + q := by
        rcases lt_or_ge ‖y - x‖ δ with hd | hd
        · have h := mul_le_mul (hnear y hy' hd) (peakBall_sq_le_one hx hy' j) (sq_nonneg _) hM
          linarith
        · have h := mul_le_mul hw1 (peakBall_sq_le_of_le hx hy' hδ hd j) (sq_nonneg _)
            zero_le_one
          rw [← hq] at h
          linarith
      have h := mul_le_mul_of_nonneg_right key (sq_nonneg (p y))
      calc _ = (1 - ‖y‖ ^ 2) ^ a * peakBall x j y ^ 2 * p y ^ 2 := by ring
        _ ≤ _ := h
    refine (integral_mono_ae (hμ0.integrable (hw.mul ((hpc.mul hQc).pow 2)))
      ((hμ0.integrable (hpc.pow 2)).const_mul _) h).trans_eq ?_
    rw [integral_const_mul]
    simp only [Pi.pow_apply]
    rw [hp0, mul_comm]
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 ((hK _).diag_nonneg x))
  refine le_of_mul_le_mul_left ?_ hβpos
  linarith

/-- Uniform continuity of the weight `(1 - |y|²)^a` in the closed ball. -/
private theorem exists_weight_modulus (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x ∈ closedBall (0 : Rn n) 1, ∀ y ∈ closedBall (0 : Rn n) 1,
      ‖y - x‖ < δ → |(1 - ‖y‖ ^ 2) ^ a - (1 - ‖x‖ ^ 2) ^ a| < ε := by
  have hw : Continuous fun y : Rn n ↦ (1 - ‖y‖ ^ 2) ^ a :=
    (continuous_const.sub (continuous_norm.pow 2)).rpow_const fun _ ↦ Or.inr ha
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Rn n) 1).uniformContinuousOn_of_continuous hw.continuousOn) ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun x hx y hy hd ↦ ?_⟩
  rw [← dist_eq_norm] at hd
  exact h y hy x hx (hd.trans_le (min_le_left _ _))

/-- The powers `q^{2⌊ηk⌋}`, `q < 1`, decrease faster than any power of `k`. -/
private theorem tendsto_pow_floor_mul {q η : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hη : 0 < η) (N : ℕ)
    (A : ℝ) : Tendsto (fun k : ℕ ↦ q ^ (2 * ⌊η * k⌋₊) * (A * (k : ℝ) ^ N)) atTop (𝓝 0) := by
  set s : ℝ := q ^ (2 * η) with hsdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hq0 _
  have hs1 : s < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one N hs0.le hs1).const_mul (|A| / q ^ 2)
  rw [mul_zero] at h
  refine squeeze_zero_norm (fun k ↦ ?_) h
  have h1 : q ^ (2 * ⌊η * k⌋₊) ≤ s ^ k / q ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← pow_add, hsdef, ← Real.rpow_mul_natCast hq0.le,
      ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le ?_
    have := (Nat.lt_floor_add_one (η * k)).le
    push_cast
    linarith
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hq0.le _), Real.norm_eq_abs A,
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) N)]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  ring

/-- The degree of the peak polynomial is at most a quarter of `k`. -/
private theorem four_mul_floor_le {η : ℝ} (hη : 0 ≤ η) (h : η ≤ 4⁻¹) (k : ℕ) :
    4 * ⌊η * k⌋₊ ≤ k := by
  have h1 : (⌊η * k⌋₊ : ℝ) ≤ η * k := Nat.floor_le (by positivity)
  have h2 : η * k ≤ 4⁻¹ * k := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  have h3 : (4 * ⌊η * k⌋₊ : ℝ) ≤ k := by linarith
  exact_mod_cast h3

/-- The arithmetic of the upper estimate of the comparison. -/
private theorem weight_upper_le {w w₀ ε ε' e : ℝ} (hε : 0 < ε) (hw₀ : 0 < w₀) (hw : w₀ ≤ w)
    (hw1 : w ≤ 1) (hε' : ε' = w₀ * ε / (2 + ε)) (he0 : 0 ≤ e) (he : e ≤ ε / 2) :
    w * ((w - ε')⁻¹ + e) ≤ 1 + ε := by
  have h : ε' * (2 + ε) = w₀ * ε := by
    rw [hε']
    field_simp
  have hm : 0 < w - ε' := by
    have h1 : ε' < w₀ := by
      rw [hε', div_lt_iff₀ (by linarith)]
      exact mul_lt_mul_of_pos_left (by linarith) hw₀
    linarith
  have h1 : w * (w - ε')⁻¹ ≤ 1 + ε / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hm]
    have h2 := mul_le_mul_of_nonneg_right hw hε.le
    nlinarith
  have h2 : w * e ≤ ε / 2 := (mul_le_of_le_one_left he0 hw1).trans he
  rw [mul_add]
  linarith

/-- The arithmetic of the lower estimate of the comparison. -/
private theorem weight_lower_le {w w₀ ε ε' e : ℝ} (hε : 0 < ε) (hw₀ : 0 < w₀) (hw : w₀ ≤ w)
    (hε' : ε' = w₀ * ε / (2 + ε)) (he : e ≤ w₀ * ε / 2) : w + ε' + e ≤ (1 + ε) * w := by
  have h1 : ε' ≤ w₀ * ε / 2 := by
    rw [hε']
    exact div_le_div_of_nonneg_left (by positivity) two_pos (by linarith)
  have h2 := mul_le_mul_of_nonneg_right hw hε.le
  linarith

/-- Comparison of the kernels of `μ_a` and `μ_0` on the diagonal: with the factor
`(1 - |y - x|² / 4)^j`, `j ≤ η k`, the weight `(1 - |y|²)^a` acts as its value at `x`. The estimate
is uniform in the compact subsets of the open ball. -/
theorem exists_diag_le_mul_diag_zero (hn : 1 ≤ n) (ha : 0 ≤ a) {K K₀ : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n a) K) (hK₀ : IsPolyKernel (ballMeasure n 0) K₀) {r : ℝ}
    (hr : r < 1) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ closedBall (0 : Rn n) r,
      (1 - ‖x‖ ^ 2) ^ a * K k x x ≤ (1 + ε) * K₀ (k + 2 * ⌊η * k⌋₊) x x ∧
        K₀ (k - 2 * ⌊η * k⌋₊) x x ≤ (1 + ε) * ((1 - ‖x‖ ^ 2) ^ a * K k x x) := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨0, fun k _ x hx ↦ absurd hx (by simp [closedBall_eq_empty.2 hr0])⟩
  -- the weight is uniformly continuous and bounded below
  set w : Rn n → ℝ := fun y ↦ (1 - ‖y‖ ^ 2) ^ a
  set w₀ : ℝ := (1 - r ^ 2) ^ a
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hw₀ : 0 < w₀ := Real.rpow_pos_of_pos hr2 a
  set ε' : ℝ := w₀ * ε / (2 + ε) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδ1, hnear'⟩ := exists_weight_modulus (n := n) ha hε'
  set q : ℝ := 1 - δ ^ 2 / 4 with hqdef
  have hq0 : 0 < q := by nlinarith
  have hq1 : q < 1 := by nlinarith
  -- the degree of the peak polynomial
  set η' : ℝ := min η 4⁻¹
  have hη' : 0 < η' := lt_min hη (by norm_num)
  set j : ℕ → ℕ := fun k ↦ ⌊η' * k⌋₊ with hjdef
  have hj : Tendsto j atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hη')
  have hqj : Tendsto (fun k ↦ q ^ (2 * j k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
      (tendsto_atTop_mono (fun k ↦ by omega) hj)
  obtain ⟨C, hC, hCb⟩ := exists_diag_le_ball hn ha hK
  set N : ℕ := ⌈(n : ℝ) + 2 * a⌉₊
  have hqN : Tendsto (fun k : ℕ ↦ q ^ (2 * j k) * (C * (k : ℝ) ^ N * ballMass n 0)) atTop
      (𝓝 0) := by
    refine (tendsto_pow_floor_mul hq0 hq1 hη' N (C * ballMass n 0)).congr fun k ↦ ?_
    simp only [hjdef]
    ring
  have hev : ∀ᶠ k in atTop, 1 ≤ k ∧ q ^ (2 * j k) ≤ w₀ * ε / 2 ∧
      q ^ (2 * j k) * (C * (k : ℝ) ^ N * ballMass n 0) ≤ ε / 2 := by
    refine (eventually_ge_atTop 1).and (Eventually.and ?_ ?_)
    · exact hqj.eventually_le_const (by positivity)
    · exact hqN.eventually_le_const (by positivity)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨k₀, fun k hk x hx ↦ ?_⟩
  obtain ⟨hk1, hqa, hqb⟩ := hk₀ k hk
  have hxr : ‖x‖ ≤ r := mem_closedBall_zero_iff.1 hx
  have hx1 : x ∈ closedBall (0 : Rn n) 1 := closedBall_subset_closedBall hr.le hx
  have hwx : w₀ ≤ w x :=
    Real.rpow_le_rpow hr2.le (by nlinarith [norm_nonneg x]) ha
  have hwx1 : w x ≤ 1 :=
    Real.rpow_le_one (by nlinarith [norm_nonneg x]) (by linarith [sq_nonneg ‖x‖]) ha
  have hnear : ∀ y ∈ closedBall (0 : Rn n) 1, ‖y - x‖ < δ → |w y - w x| < ε' :=
    fun y hy ↦ hnear' x hx1 y hy
  have hμ0 := isAdmissible_ballMeasure hn (le_refl (0 : ℝ))
  have hjle : j k ≤ ⌊η * k⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have h4j : 4 * j k ≤ k := four_mul_floor_le hη'.le (min_le_right _ _) k
  have hβ : 0 ≤ K k x x := (hK k).diag_nonneg x
  constructor
  · have hm : 0 < w x - ε' := by
      have h1 : ε' < w₀ := by
        rw [hε'def, div_lt_iff₀ (by linarith)]
        exact mul_lt_mul_of_pos_left (by linarith) hw₀
      linarith
    have hA : ∀ y ∈ closedBall (0 : Rn n) 1, K k y y ≤ C * (k : ℝ) ^ N := by
      intro y hy
      refine (hCb k hk1 y hy).1.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (Nat.le_ceil _)
    have h := diag_le_of_peak hn ha hK hK₀ hx1 (δ := δ) hδ.le hm (j := j k)
      (fun y hy hd ↦ by
        have := (abs_lt.1 (hnear y hy hd)).1
        change w x - ε' ≤ w y
        linarith) hA (by linarith)
    have hβ0 : 0 ≤ K₀ (k + 2 * j k) x x := (hK₀ _).diag_nonneg x
    have hM := (ballMass_pos hn (le_refl (0 : ℝ))).le
    have hfac : w x * ((w x - ε')⁻¹ + q ^ (2 * j k) * (C * (k : ℝ) ^ N * ballMass n 0)) ≤
        1 + ε :=
      weight_upper_le hε hw₀ hwx hwx1 hε'def (by positivity) hqb
    have h1 : w x * K k x x ≤ (1 + ε) * K₀ (k + 2 * j k) x x := by
      refine (mul_le_mul_of_nonneg_left h (hw₀.le.trans hwx)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hfac hβ0)
      ring
    exact h1.trans (mul_le_mul_of_nonneg_left
      (hK₀.diag_mono hμ0 x (show k + 2 * j k ≤ k + 2 * ⌊η * k⌋₊ by omega)) (by linarith))
  · have h := diag_zero_le_of_peak hn ha hK hK₀ hx1 (δ := δ) (M := w x + ε') hδ.le
      (by linarith) (by have := hw₀.le.trans hwx; positivity)
      (fun y hy hd ↦ by
        have := (abs_lt.1 (hnear y hy hd)).2
        change w y ≤ w x + ε'
        linarith) (k - 2 * j k) (j k)
    rw [Nat.sub_add_cancel (by omega : 2 * j k ≤ k)] at h
    have hfac : w x + ε' + q ^ (2 * j k) ≤ (1 + ε) * w x :=
      weight_lower_le hε hw₀ hwx hε'def hqa
    have h1 : K₀ (k - 2 * j k) x x ≤ (1 + ε) * (w x * K k x x) := by
      refine h.trans ((mul_le_mul_of_nonneg_left hfac hβ).trans_eq ?_)
      ring
    exact le_trans (hK₀.diag_mono hμ0 x
      (show k - 2 * ⌊η * k⌋₊ ≤ k - 2 * j k by omega)) h1

/-- The limit of the kernels on the diagonal:
`β_k(μ_a, x) / dim P_k → (1 - |x|²)^{-a} / μ₀(𝔹)`. -/
theorem tendsto_diag_ball (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    {x : Rn n} (hx : x ∈ ball 0 1) :
    Tendsto (fun k ↦ K k x x / dimPoly n k) atTop
      (𝓝 ((ballMass n 0)⁻¹ * (1 - ‖x‖ ^ 2) ^ (-a))) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  have hw0 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  set w : ℝ := (1 - ‖x‖ ^ 2) ^ a with hwdef
  have hw : 0 < w := Real.rpow_pos_of_pos hw0 a
  set L : ℝ := (ballMass n 0)⁻¹
  have : 0 < L := inv_pos.2 (ballMass_pos hn le_rfl)
  obtain ⟨K₀, hK₀, -⟩ := (isAdmissible_ballMeasure hn (le_refl (0 : ℝ))).exists_isPolyKernel
  have h0 := tendsto_diag_ball_zero hn hK₀ hx
  -- it is enough to find the limit of `w K_k(x, x) / dim P_k`
  suffices h : Tendsto (fun k ↦ w * (K k x x / dimPoly n k)) atTop (𝓝 L) by
    have h' := h.const_mul w⁻¹
    rw [Real.rpow_neg hw0.le, ← hwdef, mul_comm L]
    refine h'.congr fun k ↦ ?_
    rw [inv_mul_cancel_left₀ hw.ne']
  -- the limits of the kernels of `μ_0` at the shifted degrees
  have hshift : ∀ (m : ℕ → ℕ) (c : ℝ), 0 < c → Tendsto (fun k ↦ (m k : ℝ) / k) atTop (𝓝 c) →
      Tendsto (fun k ↦ K₀ (m k) x x / dimPoly n k) atTop (𝓝 (L * c ^ n)) := by
    intro m c hc hm
    have hmtop : Tendsto m atTop atTop := by
      rw [← tendsto_natCast_atTop_iff (R := ℝ)]
      refine (hm.pos_mul_atTop hc tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have : (k : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ this]
    refine ((h0.comp hmtop).mul (tendsto_dimPoly_div (n := n) hm)).congr fun k ↦ ?_
    have : (dimPoly n (m k) : ℝ) ≠ 0 := by exact_mod_cast (dimPoly_pos n (m k)).ne'
    simp only [Function.comp]
    rw [div_mul_div_cancel₀ this]
  have hfloor : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k : ℕ ↦ (⌊t * k⌋₊ : ℝ) / k) atTop (𝓝 t) :=
    fun t ht ↦ (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop
  have hup : ∀ t : ℝ, 0 < t → t < 4⁻¹ → ∀ b : ℝ, (1 + t) * (L * (1 + 2 * t) ^ n) < b →
      ∀ᶠ k in atTop, w * (K k x x / dimPoly n k) < b := by
    intro t ht _ b hb
    have hm : Tendsto (fun k : ℕ ↦ ((k + 2 * ⌊t * k⌋₊ : ℕ) : ℝ) / k) atTop (𝓝 (1 + 2 * t)) := by
      refine (((hfloor t ht.le).const_mul 2).const_add 1).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have : (k : ℝ) ≠ 0 := by positivity
      push_cast
      rw [add_div, div_self this, mul_div_assoc]
    have h := (hshift _ _ (by linarith) hm).const_mul (1 + t)
    obtain ⟨k₀, hk₀⟩ := exists_diag_le_mul_diag_zero hn ha hK hK₀ hx1 ht ht
    filter_upwards [h.eventually_lt_const hb, eventually_ge_atTop k₀] with k hk hk'
    refine lt_of_le_of_lt ?_ hk
    have h1 := (hk₀ k hk' x (mem_closedBall_zero_iff.2 le_rfl)).1
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
  have hlow : ∀ t : ℝ, 0 < t → t < 4⁻¹ → ∀ b : ℝ, b < L * (1 - 2 * t) ^ n / (1 + t) →
      ∀ᶠ k in atTop, b < w * (K k x x / dimPoly n k) := by
    intro t ht ht4 b hb
    have h2 : ∀ k : ℕ, 2 * ⌊t * k⌋₊ ≤ k := fun k ↦ by
      have := four_mul_floor_le ht.le ht4.le k
      omega
    have hm : Tendsto (fun k : ℕ ↦ ((k - 2 * ⌊t * k⌋₊ : ℕ) : ℝ) / k) atTop (𝓝 (1 - 2 * t)) := by
      refine (((hfloor t ht.le).const_mul 2).const_sub 1).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have : (k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub (h2 k)]
      push_cast
      rw [sub_div, div_self this, mul_div_assoc]
    have h := (hshift _ _ (by linarith) hm).div_const (1 + t)
    obtain ⟨k₀, hk₀⟩ := exists_diag_le_mul_diag_zero hn ha hK hK₀ hx1 ht ht
    filter_upwards [h.eventually_const_lt hb, eventually_ge_atTop k₀] with k hk hk'
    refine lt_of_lt_of_le hk ?_
    have h1 := (hk₀ k hk' x (mem_closedBall_zero_iff.2 le_rfl)).2
    rw [div_le_iff₀ (by linarith), ← mul_div_assoc, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [mul_comm _ (1 + t)]
    exact h1
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 4⁻¹ :=
    eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num)))
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hF : ContinuousAt (fun t : ℝ ↦ L * (1 - 2 * t) ^ n / (1 + t)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hF' := hF.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [mul_zero, sub_zero, one_pow, mul_one, add_zero, div_one] at hF'
    obtain ⟨t, ⟨ht, ht4⟩, htb⟩ := (hsmall.and (hF'.eventually_const_lt hb)).exists
    exact hlow t ht ht4 b htb
  · have hF : ContinuousAt (fun t : ℝ ↦ (1 + t) * (L * (1 + 2 * t) ^ n)) 0 := by fun_prop
    have hF' := hF.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [mul_zero, add_zero, one_pow, mul_one, one_mul] at hF'
    obtain ⟨t, ⟨ht, ht4⟩, htb⟩ := (hsmall.and (hF'.eventually_lt_const hb)).exists
    exact hup t ht ht4 b htb

private theorem continuous_diag_ball (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) (k : ℕ) : Continuous fun y : Rn n ↦ K k y y := by
  set g := zonalSum (ballParam n a) (fun _ ↦ 1) k
  have e : (fun y : Rn n ↦ K k y y) = fun y ↦ (ballMass n a)⁻¹ * zonalKer a g y y :=
    funext fun y ↦ (hK k).eq_zonalKer hn ha y y
  have h : Continuous fun y : Rn n ↦ zonalKer a g y y :=
    Continuous.comp (g := fun p : Rn n × Rn n ↦ zonalKer a g p.1 p.2)
      (f := fun y : Rn n ↦ (y, y)) (continuous_zonalKer a g) (by fun_prop)
  rw [e]
  exact continuous_const.mul h

/-- The Bergman measures of the ball converge to the equilibrium measure. -/
theorem bergmanConvergence_ball (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    BergmanConvergence (ballMeasure n a) K (ballEquilibrium n) := by
  intro f hf hfs
  have := (isAdmissible_ballMeasure hn (le_refl (0 : ℝ))).isFiniteMeasure
  obtain ⟨B, hB⟩ := hfs.exists_bound_of_continuous hf
  obtain ⟨C, hC, hCb⟩ := exists_diag_le_ball hn ha hK
  obtain ⟨D, hD, hDb⟩ := exists_dimPoly_bounds n
  set F : ℕ → Rn n → ℝ := fun k y ↦
    (dimPoly n k : ℝ)⁻¹ * ((1 - ‖y‖ ^ 2) ^ a * (f y * K k y y)) with hF
  have hFint : ∀ k, ∫ y, F k y ∂ballMeasure n 0 =
      (dimPoly n k : ℝ)⁻¹ * ∫ y, f y * K k y y ∂ballMeasure n a := by
    intro k
    rw [integral_ballMeasure_eq_integral_zero n a, ← integral_const_mul]
  have hlim : ∫ y, f y ∂ballEquilibrium n =
      ∫ y, (ballMass n 0)⁻¹ * f y ∂ballMeasure n 0 := by
    rw [ballEquilibrium, integral_smul_measure, integral_const_mul, ENNReal.toReal_inv,
      smul_eq_mul]
    rfl
  rw [hlim]
  refine Tendsto.congr hFint ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ D * C * B) ?_ ?_
    (integrable_const _) ?_
  · refine Eventually.of_forall fun k ↦ Continuous.aestronglyMeasurable ?_
    have hw : Continuous fun y : Rn n ↦ (1 - ‖y‖ ^ 2) ^ a :=
      (continuous_const.sub (continuous_norm.pow 2)).rpow_const fun _ ↦ Or.inr ha
    have hKc : Continuous fun y : Rn n ↦ K k y y := continuous_diag_ball hn ha hK k
    exact continuous_const.mul (hw.mul (hf.mul hKc))
  · filter_upwards [eventually_ge_atTop 1] with k hk
    filter_upwards [ae_mem_ball_ballMeasure n 0] with y hy
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have : (0 : ℝ) < dimPoly n k := by exact_mod_cast dimPoly_pos n k
    have hdinv : (dimPoly n k : ℝ)⁻¹ ≤ D * ((k : ℝ) ^ n)⁻¹ := by
      have h := inv_anti₀ (by positivity) (hDb k hk).1
      rwa [mul_inv, inv_inv] at h
    have hw0 : 0 ≤ (1 - ‖y‖ ^ 2) ^ a :=
      Real.rpow_nonneg (by nlinarith [norm_nonneg y]) _
    have hKy : 0 ≤ K k y y := (hK k).diag_nonneg y
    have h := (hCb k hk y (ball_subset_closedBall hy)).2 hy1
    have : 0 ≤ B := (norm_nonneg _).trans (hB y)
    have e : ‖F k y‖ = (dimPoly n k : ℝ)⁻¹ * ((1 - ‖y‖ ^ 2) ^ a * K k y y) * ‖f y‖ := by
      simp only [hF, norm_mul, norm_inv, Real.norm_of_nonneg hw0, Real.norm_of_nonneg hKy,
        RCLike.norm_natCast]
      ring
    rw [e]
    refine (mul_le_mul (mul_le_mul hdinv h (mul_nonneg hw0 hKy) (by positivity)) (hB y)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  · filter_upwards [ae_mem_ball_ballMeasure n 0] with y hy
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
    have h0 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have h := ((tendsto_diag_ball hn ha hK hy).const_mul ((1 - ‖y‖ ^ 2) ^ a)).mul_const (f y)
    have e : (1 - ‖y‖ ^ 2) ^ a * ((ballMass n 0)⁻¹ * (1 - ‖y‖ ^ 2) ^ (-a)) * f y =
        (ballMass n 0)⁻¹ * f y := by
      have := (Real.rpow_pos_of_pos h0 a).ne'
      rw [Real.rpow_neg h0.le]
      field_simp
    rw [e] at h
    refine h.congr fun k ↦ ?_
    simp only [hF]
    ring

end PolyInterp
