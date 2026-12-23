/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Kernel
public import PolyInterp.Localized.Basic
import PolyInterp.Ball.KernelBounds

/-!
# Volumes of the anisotropic balls and Lemma B

The estimate (3.8) of the paper (Dai and Xu, Lemma 11.3.6),
`μ_a(B(x, r)) ≃ rⁿ (√(1 - |x|²) + r)^{2a}`, and Lemma B (Petrushev and Xu). The volumes are deduced
from the estimates of the kernels. See `blueprint/C_ball.md`.

## Implementation notes

* The upper bound of the volume is proved first for all radii `r > 0` (the total mass is used for
  large `r`), so the dyadic shells of the tail estimate need no case distinction at `r = π`.
* Only finitely many shells meet the ball, since `ρ ≤ π`; the sum over the shells is finite.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ}

private lemma measurableSet_distBall_ball (x : Rn n) (r : ℝ) :
    MeasurableSet (distBall ballDist (closedBall 0 1) x r) :=
  measurableSet_closedBall.inter <| measurableSet_lt
    (continuous_ballDist.comp (Continuous.prodMk_right x)).measurable measurable_const

/-- The reciprocal of the size. -/
private lemma inv_ballSize (k : ℕ) (x : Rn n) :
    (ballSize n a k x)⁻¹ = (height x + 1 / k) ^ (2 * a) / (k : ℝ) ^ n := by
  rw [ballSize, inv_div]

/-- The upper bound of the volume of the balls of radius `ε / k`. -/
private lemma exists_measure_distBall_div_le (hn : 1 ≤ n) (ha : 0 ≤ a) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      (ballMeasure n a).real (distBall ballDist (closedBall 0 1) x (ε / k)) ≤
        C / ballSize n a k x := by
  have hμ := isAdmissible_ballMeasure hn ha
  have := hμ.isFiniteMeasure
  have hM := ballMass_pos hn ha
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨K, hK, -⟩ := hμ.exists_isPolyKernel
  obtain ⟨C₄, hC₄, hdiag⟩ := exists_diag_bounds_ball hn ha hK
  obtain ⟨C₆, ε, hC₆, hε, hε1, hnear⟩ := exists_locKernel_bounds_near (n := n) hn ha hφ
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (C₆ * 2 ^ (2 * a))⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ballMass n a ^ 2 * (C₄ * 2 ^ ((n : ℝ) + 2 * a)) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨A / c ^ 2, ε, by positivity, hε, hε1, fun k hk x hx ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hV := ballSize_pos a hk x
  set V := ballSize n a k x with hVdef
  set S := distBall ballDist (closedBall (0 : Rn n) 1) x (ε / k)
  set L : Rn n → ℝ := fun y ↦ locKernel a φ k x y
  have hLc : Continuous L := (continuous_locKernel a φ k).comp₂ continuous_const continuous_id
  have hLi : Integrable (fun y ↦ L y ^ 2) (ballMeasure n a) := hμ.integrable (hLc.pow 2)
  -- the kernel is large on the ball
  have hlow : ∀ y ∈ S, (c * V) ^ 2 ≤ L y ^ 2 := by
    intro y hy
    have hρ := (ballDist_mem_Icc x y).1
    have hkρ : (k : ℝ) * ballDist x y ≤ 1 := by
      have h := hy.2.le
      rw [le_div_iff₀ hk0, mul_comm] at h
      exact h.trans hε1
    have h1 := (hnear k hk x hx y hy.1 hy.2.le).1
    have h2 := ballSize_le_mul ha hk hy.1 hx
    rw [ballDist_comm] at h2
    have h3 : V ≤ ballSize n a k y * 2 ^ (2 * a) :=
      h2.trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
        (ballSize_pos a hk y).le
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ h1) 2
    rw [hc, mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_mul_le_iff₀ (by positivity), mul_comm]
    exact h3
  have h1 : (c * V) ^ 2 * (ballMeasure n a).real S ≤ ∫ y, L y ^ 2 ∂ballMeasure n a := by
    refine le_trans ?_ (setIntegral_le_integral (s := S) hLi (.of_forall fun y ↦ sq_nonneg _))
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hLi.integrableOn
      (measurableSet_distBall_ball x _) hlow
  have h2 : ∫ y, L y ^ 2 ∂ballMeasure n a ≤ A * V := by
    have h3 := (diag_le_integral_locKernel_sq_le_diag hn ha hφ hK k x).2
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at h3
    have h4 := (hdiag (2 * k) (by omega) x hx).2
    have h5 : ballSize n a (2 * k) x ≤ 2 ^ ((n : ℝ) + 2 * a) * V := by
      have hh := height_nonneg x
      rw [hVdef, ballSize_eq a hk, ballSize_eq a (by omega : 1 ≤ 2 * k), Nat.cast_mul,
        Nat.cast_ofNat, Real.mul_rpow (by norm_num) hk0.le, ← mul_div_assoc]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
      have := mul_nonneg hk0.le hh
      linarith
    refine h3.trans ?_
    rw [hA, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hC₄.le))
      (sq_nonneg _)
  rw [div_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hV
  linear_combination h1.trans h2

/-- The upper bound in (3.8), for all radii. -/
private lemma exists_measure_distBall_le (hn : 1 ≤ n) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedBall (0 : Rn n) 1, ∀ r : ℝ, 0 < r →
      (ballMeasure n a).real (distBall ballDist (closedBall 0 1) x r) ≤
        C * (r ^ n * (height x + r) ^ (2 * a)) := by
  have := (isAdmissible_ballMeasure hn ha).isFiniteMeasure
  have hM := ballMass_pos hn ha
  obtain ⟨C, ε, hC, hε, hε1, hsmall⟩ := exists_measure_distBall_div_le hn ha
  set A : ℝ := C * ((2 / ε) ^ n * (2 / ε) ^ (2 * a)) with hA
  set B : ℝ := ballMass n a / (ε ^ n * ε ^ (2 * a)) with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  refine ⟨A + B, by positivity, fun x hx r hr ↦ ?_⟩
  have hh := height_nonneg x
  have h0 : 0 ≤ r ^ n * (height x + r) ^ (2 * a) := by positivity
  rw [add_mul]
  rcases le_or_gt r ε with hrε | hrε
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hB0.le h0)
    set k := ⌊ε / r⌋₊ with hk
    have hk1 : 1 ≤ k := Nat.le_floor (by rwa [Nat.cast_one, one_le_div hr])
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hkr : (k : ℝ) ≤ ε / r := Nat.floor_le (by positivity)
    have hk2 : ε / r ≤ 2 * k := by
      have h1 := Nat.lt_floor_add_one (ε / r)
      rw [← hk] at h1
      have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    have hrk : r ≤ ε / k := by
      rw [le_div_iff₀ hk0, mul_comm]
      exact (le_div_iff₀ hr).1 hkr
    have hk3 : 1 / (k : ℝ) ≤ 2 / ε * r := by
      rw [div_le_iff₀ hr] at hk2
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hk0 hε]
      linear_combination hk2
    have h2ε : (1 : ℝ) ≤ 2 / ε := by
      rw [one_le_div hε]
      linarith
    have hsub : distBall ballDist (closedBall 0 1) x r ⊆
        distBall ballDist (closedBall 0 1) x (ε / k) := fun y hy ↦ ⟨hy.1, hy.2.trans_le hrk⟩
    refine (measureReal_mono hsub).trans ((hsmall k hk1 x hx).trans ?_)
    have h3 : height x + 1 / k ≤ 2 / ε * (height x + r) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hh h2ε) hk3
    have h4 : (ballSize n a k x)⁻¹ ≤
        (2 / ε) ^ n * (2 / ε) ^ (2 * a) * (r ^ n * (height x + r) ^ (2 * a)) := by
      have h5 := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 2 * a)
      rw [Real.mul_rpow (by positivity) (by positivity)] at h5
      have h6 := pow_le_pow_left₀ (by positivity) hk3 n
      rw [mul_pow, one_div, inv_pow] at h6
      rw [inv_ballSize, div_eq_mul_inv]
      refine (mul_le_mul h5 h6 (by positivity) (by positivity)).trans_eq ?_
      ring
    rw [hA, div_eq_mul_inv, mul_assoc C]
    exact mul_le_mul_of_nonneg_left h4 hC.le
  · refine le_add_of_nonneg_of_le (mul_nonneg hA0.le h0) ?_
    refine (measureReal_mono (subset_univ _)).trans ?_
    rw [← ballMass.eq_def, hB, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hM.le
    exact mul_le_mul (pow_le_pow_left₀ hε.le hrε.le n)
      (Real.rpow_le_rpow hε.le (by linarith) (by positivity)) (by positivity) (by positivity)

/-- `μ_a(B(x, t / k)) ≤ C t^{n + 2a} / V_k(x)` for `t ≥ 1`. -/
private lemma exists_measure_distBall_mul_le (hn : 1 ≤ n) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1, ∀ t : ℝ, 1 ≤ t →
      (ballMeasure n a).real (distBall ballDist (closedBall 0 1) x (t / k)) ≤
        C * t ^ ((n : ℝ) + 2 * a) / ballSize n a k x := by
  obtain ⟨C, hC, h⟩ := exists_measure_distBall_le hn ha
  refine ⟨C, hC, fun k hk x hx t ht ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ht0 : 0 < t := by linarith
  have hh := height_nonneg x
  refine (h x hx _ (div_pos ht0 hk0)).trans ?_
  rw [mul_div_assoc, div_eq_mul_inv (t ^ _), inv_ballSize,
    Real.rpow_add ht0, Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h1 : height x + t / k ≤ t * (height x + 1 / k) := by
    rw [mul_add, mul_one_div]
    exact add_le_add (le_mul_of_one_le_left hh ht) le_rfl
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 2 * a)
  rw [Real.mul_rpow ht0.le (by positivity)] at h2
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  rw [div_pow]
  ring

/-- The integral over the dyadic shells away from `x` of a function with decay. -/
private lemma exists_setIntegral_tail_le (hn : 1 ≤ n) (ha : 0 ≤ a) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1, ∀ R : ℝ, 1 ≤ R →
      ∀ f : Rn n → ℝ, Integrable f (ballMeasure n a) → ∀ B : ℝ, 0 ≤ B →
        (∀ y ∈ closedBall (0 : Rn n) 1,
          f y ≤ B / (1 + k * ballDist x y) ^ ((n : ℝ) + 2 * a + 1)) →
          ∫ y in (distBall ballDist (closedBall 0 1) x (R / k))ᶜ, f y ∂ballMeasure n a ≤
            D * B / (R * ballSize n a k x) := by
  have := (isAdmissible_ballMeasure hn ha).isFiniteMeasure
  obtain ⟨C, hC, hvol⟩ := exists_measure_distBall_mul_le hn ha
  set s : ℝ := (n : ℝ) + 2 * a
  have : 0 ≤ s := by positivity
  refine ⟨C * 2 ^ s * 2, by positivity, fun k hk x hx R hR f hf B hB hfB ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hR0 : 0 < R := by linarith
  have hV := ballSize_pos a hk x
  set S : ℕ → Set (Rn n) := fun j ↦
    distBall ballDist (closedBall 0 1) x (2 ^ (j + 1) * R / k)
  set w : ℕ → ℝ := fun j ↦ B / (2 ^ j * R) ^ (s + 1) with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j ↦ div_nonneg hB (Real.rpow_nonneg (by positivity) _)
  have hint : ∀ j, Integrable ((S j).indicator fun _ ↦ w j) (ballMeasure n a) := fun j ↦
    (integrable_const _).indicator (measurableSet_distBall_ball x _)
  -- the pointwise bound by the sum over the shells
  have hpt : ∀ᵐ y ∂ballMeasure n a,
      (distBall ballDist (closedBall 0 1) x (R / k))ᶜ.indicator f y ≤
        ∑ j ∈ Finset.range (4 * k), (S j).indicator (fun _ ↦ w j) y := by
    filter_upwards [ae_mem_ball_ballMeasure n a] with y hy
    have hy' := ball_subset_closedBall hy
    have hnn : ∀ j ∈ Finset.range (4 * k), 0 ≤ (S j).indicator (fun _ ↦ w j) y := fun j _ ↦
      indicator_nonneg (fun _ _ ↦ hw0 j) _
    refine indicator_apply_le' (fun hfar ↦ ?_) fun _ ↦ Finset.sum_nonneg hnn
    have hρ : R ≤ k * ballDist x y := by
      have h : R / k ≤ ballDist x y := not_lt.1 fun h ↦ hfar ⟨hy', h⟩
      rwa [div_le_iff₀ hk0, mul_comm] at h
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := k * ballDist x y / R) (y := (2 : ℝ))
      ((one_le_div hR0).2 hρ) one_lt_two
    rw [le_div_iff₀ hR0] at hj1
    rw [div_lt_iff₀ hR0] at hj2
    have hjk : j < 4 * k := by
      have h1 : (2 : ℝ) ^ j ≤ 4 * k := by
        have h2 := mul_le_mul_of_nonneg_left
          ((ballDist_mem_Icc x y).2.trans Real.pi_le_four) hk0.le
        have h3 := le_mul_of_one_le_right (pow_nonneg zero_le_two j : (0 : ℝ) ≤ 2 ^ j) hR
        linarith
      have h4 : 2 ^ j ≤ 4 * k := by exact_mod_cast h1
      exact Nat.lt_two_pow_self.trans_le h4
    have hmem : y ∈ S j := ⟨hy', by rwa [lt_div_iff₀ hk0, mul_comm]⟩
    refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_range.2 hjk))
    rw [indicator_of_mem hmem]
    refine (hfB y hy').trans (div_le_div_of_nonneg_left hB (by positivity)
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)))
  -- each shell
  have hterm : ∀ j, ∫ y, (S j).indicator (fun _ ↦ w j) y ∂ballMeasure n a ≤
      C * 2 ^ s * B / (R * ballSize n a k x) * (1 / 2) ^ j := by
    intro j
    rw [integral_indicator_const _ (measurableSet_distBall_ball x _), smul_eq_mul]
    have ht : (1 : ℝ) ≤ 2 ^ (j + 1) * R :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hR
    refine (mul_le_mul_of_nonneg_right (hvol k hk x hx _ ht) (hw0 j)).trans_eq ?_
    have hy0 : (0 : ℝ) < 2 ^ j * R := by positivity
    have e : (2 : ℝ) ^ (j + 1) * R = 2 * (2 ^ j * R) := by ring
    simp only [hw]
    rw [e, Real.mul_rpow zero_le_two hy0.le, Real.rpow_add_one hy0.ne', one_div, inv_pow]
    have := (Real.rpow_pos_of_pos hy0 s).ne'
    field_simp
  rw [← integral_indicator (measurableSet_distBall_ball x _).compl]
  refine (integral_mono_ae (hf.indicator (measurableSet_distBall_ball x _).compl)
    (integrable_finsetSum _ fun j _ ↦ hint j) hpt).trans ?_
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)).trans_eq ?_
  ring

/-- The lower bound of the volume of the balls of radius `R / k`, for some `R`. -/
private lemma exists_le_measure_distBall_div (hn : 1 ≤ n) (ha : 0 ≤ a) :
    ∃ c R : ℝ, 0 < c ∧ 1 ≤ R ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      c / ballSize n a k x ≤
        (ballMeasure n a).real (distBall ballDist (closedBall 0 1) x (R / k)) := by
  have hμ := isAdmissible_ballMeasure hn ha
  have := hμ.isFiniteMeasure
  have hM := ballMass_pos hn ha
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨K, hK, -⟩ := hμ.exists_isPolyKernel
  obtain ⟨C₄, hC₄, hdiag⟩ := exists_diag_bounds_ball hn ha hK
  obtain ⟨C₁, hC₁, hdecay⟩ :=
    exists_abs_locKernel_le (n := n) hn ha hφ (((n : ℝ) + 4 * a + 1) / 2)
  obtain ⟨D, hD, htail⟩ := exists_setIntegral_tail_le (n := n) hn ha
  set c₁ : ℝ := ballMass n a ^ 2 / C₄
  have hc₁ : 0 < c₁ := by positivity
  set R : ℝ := max 1 (2 * (D * C₁ ^ 2) / c₁)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  set E : ℝ := C₁ ^ 2 * (1 + R) ^ (2 * a) with hE
  have : 0 < E := by positivity
  refine ⟨c₁ / (2 * E), R, by positivity, hR1, fun k hk x hx ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hV := ballSize_pos a hk x
  set V := ballSize n a k x with hVdef
  set S := distBall ballDist (closedBall (0 : Rn n) 1) x (R / k) with hS
  set L : Rn n → ℝ := fun y ↦ locKernel a φ k x y
  have hLc : Continuous L := (continuous_locKernel a φ k).comp₂ continuous_const continuous_id
  have hLi : Integrable (fun y ↦ L y ^ 2) (ballMeasure n a) := hμ.integrable (hLc.pow 2)
  have hsq : ∀ y ∈ closedBall (0 : Rn n) 1, L y ^ 2 ≤
      C₁ ^ 2 * V * ballSize n a k y /
        (1 + k * ballDist x y) ^ ((n : ℝ) + 4 * a + 1) := by
    intro y hy
    have hVy := ballSize_pos a hk y
    have hρ := (ballDist_mem_Icc x y).1
    have hb : 0 < 1 + (k : ℝ) * ballDist x y := by positivity
    have h := pow_le_pow_left₀ (abs_nonneg _) (hdecay k hk x hx y hy) 2
    rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hV.le hVy.le),
      ← Real.rpow_mul_natCast hb.le, Nat.cast_ofNat,
      div_mul_cancel₀ _ (two_ne_zero' ℝ), ← mul_assoc] at h
    exact h
  have hfar : ∫ y in Sᶜ, L y ^ 2 ∂ballMeasure n a ≤ c₁ / 2 * V := by
    have h := htail k hk x hx R hR1 _ hLi (C₁ ^ 2 * V ^ 2) (by positivity) fun y hy ↦ by
      have hρ := (ballDist_mem_Icc x y).1
      have hb : 0 < 1 + (k : ℝ) * ballDist x y := by positivity
      refine (hsq y hy).trans ?_
      have h1 := ballSize_le_mul ha hk hx hy
      have e : (n : ℝ) + 4 * a + 1 = ((n : ℝ) + 2 * a + 1) + 2 * a := by ring
      rw [e, Real.rpow_add hb, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg C₁) hV.le)
      have h3 := mul_le_mul_of_nonneg_right h2
        (Real.rpow_nonneg hb.le ((n : ℝ) + 2 * a + 1))
      linear_combination h3
    refine h.trans ?_
    have h1 : D * C₁ ^ 2 / R ≤ c₁ / 2 := by
      have h2 : 2 * (D * C₁ ^ 2) / c₁ ≤ R := le_max_right _ _
      rw [div_le_iff₀ hc₁] at h2
      rw [div_le_iff₀ hR0]
      linear_combination (1 / 2) * h2
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h1 hV.le)
    rw [← hVdef]
    field_simp
  have htot : c₁ * V ≤ ∫ y, L y ^ 2 ∂ballMeasure n a := by
    have h1 := (diag_le_integral_locKernel_sq_le_diag hn ha hφ hK k x).1
    have h2 := ((hdiag k hk x hx).1).trans h1
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)] at h2
    refine le_of_eq_of_le ?_ h2
    rw [← hVdef]
    ring
  have hnear : ∫ y in S, L y ^ 2 ∂ballMeasure n a ≤ E * V ^ 2 * (ballMeasure n a).real S := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on hLi.integrableOn (integrableOn_const (measure_ne_top _ _))
      (measurableSet_distBall_ball x _) fun y hy ↦ ?_
    have hρ := (ballDist_mem_Icc x y).1
    have hkρ : (k : ℝ) * ballDist x y ≤ R := by
      have h := hy.2.le
      rwa [le_div_iff₀ hk0, mul_comm] at h
    have h1 : 1 ≤ (1 + (k : ℝ) * ballDist x y) ^ ((n : ℝ) + 4 * a + 1) :=
      Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    have h2 : ballSize n a k y ≤ V * (1 + R) ^ (2 * a) :=
      (ballSize_le_mul ha hk hx hy.1).trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) hV.le
    have hVy := ballSize_pos a hk y
    refine (hsq y hy.1).trans ((div_le_self (by positivity) h1).trans ?_)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [hE]; ring
  have hsplit := integral_add_compl (μ := ballMeasure n a)
    (measurableSet_distBall_ball x (R / k)) hLi
  rw [div_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hV
  rw [← hS] at hsplit
  linear_combination 2 * htot + 2 * hfar + 2 * hnear + 2 * hsplit.ge

/-- **The estimate (3.8)** for the measure of the anisotropic balls. -/
theorem exists_ballMeasure_distBall_bounds (hn : 1 ≤ n) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedBall (0 : Rn n) 1, ∀ r : ℝ, 0 < r → r ≤ Real.pi →
      C⁻¹ * (r ^ n * (height x + r) ^ (2 * a)) ≤
          (ballMeasure n a).real (distBall ballDist (closedBall 0 1) x r) ∧
        (ballMeasure n a).real (distBall ballDist (closedBall 0 1) x r) ≤
          C * (r ^ n * (height x + r) ^ (2 * a)) := by
  have := (isAdmissible_ballMeasure hn ha).isFiniteMeasure
  obtain ⟨C, hC, hup⟩ := exists_measure_distBall_le hn ha
  obtain ⟨c, R, hc, hR, hlow⟩ := exists_le_measure_distBall_div hn ha
  have hπ := Real.pi_pos
  set T : ℝ := R + Real.pi
  have hT0 : 0 < T := by positivity
  have hT1 : 1 ≤ T := by linarith
  set B : ℝ := T ^ n * T ^ (2 * a) / c with hB
  have hB0 : 0 < B := by positivity
  refine ⟨C + B, by positivity, fun x hx r hr hrπ ↦ ?_⟩
  have hh := height_nonneg x
  have h0 : 0 ≤ r ^ n * (height x + r) ^ (2 * a) := by positivity
  refine ⟨?_, (hup x hx r hr).trans (mul_le_mul_of_nonneg_right (by linarith) h0)⟩
  have hR0 : 0 < R := by linarith
  set k := ⌈R / r⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.2 (div_pos hR0 hr)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hRk : R / k ≤ r := by
    rw [div_le_iff₀ hk0, mul_comm]
    exact (div_le_iff₀ hr).1 (Nat.le_ceil _)
  have hsub : distBall ballDist (closedBall 0 1) x (R / k) ⊆
      distBall ballDist (closedBall 0 1) x r := fun y hy ↦ ⟨hy.1, hy.2.trans_le hRk⟩
  refine le_trans ?_ ((hlow k hk1 x hx).trans (measureReal_mono hsub))
  have hrk : r / T ≤ 1 / k := by
    rw [div_le_div_iff₀ hT0 hk0, one_mul]
    have h1 := Nat.ceil_lt_add_one (div_pos hR0 hr).le
    rw [← hk] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hr
    rw [mul_add, mul_one, mul_div_cancel₀ _ hr.ne'] at h2
    linarith
  have h1 : (height x + r) / T ≤ height x + 1 / k := by
    rw [add_div]
    exact add_le_add (div_le_self hh hT1) hrk
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 2 * a)
  rw [Real.div_rpow (by positivity) hT0.le] at h2
  have h3 := pow_le_pow_left₀ (by positivity) hrk n
  rw [div_pow, one_div, inv_pow] at h3
  have h4 : r ^ n * (height x + r) ^ (2 * a) / (T ^ n * T ^ (2 * a)) ≤
      (ballSize n a k x)⁻¹ := by
    rw [inv_ballSize, div_eq_mul_inv ((height x + 1 / k) ^ _), mul_comm ((height x + 1 / k) ^ _),
      ← div_mul_div_comm]
    exact mul_le_mul h3 h2 (by positivity) (by positivity)
  calc (C + B)⁻¹ * (r ^ n * (height x + r) ^ (2 * a))
      ≤ B⁻¹ * (r ^ n * (height x + r) ^ (2 * a)) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hB0 (by linarith)) h0
    _ = c * (r ^ n * (height x + r) ^ (2 * a) / (T ^ n * T ^ (2 * a))) := by
        rw [hB, inv_div]; ring
    _ ≤ c * (ballSize n a k x)⁻¹ := mul_le_mul_of_nonneg_left h4 hc.le
    _ = c / ballSize n a k x := (div_eq_mul_inv _ _).symm

/-- The unit ball with the measure `μ_a` is a localized space. -/
theorem isLocalized_ball (hn : 1 ≤ n) (ha : 0 ≤ a) :
    IsLocalized (closedBall 0 1) ballDist (ballMeasure n a) (ballSize n a) := by
  have := (isAdmissible_ballMeasure hn ha).isFiniteMeasure
  obtain ⟨C₁, hC₁, hup⟩ := exists_measure_distBall_mul_le (n := n) hn ha
  obtain ⟨C₂, hC₂, hvol⟩ := exists_ballMeasure_distBall_bounds (n := n) hn ha
  refine
    { measurableSet := measurableSet_closedBall
      measurable_dist := continuous_ballDist.measurable
      measurable_size := fun k ↦ by unfold ballSize height; fun_prop
      isFiniteMeasure := this
      dist_self := fun x hx ↦ ballDist_self hx
      dist_nonneg := fun x _ y _ ↦ (ballDist_mem_Icc x y).1
      dist_comm := fun x _ y _ ↦ ballDist_comm x y
      dist_triangle := fun x hx y hy z hz ↦ ballDist_triangle hx hy hz
      size_pos := fun k hk x _ ↦ ballSize_pos a hk x
      exists_size_le := ⟨1, 2 * a, one_pos, by positivity, fun k hk x hx y hy ↦ by
        rw [one_mul]; exact ballSize_le_mul ha hk hx hy⟩
      exists_measure_le := ⟨C₁, (n : ℝ) + 2 * a, hC₁, by positivity, fun k hk x hx R hR ↦ ?_⟩
      exists_le_measure := fun ε hε ↦ ?_ }
  · have h := hup k hk x hx R hR
    have hV := ballSize_pos a hk x
    have : 0 < R := by linarith
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 h
  set e : ℝ := min ε 1
  have he0 : 0 < e := lt_min hε one_pos
  refine ⟨C₂⁻¹ * (e ^ n * e ^ (2 * a)), by positivity, fun k hk x hx ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hh := height_nonneg x
  have hr : 0 < e / k := div_pos he0 hk0
  have hrπ : e / k ≤ Real.pi := by
    refine (div_le_self he0.le (by exact_mod_cast hk)).trans ?_
    linarith [min_le_right ε 1, Real.pi_gt_three]
  have h1 := (hvol x hx _ hr hrπ).1
  have hsub : distBall ballDist (closedBall 0 1) x (e / k) ⊆
      distBall ballDist (closedBall 0 1) x (ε / k) := fun y hy ↦
    ⟨hy.1, hy.2.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) hk0.le)⟩
  refine le_trans ?_ (measure_mono hsub)
  refine ENNReal.ofReal_le_of_le_toReal (le_trans ?_ h1)
  have h2 : e * (height x + 1 / k) ≤ height x + e / k := by
    rw [mul_add, mul_one_div]
    exact add_le_add (mul_le_of_le_one_left hh (min_le_right _ _)) le_rfl
  have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 2 * a)
  rw [Real.mul_rpow he0.le (by positivity)] at h3
  rw [div_eq_mul_inv, inv_ballSize, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hC₂.le)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (pow_nonneg hr.le n))
  rw [div_pow]
  ring

end PolyInterp
