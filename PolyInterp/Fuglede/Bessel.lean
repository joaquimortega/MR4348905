/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Zonal.MehlerHeine
public import PolyInterp.Ball.Average
public import TauCeti.Analysis.SpecialFunctions.Bessel.Basic

/-!
# The Fourier transform of the ball and the zeros of Bessel functions

`∫_𝔹 e^{i⟨x, ξ⟩} dx = (2π)^{n/2} J*_{n/2}(|ξ|)`, and an asymptotic property of the zeros of `J_ν`:
the distance between two large zeros `r < r'` is close to a multiple of `π`, with an error
`O((r' - r) / r²)`. See `blueprint/H_orthogonal.md`.

## Implementation notes

* The equation `f'' = -(1 - (ν² - 1/4) / r²) f` is obtained from the derivative `-r J*_{ν+1}` of
  `J*_ν` and the contiguous relation of `J*` (both from the entire function `besselJEntire` of
  Tau Ceti), not from `besselJ_ode`. It holds for every `ν`: the hypothesis `0 ≤ ν` of
  `exists_hasDerivAt_sqrt_mul_bessel` is not used.
* The Grönwall inequality for `F` is proved in both directions by the monotonicity of
  `‖F r‖² exp (±2K / r)`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ}

/-- `J*_ν` is the real part of the entire function `E_ν` at `r²`. -/
private lemma besselStar_eq_re_entire (ν r : ℝ) :
    besselStar ν r = (Complex.besselJEntire ν ((r : ℂ) ^ 2)).re := by
  have h2 : (2 : ℂ) ^ (ν : ℂ) = ((2 ^ ν : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num)]; norm_num
  rw [Complex.besselJEntire_def, besselStar,
    show -(r : ℂ) ^ 2 / 4 = -((r : ℂ) / 2) ^ 2 by ring, h2,
    Complex.div_ofReal_re, Real.rpow_neg (by norm_num)]
  ring

/-- The derivative of `J*_ν` is `-r J*_{ν+1}`. -/
private lemma hasDerivAt_besselStar (ν r : ℝ) :
    HasDerivAt (besselStar ν) (-r * besselStar (ν + 1) r) r := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.besselJEntire ν (z ^ 2))
      (-Complex.besselJEntire (ν + 1) ((r : ℂ) ^ 2) / 2 * (2 * (r : ℂ))) (r : ℂ) := by
    have h := (Complex.hasDerivAt_besselJEntire ν ((r : ℂ) ^ 2)).comp (r : ℂ)
      (hasDerivAt_pow 2 (r : ℂ))
    simpa [Function.comp_def] using h
  have h2 := h1.real_of_complex
  have e : (fun x : ℝ ↦ (Complex.besselJEntire ν ((x : ℂ) ^ 2)).re) = besselStar ν :=
    funext fun x ↦ (besselStar_eq_re_entire ν x).symm
  rw [e] at h2
  refine h2.congr_deriv ?_
  rw [besselStar_eq_re_entire (ν + 1), Complex.ofReal_add, Complex.ofReal_one,
    show -Complex.besselJEntire (ν + 1) ((r : ℂ) ^ 2) / 2 * (2 * (r : ℂ)) =
      ((-r : ℝ) : ℂ) * Complex.besselJEntire (ν + 1) ((r : ℂ) ^ 2) by push_cast; ring,
    Complex.re_ofReal_mul]

/-- The contiguous relation of `J*`. -/
private lemma besselStar_contiguous (ν r : ℝ) :
    besselStar ν r = 2 * (ν + 1) * besselStar (ν + 1) r - r ^ 2 * besselStar (ν + 2) r := by
  have h := congrArg Complex.re (Complex.besselJEntire_eq_mul_sub_mul ν ((r : ℂ) ^ 2))
  rw [besselStar_eq_re_entire, besselStar_eq_re_entire, besselStar_eq_re_entire, h]
  rw [show 2 * ((ν : ℂ) + 1) = ((2 * (ν + 1) : ℝ) : ℂ) by push_cast; ring,
    show (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 2 = ((ν + 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- The even moments of the weight `(1 - t²)^α`. -/
private lemma integral_pow_two_mul_jacobiMeasure {α : ℝ} (hα : -1 < α) (i : ℕ) :
    ∫ t, t ^ (2 * i) ∂Polynomial.jacobiMeasure α α =
      (Polynomial.jacobiMeasure α α).real univ *
        ((ascPochhammer ℝ i).eval (1 / 2) / (ascPochhammer ℝ i).eval (α + 3 / 2)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    set w : ℝ → ℝ := fun x ↦ (1 - x) ^ α * (1 + x) ^ α with hw
    have hint : ∀ m : ℕ, IntervalIntegrable (fun x ↦ w x * x ^ m) volume (-1) 1 := by
      intro m
      have h := Polynomial.integrable_eval_jacobiMeasure hα hα (Polynomial.X ^ m)
      rw [Polynomial.integrable_jacobiMeasure_iff] at h
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      simpa [hw] using h
    have hM : ∀ m : ℕ, ∫ t, t ^ m ∂Polynomial.jacobiMeasure α α =
        ∫ x in (-1 : ℝ)..1, w x * x ^ m := by
      intro m
      rw [Polynomial.integral_jacobiMeasure, intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo]
      rfl
    have key : (2 * (i : ℝ) + 1) * (∫ x in (-1 : ℝ)..1, w x * x ^ (2 * i)) =
        (2 * i + 2 * α + 3) * ∫ x in (-1 : ℝ)..1, w x * x ^ (2 * i + 2) := by
      have hα1 : 0 < α + 1 := by linarith
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := -1) (b := 1)
        (f := fun x ↦ x ^ (2 * i + 1) * ((1 - x) ^ (α + 1) * (1 + x) ^ (α + 1)))
        (f' := fun x ↦ (2 * (i : ℝ) + 1) * (w x * x ^ (2 * i)) -
          (2 * i + 2 * α + 3) * (w x * x ^ (2 * i + 2))) (by norm_num) ?_ (fun x hx ↦ ?_)
        (((hint _).const_mul _).sub ((hint _).const_mul _))
      · rw [intervalIntegral.integral_sub ((hint _).const_mul _) ((hint _).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
        norm_num [Real.zero_rpow hα1.ne'] at h
        linarith
      · refine Continuous.continuousOn ?_
        refine (continuous_pow _).mul (Continuous.mul ?_ ?_)
        · exact (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα1.le
        · exact (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hα1.le
      · have h1 : (0 : ℝ) < 1 - x := by linarith [hx.2]
        have h2 : (0 : ℝ) < 1 + x := by linarith [hx.1]
        have d1 := ((hasDerivAt_id x).const_sub 1).rpow_const (p := α + 1) (Or.inl h1.ne')
        have d2 := ((hasDerivAt_id x).const_add 1).rpow_const (p := α + 1) (Or.inl h2.ne')
        refine ((hasDerivAt_pow (2 * i + 1) x).mul (d1.mul d2)).congr_deriv ?_
        simp only [id_eq, hw, Pi.mul_apply, add_sub_cancel_right, Nat.add_sub_cancel]
        rw [Real.rpow_add h1, Real.rpow_add h2, Real.rpow_one, Real.rpow_one]
        push_cast
        ring
    have h3 : (0 : ℝ) < α + 3 / 2 := by linarith
    have h4 := (ascPochhammer_pos i (α + 3 / 2) h3).ne'
    have h5 : (α + 3 / 2 + i) ≠ 0 := by positivity
    have h6 : (2 * (i : ℝ) + 2 * α + 3) ≠ 0 := by
      have : (0 : ℝ) ≤ i := i.cast_nonneg
      linarith
    rw [hM, show 2 * (i + 1) = 2 * i + 2 by ring]
    rw [hM] at ih
    have h7 : ∫ x in (-1 : ℝ)..1, w x * x ^ (2 * i + 2) =
        (2 * (i : ℝ) + 1) / (2 * i + 2 * α + 3) * ∫ x in (-1 : ℝ)..1, w x * x ^ (2 * i) := by
      rw [div_mul_eq_mul_div, eq_div_iff h6, mul_comm]
      exact key.symm
    rw [h7, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    field_simp
    ring

/-- The even moments of a linear function on the unit ball. -/
private lemma integral_inner_pow_ball (hn : 1 ≤ n) {u : Rn n} (hu : ‖u‖ = 1) (i : ℕ) :
    ∫ x in closedBall (0 : Rn n) 1, ⟪u, x⟫ ^ (2 * i) =
      volume.real (closedBall (0 : Rn n) 1) *
        ((ascPochhammer ℝ i).eval (1 / 2) / (ascPochhammer ℝ i).eval ((n : ℝ) / 2 + 1)) := by
  have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hun : u ∈ closedBall (0 : Rn n) 1 := by simp [hu]
  obtain ⟨Q, hQd, hQ1, hQ⟩ := exists_integral_mul_zonalKer hn ha (k := 0) (q := fun _ ↦ 1)
    (const_mem_polySpace 1 0) hun
  have hQ' : Q = 1 := by
    have h := Polynomial.eq_C_of_natDegree_le_zero hQd
    rw [h, Polynomial.eval_C] at hQ1
    rw [h, hQ1, map_one]
  have hμ : ballMeasure n (1 / 2) = volume.restrict (closedBall 0 1) := by
    simp [ballMeasure]
  have hker : ∫ y, zonalKer (1 / 2) (Polynomial.X ^ (2 * i)) u y * 1 ∂ballMeasure n (1 / 2) =
      ∫ x in closedBall (0 : Rn n) 1, ⟪u, x⟫ ^ (2 * i) := by
    rw [hμ]
    refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
    have := isProbabilityMeasure_latMeasure ha
    have h0 : height u = 0 := by simp [height, hu]
    simp only [zonalKer_eq_zonalAvg ha _ hun hy, zonalAvg, h0, zero_mul, mul_zero, add_zero,
      Polynomial.eval_pow, Polynomial.eval_X, mul_one, integral_const, probReal_univ, one_smul]
  have hα : ballParam n (1 / 2) = ((n : ℝ) - 1) / 2 := by rw [ballParam]; ring
  have hα1 : (-1 : ℝ) < ((n : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmass : ballMass n (1 / 2) = volume.real (closedBall (0 : Rn n) 1) := by
    rw [ballMass, hμ, measureReal_restrict_apply_univ]
  have h := hQ (Polynomial.X ^ (2 * i))
  rw [hker, hQ', hmass, hα] at h
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, mul_one] at h
  have hJ : (Polynomial.jacobiMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)).real univ ≠ 0 := by
    have := Polynomial.isFiniteMeasure_jacobiMeasure_iff.2 ⟨hα1, hα1⟩
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    refine ⟨fun h0 ↦ ?_, measure_ne_top _ _⟩
    rw [Polynomial.jacobiMeasure_univ hα1 hα1, ENNReal.ofReal_eq_zero] at h0
    have := ProbabilityTheory.beta_pos (show 0 < ((n : ℝ) - 1) / 2 + 1 by linarith)
      (show 0 < ((n : ℝ) - 1) / 2 + 1 by linarith)
    exact h0.not_gt (by positivity)
  have hV : volume.real (closedBall (0 : Rn n) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne).ne'
  rw [integral_pow_two_mul_jacobiMeasure hα1, inv_mul_cancel_left₀ hJ,
    show ((n : ℝ) - 1) / 2 + 3 / 2 = (n : ℝ) / 2 + 1 by ring, inv_mul_eq_iff_eq_mul₀ hV] at h
  exact h

/-- The odd moments of a linear function on the unit ball vanish. -/
private lemma integral_inner_pow_ball_odd (ξ : Rn n) {m : ℕ} (hm : Odd m) :
    ∫ x in closedBall (0 : Rn n) 1, ⟪x, ξ⟫ ^ m = 0 := by
  set f : Rn n → ℝ := (closedBall (0 : Rn n) 1).indicator fun x ↦ ⟪x, ξ⟫ ^ m with hf
  have hodd : ∀ x, f (-x) = -f x := by
    intro x
    have h : -x ∈ closedBall (0 : Rn n) 1 ↔ x ∈ closedBall (0 : Rn n) 1 := by simp
    by_cases hx : x ∈ closedBall (0 : Rn n) 1
    · rw [hf, indicator_of_mem (h.2 hx), indicator_of_mem hx, inner_neg_left, hm.neg_pow]
    · rw [hf, indicator_of_notMem (mt h.1 hx), indicator_of_notMem hx, neg_zero]
  have h := integral_neg_eq_self f volume
  simp only [hodd, integral_neg] at h
  rw [← integral_indicator measurableSet_closedBall, ← hf]
  linarith

/-- `(2i)! = 4ⁱ i! (1/2)_i`. -/
private lemma factorial_two_mul_eq (i : ℕ) :
    ((2 * i).factorial : ℝ) = 4 ^ i * i.factorial * (ascPochhammer ℝ i).eval (1 / 2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ i, ascPochhammer_succ_eval]
    push_cast
    rw [ih]
    ring

/-- The Fourier transform of the characteristic function of the unit ball. -/
theorem integral_exp_inner_ball (hn : 1 ≤ n) (ξ : Rn n) :
    ∫ x in closedBall (0 : Rn n) 1, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℝ)) =
      ((2 * Real.pi) ^ ((n : ℝ) / 2) * besselStar (n / 2) ‖ξ‖ : ℝ) := by
  obtain ⟨u, hu, hξ⟩ : ∃ u : Rn n, ‖u‖ = 1 ∧ ξ = ‖ξ‖ • u := by
    by_cases h : ξ = 0
    · exact ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp, by simp [h]⟩
    · exact ⟨‖ξ‖⁻¹ • ξ, norm_smul_inv_norm h,
        (smul_inv_smul₀ (norm_ne_zero_iff.2 h) ξ).symm⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ‖ξ‖ := ⟨_, rfl⟩
  rw [← hρ] at hξ ⊢
  set B := closedBall (0 : Rn n) 1 with hB
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  -- the series of the exponential
  have hsum : HasSum (fun m : ℕ ↦ ∫ x in B, (Complex.I * (⟪x, ξ⟫ : ℝ)) ^ m / m.factorial)
      (∫ x in B, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℝ))) := by
    refine hasSum_integral_of_dominated_convergence (fun m _ ↦ ρ ^ m / m.factorial)
      (fun m ↦ (by fun_prop : Continuous _).aestronglyMeasurable) (fun m ↦ ?_)
      (ae_of_all _ fun _ ↦ Real.summable_pow_div_factorial ρ) (integrable_const _)
      (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      rw [mem_closedBall_zero_iff] at hx
      rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        RCLike.norm_natCast]
      gcongr
      refine (norm_inner_le_norm _ _).trans ?_
      rw [← hρ]
      exact mul_le_of_le_one_left (hρ ▸ norm_nonneg ξ) hx
    · rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
  have hterm : ∀ m : ℕ, ∫ x in B, (Complex.I * (⟪x, ξ⟫ : ℝ)) ^ m / m.factorial =
      Complex.I ^ m / m.factorial * ((∫ x in B, ⟪x, ξ⟫ ^ m : ℝ) : ℂ) := by
    intro m
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    push_cast
    ring
  simp only [hterm] at hsum
  have heven : HasSum (fun i : ℕ ↦ Complex.I ^ (2 * i) / (2 * i).factorial *
      ((∫ x in B, ⟪x, ξ⟫ ^ (2 * i) : ℝ) : ℂ))
      (∫ x in B, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℝ))) := by
    refine ((mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff fun m hm ↦ ?_).2 hsum
    have hodd : Odd m := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨k, rfl⟩
      exact hm ⟨k, two_mul k⟩
    rw [hB, integral_inner_pow_ball_odd ξ hodd, Complex.ofReal_zero, mul_zero]
  refine heven.unique ?_
  refine (Complex.hasSum_ofReal.2 ((hasSum_besselStar (n / 2) ρ).mul_left
    ((2 * Real.pi) ^ ((n : ℝ) / 2)))).congr_fun fun i ↦ ?_
  have hmom : ∫ x in B, ⟪x, ξ⟫ ^ (2 * i) = ρ ^ (2 * i) * (volume.real B *
      ((ascPochhammer ℝ i).eval (1 / 2) / (ascPochhammer ℝ i).eval ((n : ℝ) / 2 + 1))) := by
    rw [hB, ← integral_inner_pow_ball hn hu i, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    conv_lhs => rw [hξ]
    rw [real_inner_smul_right, mul_pow, real_inner_comm]
  have hn2 : (0 : ℝ) < (n : ℝ) / 2 + 1 := by positivity
  have hV : volume.real B = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos hn2
    rw [hB, measureReal_def, EuclideanSpace.volume_closedBall, Fintype.card_fin,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, one_div_mul_eq_div]
  have hI : Complex.I ^ (2 * i) = (((-1) ^ i : ℝ) : ℂ) := by
    rw [pow_mul, Complex.I_sq]; push_cast; ring
  have key : (-1) ^ i / ((2 * i).factorial : ℝ) * ∫ x in B, ⟪x, ξ⟫ ^ (2 * i) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) * ((-1) ^ i * (ρ / 2) ^ (2 * i) /
        (2 ^ ((n : ℝ) / 2) * (i.factorial * Real.Gamma (i + (n : ℝ) / 2 + 1)))) := by
    have hΓ : Real.Gamma (i + (n : ℝ) / 2 + 1) =
        Real.Gamma ((n : ℝ) / 2 + 1) * (ascPochhammer ℝ i).eval ((n : ℝ) / 2 + 1) := by
      rw [gamma_mul_ascPochhammer_eval hn2]; congr 1; ring
    have : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos hn2).ne'
    have : (ascPochhammer ℝ i).eval ((n : ℝ) / 2 + 1) ≠ 0 := (ascPochhammer_pos i _ hn2).ne'
    have h3 := (ascPochhammer_pos i (1 / 2 : ℝ) (by norm_num)).ne'
    have h4 : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [hmom, hV, hΓ, factorial_two_mul_eq, Real.mul_rpow zero_le_two Real.pi_pos.le, div_pow,
      pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num]
    field_simp
  rw [hI, ← key]
  push_cast
  ring

/-- The function `√r J_ν(r)` satisfies `f'' = -(1 - (ν² - 1/4) / r²) f`. -/
theorem exists_hasDerivAt_sqrt_mul_bessel {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ f' : ℝ → ℝ, ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s ↦ √s * (s ^ ν * besselStar ν s)) (f' r) r ∧
        HasDerivAt f' (-(1 - (ν ^ 2 - 1 / 4) / r ^ 2) * (√r * (r ^ ν * besselStar ν r))) r := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ν + 1 / 2 := ⟨_, rfl⟩
  have hfe : ∀ s : ℝ, 0 < s → √s * (s ^ ν * besselStar ν s) = s ^ p * besselStar ν s := by
    intro s hs
    rw [hp, Real.rpow_add hs, Real.sqrt_eq_rpow]; ring
  refine ⟨fun r ↦ p * r ^ (p - 1) * besselStar ν r + r ^ p * (-r * besselStar (ν + 1) r),
    fun r hr ↦ ?_⟩
  have hr0 : r ≠ 0 := hr.ne'
  have hg := hasDerivAt_besselStar ν r
  have hg1 := hasDerivAt_besselStar (ν + 1) r
  rw [show ν + 1 + 1 = ν + 2 by ring] at hg1
  have hpow : ∀ q : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ q) (q * r ^ (q - 1)) r := fun q ↦
    Real.hasDerivAt_rpow_const (Or.inl hr0)
  refine ⟨?_, ?_⟩
  · refine ((hpow p).mul hg).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hfe s hs
  · have h := (((hpow (p - 1)).const_mul p).mul hg).add ((hpow p).mul ((hasDerivAt_neg r).mul hg1))
    refine h.congr_deriv ?_
    have e1 : r ^ p = r ^ (p - 1 - 1) * r ^ 2 := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; congr 1; push_cast; ring
    have e2 : r ^ (p - 1) = r ^ (p - 1 - 1) * r := by
      conv_rhs => arg 2; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr]; congr 1; ring
    have hq : ν ^ 2 - 1 / 4 = p * (p - 1) := by rw [hp]; ring
    have hν : ν = p - 1 / 2 := by rw [hp]; ring
    have hc := besselStar_contiguous ν r
    rw [hfe r hr, hq, Pi.mul_apply, e1, e2]
    rw [hc, hν]
    field_simp
    ring

/-- The data of the analysis of `f = √r J_ν(r)`: with `F = e^{-ir} (f' + i f)` one has
`F' = e^{-ir} q f` and `|F'| ≤ K r⁻² |F|`. -/
private lemma exists_besselWave {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ (f f' : ℝ → ℝ) (F : ℝ → ℂ) (K : ℝ), 0 < K ∧
      (∀ r : ℝ, 0 < r → f r = √r * (r ^ ν * besselStar ν r)) ∧
      (∀ r : ℝ, F r = Complex.exp (-(r : ℂ) * Complex.I) * ((f' r : ℂ) + (f r : ℂ) * Complex.I)) ∧
      (∀ r : ℝ, 0 < r → HasDerivAt f (f' r) r ∧
        HasDerivAt f' (-(1 - (ν ^ 2 - 1 / 4) / r ^ 2) * f r) r) ∧
      (∀ r : ℝ, 0 < r → HasDerivAt F (Complex.exp (-(r : ℂ) * Complex.I) *
        (((ν ^ 2 - 1 / 4) / r ^ 2 * f r : ℝ) : ℂ)) r) ∧
      (∀ r : ℝ, 0 < r → ‖Complex.exp (-(r : ℂ) * Complex.I) *
        (((ν ^ 2 - 1 / 4) / r ^ 2 * f r : ℝ) : ℂ)‖ ≤ K / r ^ 2 * ‖F r‖) := by
  obtain ⟨f', hf'⟩ := exists_hasDerivAt_sqrt_mul_bessel hν
  have hunit : ∀ r : ℝ, ‖Complex.exp (-(r : ℂ) * Complex.I)‖ = 1 := fun r ↦ by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  refine ⟨fun r ↦ √r * (r ^ ν * besselStar ν r), f', fun r ↦ Complex.exp (-(r : ℂ) * Complex.I) *
      ((f' r : ℂ) + ((√r * (r ^ ν * besselStar ν r) : ℝ) : ℂ) * Complex.I),
    |ν ^ 2 - 1 / 4| + 1, by positivity, fun _ _ ↦ rfl, fun _ ↦ rfl, hf', fun r hr ↦ ?_,
    fun r hr ↦ ?_⟩
  · have he : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.I))
        (Complex.exp (-(r : ℂ) * Complex.I) * (-1 * Complex.I)) r := by
      have h : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * Complex.I) (-1 * Complex.I) r :=
        ((hasDerivAt_id r).ofReal_comp.neg).mul_const Complex.I
      exact h.cexp
    have h2 := (hf' r hr).2.ofReal_comp.add ((hf' r hr).1.ofReal_comp.mul_const Complex.I)
    refine (he.mul h2).congr_deriv ?_
    simp only [Pi.add_apply]
    push_cast
    linear_combination (-(Complex.exp (-(r : ℂ) * Complex.I)) * (√r : ℂ) *
      ((r ^ ν : ℝ) : ℂ) * (besselStar ν r : ℂ)) * Complex.I_sq
  · have hf : |√r * (r ^ ν * besselStar ν r)| ≤
        ‖(f' r : ℂ) + ((√r * (r ^ ν * besselStar ν r) : ℝ) : ℂ) * Complex.I‖ := by
      refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
      simp
    rw [norm_mul, norm_mul, hunit, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2)]
    gcongr
    linarith

/-- The two sided Grönwall inequality for `‖F'‖ ≤ K r⁻² ‖F‖`. -/
private lemma norm_le_mul_exp_of_deriv_le {F F' : ℝ → ℂ} {K a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hF : ∀ r, 0 < r → HasDerivAt F (F' r) r)
    (hF' : ∀ r, 0 < r → ‖F' r‖ ≤ K / r ^ 2 * ‖F r‖) :
    ‖F b‖ ≤ ‖F a‖ * Real.exp (K / a - K / b) ∧
      ‖F a‖ ≤ ‖F b‖ * Real.exp (K / a - K / b) := by
  have key : ∀ (σ : ℝ), σ ^ 2 = 1 → ∀ r, 0 < r →
      ∃ d : ℝ, HasDerivAt (fun s ↦ σ * (‖F s‖ ^ 2 * Real.exp (σ * (2 * K / s)))) d r ∧
        d ≤ 0 := by
    intro σ hσ r hr
    have h1 := (hF r hr).norm_sq
    have h2 : HasDerivAt (fun s : ℝ ↦ σ * (2 * K / s)) (σ * (-(2 * K) / r ^ 2)) r := by
      have := ((hasDerivAt_inv hr.ne').const_mul (2 * K)).const_mul σ
      simp only [← div_eq_mul_inv] at this
      exact this.congr_deriv (by ring)
    refine ⟨_, (h1.mul h2.exp).const_mul σ, ?_⟩
    have h3 : |inner ℝ (F r) (F' r)| ≤ K / r ^ 2 * ‖F r‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hF' r hr) (norm_nonneg _)).trans (le_of_eq (by ring))
    have h4 : σ * inner ℝ (F r) (F' r) ≤ K / r ^ 2 * ‖F r‖ ^ 2 := by
      refine (le_abs_self _).trans ?_
      have : |σ| = 1 := by
        have h := sq_abs σ
        rw [hσ] at h
        nlinarith [abs_nonneg σ]
      rwa [abs_mul, this, one_mul]
    have h5 : σ * (2 * inner ℝ (F r) (F' r) * Real.exp (σ * (2 * K / r)) +
          ‖F r‖ ^ 2 * (Real.exp (σ * (2 * K / r)) * (σ * (-(2 * K) / r ^ 2)))) =
        2 * Real.exp (σ * (2 * K / r)) *
          (σ * inner ℝ (F r) (F' r) - σ ^ 2 * (K / r ^ 2 * ‖F r‖ ^ 2)) := by ring
    rw [h5, hσ, one_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have anti : ∀ (σ : ℝ), σ ^ 2 = 1 →
      σ * (‖F b‖ ^ 2 * Real.exp (σ * (2 * K / b))) ≤
        σ * (‖F a‖ ^ 2 * Real.exp (σ * (2 * K / a))) := by
    intro σ hσ
    have hpos : ∀ r ∈ Icc a b, 0 < r := fun r hr ↦ ha.trans_le hr.1
    choose! d hd hd0 using key σ hσ
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc a b)
      (fun r hr ↦ (hd r (hpos r hr)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (hpos r (interior_subset hr))).hasDerivWithinAt)
      (fun r hr ↦ hd0 r (hpos r (interior_subset hr)))
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hsq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x ^ 2 * Real.exp (-(2 * K / a)) ≤ y ^ 2 * Real.exp (-(2 * K / b)) →
      x ≤ y * Real.exp (K / a - K / b) := by
    intro x y _ hy h
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have e : (y * Real.exp (K / a - K / b)) ^ 2 =
        y ^ 2 * Real.exp (-(2 * K / b)) * Real.exp (2 * K / a) := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    have e' : x ^ 2 = x ^ 2 * Real.exp (-(2 * K / a)) * Real.exp (2 * K / a) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [e, e']
    gcongr
  have h1 := anti 1 (by norm_num)
  have h2 := anti (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, neg_le_neg_iff] at h1 h2
  refine ⟨?_, hsq _ _ (norm_nonneg _) (norm_nonneg _) h2⟩
  have e : ∀ x y : ℝ, x ^ 2 * Real.exp (2 * K / b) ≤ y ^ 2 * Real.exp (2 * K / a) → 0 ≤ x →
      0 ≤ y → x ≤ y * Real.exp (K / a - K / b) := by
    intro x y h _ hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have e1 : (y * Real.exp (K / a - K / b)) ^ 2 =
        y ^ 2 * Real.exp (2 * K / a) * Real.exp (-(2 * K / b)) := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    have e2 : x ^ 2 = x ^ 2 * Real.exp (2 * K / b) * Real.exp (-(2 * K / b)) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [e1, e2]
    gcongr
  exact e _ _ h1 (norm_nonneg _) (norm_nonneg _)

/-- At a zero `r > 0` of `J_ν` the derivative of `√r J_ν(r)` does not vanish. -/
private lemma norm_besselWave_ne_zero {ν : ℝ} (hν : 0 ≤ ν) {f : ℝ → ℝ} {F F' : ℝ → ℂ} {K r : ℝ}
    (hr : 0 < r) (hf : ∀ s, 0 < s → f s = √s * (s ^ ν * besselStar ν s))
    (hfF : ∀ s, |f s| ≤ ‖F s‖) (hF : ∀ s, 0 < s → HasDerivAt F (F' s) s)
    (hF' : ∀ s, 0 < s → ‖F' s‖ ≤ K / s ^ 2 * ‖F s‖) : ‖F r‖ ≠ 0 := by
  intro h0
  have hz : ∀ s, 0 < s → besselStar ν s = 0 := by
    intro s hs
    have hFs : ‖F s‖ ≤ 0 := by
      rcases le_total r s with h | h
      · have := (norm_le_mul_exp_of_deriv_le hr h hF hF').1
        rwa [h0, zero_mul] at this
      · have := (norm_le_mul_exp_of_deriv_le hs h hF hF').2
        rwa [h0, zero_mul] at this
    have hfs : f s = 0 := abs_nonpos_iff.1 ((hfF s).trans hFs)
    rw [hf s hs] at hfs
    have h1 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    have h2 : s ^ ν ≠ 0 := (Real.rpow_pos_of_pos hs ν).ne'
    simpa [h1, h2] using hfs
  have h1 : Tendsto (besselStar ν) (𝓝[>] 0) (𝓝 (besselStar ν 0)) :=
    ((continuous_besselStar ν).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (besselStar ν) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hz s hs).symm
  exact (besselStar_zero_pos hν).ne' (tendsto_nhds_unique h1 h2)

/-- The estimates of `F` between a large zero `r` and a point `s ≥ r`. -/
private lemma norm_besselWave_sub_le {F F' : ℝ → ℂ} {K r s : ℝ} (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hrs : r ≤ s) (hF : ∀ t, 0 < t → HasDerivAt F (F' t) t)
    (hF' : ∀ t, 0 < t → ‖F' t‖ ≤ K / t ^ 2 * ‖F t‖) :
    ‖F s - F r‖ ≤ K * Real.exp K * ‖F r‖ * (s - r) / r ^ 2 := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hb : ∀ t ∈ Icc r s, ‖F' t‖ ≤ K * Real.exp K * ‖F r‖ / r ^ 2 := by
    intro t ht
    have ht0 : 0 < t := hr0.trans_le ht.1
    have h1 : ‖F t‖ ≤ ‖F r‖ * Real.exp K := by
      refine (norm_le_mul_exp_of_deriv_le hr0 ht.1 hF hF').1.trans ?_
      gcongr
      have h2 : K / r ≤ K := div_le_self hK hr
      have h3 : 0 ≤ K / t := div_nonneg hK ht0.le
      linarith
    refine (hF' t ht0).trans ?_
    have h4 : K / t ^ 2 ≤ K / r ^ 2 := by
      gcongr
      exact ht.1
    refine (mul_le_mul h4 h1 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have h := (convex_Icc r s).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F')
    (fun t (ht : t ∈ Icc r s) ↦ (hF t (hr0.trans_le ht.1)).hasDerivWithinAt) hb
    (left_mem_Icc.2 hrs)
    (right_mem_Icc.2 hrs)
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ s - r)] at h
  exact h.trans (le_of_eq (by ring))

/-- **Differences of zeros.** If `r < r'` are large zeros of `J_ν` then
`|sin (r' - r)| ≤ C (r' - r) / r²`. -/
theorem exists_abs_sin_sub_le {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r r' : ℝ, R ≤ r → r ≤ r' → besselStar ν r = 0 →
      besselStar ν r' = 0 → |Real.sin (r' - r)| ≤ C * (r' - r) / r ^ 2 := by
  obtain ⟨f, f', F, K, hK, hf, hFdef, -, hF, hF'⟩ := exists_besselWave hν
  refine ⟨K * Real.exp K, 1, by positivity, one_pos, fun r r' hR hrr hz hz' ↦ ?_⟩
  have hr0 : (0 : ℝ) < r := by linarith
  have hfF : ∀ s, |f s| ≤ ‖F s‖ := fun s ↦ by
    rw [hFdef, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    simp
  have hfr : f r = 0 := by rw [hf r hr0, hz]; ring
  have hfr' : f r' = 0 := by rw [hf r' (by linarith), hz']; ring
  have hFr : ‖F r‖ = |f' r| := by
    rw [hFdef, hfr, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < |f' r| := by
    rw [← hFr]
    exact lt_of_le_of_ne (norm_nonneg _)
      (norm_besselWave_ne_zero hν hr0 hf hfF hF hF').symm
  have hid : (Complex.exp ((r' : ℂ) * Complex.I) * (F r' - F r)).im =
      -(f' r * Real.sin (r' - r)) := by
    have e : Complex.exp ((r' : ℂ) * Complex.I) * (F r' - F r) =
        (f' r' : ℂ) - (f' r : ℂ) * Complex.exp (((r' - r : ℝ) : ℂ) * Complex.I) := by
      rw [hFdef, hFdef, hfr, hfr', mul_sub, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
        ← Complex.exp_add, show (r' : ℂ) * Complex.I + -(r' : ℂ) * Complex.I = 0 by ring,
        show (r' : ℂ) * Complex.I + -(r : ℂ) * Complex.I = ((r' - r : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_zero]
      push_cast
      ring
    rw [e, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, zero_sub]
  have h1 : |f' r| * |Real.sin (r' - r)| ≤ K * Real.exp K * |f' r| * (r' - r) / r ^ 2 := by
    rw [← abs_mul, ← abs_neg, ← hid, ← hFr]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_besselWave_sub_le hK.le hR hrr hF hF'
  refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hpos
  ring

/-- Near a large zero `r`, `f` is close to `f' r sin (s - r)`. -/
private lemma abs_besselWave_sub_sin_le {f f' : ℝ → ℝ} {F F' : ℝ → ℂ} {K r s : ℝ} (hK : 0 ≤ K)
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (hFdef : ∀ t : ℝ, F t = Complex.exp (-(t : ℂ) * Complex.I) * ((f' t : ℂ) + f t * Complex.I))
    (hfr : f r = 0) (hF : ∀ t : ℝ, 0 < t → HasDerivAt F (F' t) t)
    (hF' : ∀ t : ℝ, 0 < t → ‖F' t‖ ≤ K / t ^ 2 * ‖F t‖) :
    |f s - f' r * Real.sin (s - r)| ≤ K * Real.exp K * |f' r| * (s - r) / r ^ 2 := by
  have h1 : (Complex.exp ((s : ℂ) * Complex.I) * (F s - F r)).im =
      f s - f' r * Real.sin (s - r) := by
    have e : Complex.exp ((s : ℂ) * Complex.I) * (F s - F r) =
        ((f' s : ℂ) + (f s : ℂ) * Complex.I) -
          (f' r : ℂ) * Complex.exp (((s - r : ℝ) : ℂ) * Complex.I) := by
      rw [hFdef, hFdef, hfr, mul_sub, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
        ← Complex.exp_add, show (s : ℂ) * Complex.I + -(s : ℂ) * Complex.I = 0 by ring,
        show (s : ℂ) * Complex.I + -(r : ℂ) * Complex.I = ((s - r : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_zero]
      push_cast
      ring
    rw [e, Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    simp
  have hFr : ‖F r‖ = |f' r| := by
    rw [hFdef, hfr, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
  rw [← h1, ← hFr]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_besselWave_sub_le hK hr hrs hF hF'

/-- The estimate of the error term. -/
private lemma abs_integral_error_le {e : ℝ → ℝ} {a r r' B : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hrr : r < r') (he : ∀ s ∈ Icc r r', |e s| ≤ B) :
    |∫ s in r..r', a / s ^ 2 * Real.sin (s - r) * e s| ≤ a / r ^ 2 * B * (r' - r) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := r')
    (C := a / r ^ 2 * B) (f := fun s ↦ a / s ^ 2 * Real.sin (s - r) * e s) fun s hs ↦ by
      rw [uIoc_of_le hrr.le] at hs
      have hs' : s ∈ Icc r r' := Ioc_subset_Icc_self hs
      have hs0 : (0 : ℝ) < s := hr.trans_le hs'.1
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ a / s ^ 2),
        Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul ?_ (he s hs') (abs_nonneg _) (by positivity)
      refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
      gcongr
      exact hs'.1
  rwa [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hrr)] at h

/-- The lower estimate of `∫ a s⁻² sin² (s - r)` over an interval of length at least `π`. -/
private lemma le_integral_sin_sq_div {a r r' : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hle : r + Real.pi ≤ r') :
    a / (r + Real.pi) ^ 2 * (Real.pi / 2) ≤
      ∫ s in r..r', a / s ^ 2 * Real.sin (s - r) ^ 2 := by
  have hrπ : r ≤ r + Real.pi := by linarith [Real.pi_pos]
  have hrr : r ≤ r' := hrπ.trans hle
  have hI : IntervalIntegrable (fun s ↦ a / s ^ 2 * Real.sin (s - r) ^ 2) volume r r' := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hrr]
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact continuousOn_const.div (by fun_prop) fun s hs ↦ (pow_pos (hr.trans_le hs.1) 2).ne'
  have h1 : ∫ s in r..(r + Real.pi), a / (r + Real.pi) ^ 2 * Real.sin (s - r) ^ 2 =
      a / (r + Real.pi) ^ 2 * (Real.pi / 2) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun s ↦ Real.sin s ^ 2), integral_sin_sq]
    simp
  rw [← h1]
  refine (intervalIntegral.integral_mono_on hrπ (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hI.mono_set ?_) fun s hs ↦ ?_).trans
    (intervalIntegral.integral_mono_interval le_rfl hrπ hle ?_ hI)
  · rw [uIcc_of_le hrπ, uIcc_of_le hrr]; exact Icc_subset_Icc_right hle
  · have hs0 : (0 : ℝ) < s := hr.trans_le hs.1
    gcongr
    exact hs.2
  · exact ae_of_all _ fun s ↦ by positivity

/-- The two estimates of `∫ a s⁻² sin² (s - r)` are not compatible for large `r`. -/
private lemma pi_mul_sq_le_of_le {a r C₀ D : ℝ} (ha : 0 < a) (hr : Real.pi ≤ r)
    (h : a / (r + Real.pi) ^ 2 * (Real.pi / 2) ≤ a / r ^ 2 * (C₀ / r ^ 2) * D) :
    Real.pi * r ^ 2 ≤ 8 * C₀ * D := by
  have hr0 : 0 < r := Real.pi_pos.trans_le hr
  have h4 : a / (4 * r ^ 2) * (Real.pi / 2) ≤ a / (r + Real.pi) ^ 2 * (Real.pi / 2) := by
    have : (r + Real.pi) ^ 2 ≤ 4 * r ^ 2 := by nlinarith [Real.pi_pos]
    gcongr
  have h5 := mul_le_mul_of_nonneg_left (h4.trans h) (show 0 ≤ 8 * r ^ 4 / a by positivity)
  have e1 : 8 * r ^ 4 / a * (a / (4 * r ^ 2) * (Real.pi / 2)) = Real.pi * r ^ 2 := by
    field_simp
    ring
  have e2 : 8 * r ^ 4 / a * (a / r ^ 2 * (C₀ / r ^ 2) * D) = 8 * C₀ * D := by
    field_simp
  rwa [e1, e2] at h5

/-- The identity `∫ q f sin (r' - s) = 0` between two zeros of `f` with `sin (r' - r) = 0`. -/
private lemma integral_q_mul_sin_eq_zero {f f' : ℝ → ℝ} {a r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r')
    (hff : ∀ s : ℝ, 0 < s → HasDerivAt f (f' s) s ∧
      HasDerivAt f' (-(1 - a / s ^ 2) * f s) s)
    (hfr : f r = 0) (hfr' : f r' = 0) (hsin : Real.sin (r' - r) = 0)
    (hcont : ContinuousOn (fun s ↦ a / s ^ 2 * f s * Real.sin (r' - s)) (uIcc r r')) :
    ∫ s in r..r', a / s ^ 2 * f s * Real.sin (r' - s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ f' s * Real.sin (r' - s) + f s * Real.cos (r' - s)) (fun s hs ↦ ?_)
    hcont.intervalIntegrable]
  · simp [hfr, hfr', hsin]
  rw [uIcc_of_le hrr] at hs
  have hs0 : (0 : ℝ) < s := hr.trans_le hs.1
  have hsub : HasDerivAt (fun s : ℝ ↦ r' - s) (-1) s := (hasDerivAt_id s).const_sub r'
  refine (((hff s hs0).2.mul hsub.sin).add ((hff s hs0).1.mul hsub.cos)).congr_deriv ?_
  ring

/-- If `ν > 1/2`, two large zeros of `J_ν` do not differ by a multiple of `π`, if their
difference is bounded. -/
theorem exists_sin_sub_ne_zero {ν : ℝ} (hν : 1 / 2 < ν) (D : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ r r' : ℝ, R ≤ r → r < r' → r' ≤ r + D → besselStar ν r = 0 →
      besselStar ν r' = 0 → Real.sin (r' - r) ≠ 0 := by
  have hν0 : (0 : ℝ) ≤ ν := by linarith
  obtain ⟨f, f', F, K, hK, hf, hFdef, hff, hF, hF'⟩ := exists_besselWave hν0
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ν ^ 2 - 1 / 4 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; nlinarith
  obtain ⟨C₀, hC⟩ : ∃ C₀ : ℝ, C₀ = K * Real.exp K * |D| := ⟨_, rfl⟩
  have hC0 : 0 ≤ C₀ := by rw [hC]; positivity
  refine ⟨max Real.pi (8 * C₀ * D / Real.pi + 1), lt_max_of_lt_left Real.pi_pos,
    fun r r' hR hrr hrD hz hz' hsin ↦ ?_⟩
  have hπ : Real.pi ≤ r := (le_max_left _ _).trans hR
  have hr1 : 1 ≤ r := le_trans (by linarith [Real.pi_gt_three]) hπ
  have hr0 : (0 : ℝ) < r := by linarith
  have hD : 0 < D := by linarith
  have hgap : Real.pi ≤ r' - r := by
    by_contra h
    exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hrr) (not_le.1 h)).ne' hsin
  have hfF : ∀ s, |f s| ≤ ‖F s‖ := fun s ↦ by
    rw [hFdef, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    simp
  have hfr : f r = 0 := by rw [hf r hr0, hz]; ring
  have hfr' : f r' = 0 := by rw [hf r' (by linarith), hz']; ring
  have hFr : ‖F r‖ = |f' r| := by
    rw [hFdef, hfr, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < |f' r| := by
    rw [← hFr]
    exact lt_of_le_of_ne (norm_nonneg _)
      (norm_besselWave_ne_zero hν0 hr0 hf hfF hF hF').symm
  -- `f` is close to `f' r sin (s - r)` on `[r, r']`
  have happ : ∀ s ∈ Icc r r', |f s - f' r * Real.sin (s - r)| ≤ C₀ * |f' r| / r ^ 2 := by
    intro s hs
    refine (abs_besselWave_sub_sin_le hK.le hr1 hs.1 hFdef hfr hF hF').trans ?_
    have : s - r ≤ |D| := by rw [abs_of_pos hD]; linarith [hs.2]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
      (sq_nonneg r)).trans (le_of_eq (by rw [hC]; ring))
  have hcont : ContinuousOn (fun s ↦ a / s ^ 2 * f s * Real.sin (r' - s)) (uIcc r r') := by
    rw [uIcc_of_le hrr.le]
    have hs0 : ∀ s ∈ Icc r r', (0 : ℝ) < s := fun s hs ↦ hr0.trans_le hs.1
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (by fun_prop)
    · exact continuousOn_const.div (by fun_prop) fun s hs ↦ (pow_pos (hs0 s hs) 2).ne'
    · exact fun s hs ↦ (hff s (hs0 s hs)).1.continuousAt.continuousWithinAt
  have hint : ∫ s in r..r', a / s ^ 2 * f s * Real.sin (r' - s) = 0 :=
    integral_q_mul_sin_eq_zero hr0 hrr.le (by rw [ha]; exact hff) hfr hfr' hsin hcont
  -- the sine of `r' - s`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.cos (r' - r) := ⟨_, rfl⟩
  have hc1 : |c| = 1 := by
    rw [hc, Real.abs_cos_eq_sqrt_one_sub_sin_sq, hsin]; simp
  have hsinr : ∀ s : ℝ, Real.sin (r' - s) = -c * Real.sin (s - r) := by
    intro s
    rw [show r' - s = (r' - r) - (s - r) by ring, Real.sin_sub, hsin, ← hc]; ring
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc1
  -- the main term and the error
  have hI1 : IntervalIntegrable (fun s ↦ a / s ^ 2 * Real.sin (s - r) ^ 2) volume r r' := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hrr.le]
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact continuousOn_const.div (by fun_prop) fun s hs ↦ (pow_pos (hr0.trans_le hs.1) 2).ne'
  have hI2 : IntervalIntegrable (fun s ↦ a / s ^ 2 * Real.sin (s - r) *
      (f s - f' r * Real.sin (s - r))) volume r r' := by
    have h := (hcont.intervalIntegrable (μ := volume)).const_mul (-c)⁻¹
    refine (h.sub (hI1.const_mul (f' r))).congr fun s _ ↦ ?_
    simp only [hsinr]
    field_simp
  have hsum : f' r * (∫ s in r..r', a / s ^ 2 * Real.sin (s - r) ^ 2) =
      -∫ s in r..r', a / s ^ 2 * Real.sin (s - r) * (f s - f' r * Real.sin (s - r)) := by
    rw [eq_neg_iff_add_eq_zero, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hI1.const_mul _) hI2]
    have : ∫ s in r..r', (f' r * (a / s ^ 2 * Real.sin (s - r) ^ 2) +
          a / s ^ 2 * Real.sin (s - r) * (f s - f' r * Real.sin (s - r))) =
        ∫ s in r..r', (-c)⁻¹ * (a / s ^ 2 * f s * Real.sin (r' - s)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [hsinr]
      field_simp
      ring
    rw [this, intervalIntegral.integral_const_mul, hint, mul_zero]
  have herr : |∫ s in r..r', a / s ^ 2 * Real.sin (s - r) * (f s - f' r * Real.sin (s - r))| ≤
      a / r ^ 2 * (C₀ * |f' r| / r ^ 2) * D :=
    (abs_integral_error_le (e := fun s ↦ f s - f' r * Real.sin (s - r)) ha0.le hr0 hrr
      happ).trans (by gcongr; linarith)
  have hmain : a / (r + Real.pi) ^ 2 * (Real.pi / 2) ≤
      ∫ s in r..r', a / s ^ 2 * Real.sin (s - r) ^ 2 :=
    le_integral_sin_sq_div ha0.le hr0 (by linarith)
  have hfin : a / (r + Real.pi) ^ 2 * (Real.pi / 2) ≤ a / r ^ 2 * (C₀ / r ^ 2) * D := by
    refine le_of_mul_le_mul_left ?_ hpos
    have h1 : |f' r| * (∫ s in r..r', a / s ^ 2 * Real.sin (s - r) ^ 2) ≤
        a / r ^ 2 * (C₀ * |f' r| / r ^ 2) * D := by
      have h0 : 0 ≤ ∫ s in r..r', a / s ^ 2 * Real.sin (s - r) ^ 2 :=
        intervalIntegral.integral_nonneg hrr.le fun s _ ↦ by positivity
      rw [← abs_of_nonneg h0, ← abs_mul, hsum, abs_neg]
      exact herr
    refine (mul_le_mul_of_nonneg_left hmain hpos.le).trans (h1.trans (le_of_eq (by ring)))
  have h5 := pi_mul_sq_le_of_le ha0 hπ hfin
  have h6 : 8 * C₀ * D / Real.pi + 1 ≤ r := (le_max_right _ _).trans hR
  have h7 : r ^ 2 ≤ 8 * C₀ * D / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos, mul_comm]; exact h5
  have h8 : r ≤ r ^ 2 := by nlinarith
  linarith

end PolyInterp
