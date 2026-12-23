/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Asymptotics

/-!
# The limit of the kernels at the centre of the ball

The result of Kroó and Lubinsky used in the proof of Theorem 2: at the scale `1 / k` the kernels
`K_k(μ_a; ·, ·) / K_k(μ_a; 0, 0)` tend to `J*_{n/2}(|u - v|) / J*_{n/2}(0)`. For `a = 0` it is the
formula of Mehler and Heine; the general case follows from an inequality of Lubinsky. See
`blueprint/H_orthogonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ}

/-- **Lubinsky's inequality.** If `μ ≤ ν` then
`(K_μ(x, y) - K_ν(x, y))² ≤ K_μ(x, x) (K_μ(y, y) - K_ν(y, y))`. -/
theorem IsKernel.sq_sub_le {V : Submodule ℝ (Rn n → ℝ)} {μ ν : Measure (Rn n)} (hμν : μ ≤ ν)
    (hV : IsL2Space V ν) {K L : Rn n → Rn n → ℝ} (hK : IsKernel V μ K) (hL : IsKernel V ν L)
    (x y : Rn n) : (K x y - L x y) ^ 2 ≤ K x x * (K y y - L y y) := by
  have hVμ : IsL2Space V μ := by
    refine ⟨hV.finiteDimensional, fun f hf ↦ (hV.memLp f hf).mono_measure hμν,
      fun f hf h ↦ funext fun z ↦ ?_⟩
    rw [← hK.reproducing f hf z, Pi.zero_apply]
    refine integral_eq_zero_of_ae (h.mono fun w hw ↦ ?_)
    simp [hw]
  have hsq : ∀ z, ∫ w, (K z w - L z w) ^ 2 ∂μ ≤ K z z - L z z := by
    intro z
    have hKK := hVμ.integrable_mul (hK.mem z) (hK.mem z)
    have hKL := hVμ.integrable_mul (hK.mem z) (hL.mem z)
    have hLL := hVμ.integrable_mul (hL.mem z) (hL.mem z)
    have e : (fun w ↦ (K z w - L z w) ^ 2) =
        fun w ↦ K z w * K z w - 2 * (K z w * L z w) + L z w * L z w := by
      funext w
      ring
    have h1 : ∫ w, L z w * L z w ∂μ ≤ L z z := by
      refine (integral_mono_measure hμν (ae_of_all _ fun w ↦ mul_self_nonneg _)
        (hV.integrable_mul (hL.mem z) (hL.mem z))).trans_eq ?_
      exact hL.reproducing _ (hL.mem z) z
    have h2 : ∫ w, K z w * K z w - 2 * (K z w * L z w) ∂μ = K z z - 2 * L z z := by
      rw [integral_sub hKK (hKL.const_mul 2), integral_const_mul,
        hK.reproducing _ (hK.mem z) z, hK.reproducing _ (hL.mem z) z]
    have h3 : ∫ w, K z w * K z w - 2 * (K z w * L z w) + L z w * L z w ∂μ =
        (∫ w, K z w * K z w - 2 * (K z w * L z w) ∂μ) + ∫ w, L z w * L z w ∂μ :=
      integral_add (hKK.sub (hKL.const_mul 2)) hLL
    rw [e, h3, h2]
    linarith
  have h := hK.sq_le hVμ (Submodule.sub_mem _ (hK.mem y) (hL.mem y)) x
  simp only [Pi.sub_apply] at h
  rw [hK.symm hVμ y x, hL.symm hV y x] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hsq y) (hK.diag_nonneg x))

/-- If `κ_i x_i` converges and `κ_i → ∞`, then `x_i → 0`. -/
private theorem tendsto_zero_of_tendsto_smul {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) {x : ι → Rn n} {u : Rn n}
    (hx : Tendsto (fun i ↦ (κ i : ℝ) • x i) l (𝓝 u)) : Tendsto x l (𝓝 0) := by
  have h := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hκ).smul hx
  rw [zero_smul] at h
  refine h.congr' ?_
  filter_upwards [hκ.eventually_ge_atTop 1] with i hi
  have : (κ i : ℝ) ≠ 0 := by positivity
  rw [Function.comp, inv_smul_smul₀ this]

/-- The height `√(1 - |x|²)` tends to one at the origin. -/
private theorem tendsto_height {ι : Type*} {l : Filter ι} {x : ι → Rn n}
    (hx : Tendsto x l (𝓝 0)) : Tendsto (fun i ↦ height (x i)) l (𝓝 1) := by
  have h : Continuous fun z : Rn n ↦ √(1 - ‖z‖ ^ 2) := by fun_prop
  have h' := (h.tendsto 0).comp hx
  rw [norm_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one] at h'
  exact h'

/-- The first argument of the kernel of `μ_0`, at the scale `1 / k`. -/
private theorem tendsto_sq_mul_one_sub {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) {x y : ι → Rn n} {u v : Rn n}
    (hx : Tendsto (fun i ↦ (κ i : ℝ) • x i) l (𝓝 u))
    (hy : Tendsto (fun i ↦ (κ i : ℝ) • y i) l (𝓝 v)) :
    Tendsto (fun i ↦ 2 * (κ i : ℝ) ^ 2 * (1 - (⟪x i, y i⟫ + height (x i) * height (y i)))) l
      (𝓝 (‖u - v‖ ^ 2)) := by
  have hx0 := tendsto_zero_of_tendsto_smul hκ hx
  have hy0 := tendsto_zero_of_tendsto_smul hκ hy
  have h1 : Tendsto (fun i ↦ (‖(κ i : ℝ) • y i‖ * ‖y i‖ - ‖(κ i : ℝ) • x i‖ * ‖x i‖) /
      (height (x i) + height (y i))) l (𝓝 ((‖v‖ * ‖(0 : Rn n)‖ - ‖u‖ * ‖(0 : Rn n)‖) /
      (1 + 1))) :=
    ((hy.norm.mul hy0.norm).sub (hx.norm.mul hx0.norm)).div
      ((tendsto_height hx0).add (tendsto_height hy0)) (by norm_num)
  simp only [norm_zero, mul_zero, sub_self, zero_div] at h1
  have h2 := ((hx.sub hy).norm.pow 2).add (h1.pow 2)
  rw [zero_pow two_ne_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hx0.eventually (closedBall_mem_nhds 0 one_pos),
    hy0.eventually (closedBall_mem_nhds 0 one_pos),
    (tendsto_height hx0).eventually_const_lt one_pos,
    (tendsto_height hy0).eventually_const_lt one_pos] with i hxi hyi hhx hhy
  have hsq : ∀ z : Rn n, z ∈ closedBall (0 : Rn n) 1 → height z ^ 2 = 1 - ‖z‖ ^ 2 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    exact Real.sq_sqrt (by nlinarith [norm_nonneg z])
  have hdiff : (‖(κ i : ℝ) • y i‖ * ‖y i‖ - ‖(κ i : ℝ) • x i‖ * ‖x i‖) /
      (height (x i) + height (y i)) = κ i * (height (x i) - height (y i)) := by
    rw [div_eq_iff (by positivity), norm_smul, norm_smul, RCLike.norm_natCast]
    linear_combination (-(κ i : ℝ)) * hsq (x i) hxi + (κ i : ℝ) * hsq (y i) hyi
  have hchord := two_mul_one_sub_cos_ballDist hxi hyi
  rw [cos_ballDist hxi hyi, dist_eq_norm] at hchord
  rw [hdiff, ← smul_sub, norm_smul, RCLike.norm_natCast]
  linear_combination (-(κ i : ℝ) ^ 2) * hchord

/-- The theorem of Kroó and Lubinsky for `a = 0`: the formula of Mehler and Heine. -/
private theorem tendsto_kernel_div_zero (hn : 1 ≤ n) {K : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n 0) K) {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) {x y : ι → Rn n} {u v : Rn n}
    (hx : Tendsto (fun i ↦ (κ i : ℝ) • x i) l (𝓝 u))
    (hy : Tendsto (fun i ↦ (κ i : ℝ) • y i) l (𝓝 v)) :
    Tendsto (fun i ↦ K (κ i) (x i) (y i) / K (κ i) 0 0) l
      (𝓝 (besselStar (n / 2) ‖u - v‖ / besselStar (n / 2) 0)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : -1 / 2 ≤ ballParam n 0 := by
    unfold ballParam
    linarith
  have hα1 : ballParam n 0 + 1 = n / 2 := by
    rw [ballParam]
    ring
  set S : ℕ → Polynomial ℝ := fun k ↦ zonalSum (ballParam n 0) (fun _ ↦ 1) k with hS
  have hx0 := tendsto_zero_of_tendsto_smul hκ hx
  have hy0 := tendsto_zero_of_tendsto_smul hκ hy
  set t : ι → ℝ := fun i ↦ ⟪x i, y i⟫ + height (x i) * height (y i)
  set s : ι → ℝ := fun i ↦ ⟪x i, y i⟫ - height (x i) * height (y i)
  have hmem : ∀ᶠ i in l, x i ∈ closedBall (0 : Rn n) 1 ∧ y i ∈ closedBall (0 : Rn n) 1 :=
    (hx0.eventually (closedBall_mem_nhds 0 one_pos)).and
      (hy0.eventually (closedBall_mem_nhds 0 one_pos))
  have hmain := tendsto_eval_zonalSum_one hα hκ (t := t) (z := ‖u - v‖)
    (tendsto_sq_mul_one_sub hκ hx hy)
  rw [hα1] at hmain
  -- the other term and the value at `-1` are small
  have hsmall : ∀ r : ι → ℝ, Tendsto r l (𝓝 (-1)) → (∀ᶠ i in l, r i ∈ Icc (-1 : ℝ) 1) →
      Tendsto (fun i ↦ (S (κ i)).eval (r i) / (S (κ i)).eval 1) l (𝓝 0) := by
    intro r hr hrm
    obtain ⟨C, _, h⟩ := exists_one_sub_mul_abs_eval_zonalSum_one_le hα
    refine squeeze_zero_norm' (a := fun i ↦ C / (κ i : ℝ)) ?_
      ((tendsto_const_div_atTop_nhds_zero_nat C).comp hκ)
    filter_upwards [hκ.eventually_ge_atTop 1, hrm,
      hr.eventually_le_const (u := 0) (by norm_num)] with i hi hri hr0
    have hpos := eval_one_zonalSum_one_pos hα (κ i)
    have h' := h (κ i) hi (r i) hri
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith)) h'
  have hs1 : Tendsto s l (𝓝 (-1)) := by
    have h := (hx0.inner (𝕜 := ℝ) hy0).sub ((tendsto_height hx0).mul (tendsto_height hy0))
    rwa [inner_zero_left, mul_one, zero_sub] at h
  have hsm : ∀ᶠ i in l, s i ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [hmem] with i hi
    have h := inner_add_mul_height_mem hi.1 hi.2 (u := -1) (by norm_num)
    rwa [neg_one_mul, ← sub_eq_add_neg] at h
  have h2 := hsmall s hs1 hsm
  have h3 := hsmall (fun _ ↦ -1) tendsto_const_nhds (Eventually.of_forall fun _ ↦ by norm_num)
  have h := (hmain.add h2).div (h3.const_add 1) (by norm_num)
  rw [add_zero, add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [hmem] with i hi
  have hM : (ballMass n 0)⁻¹ ≠ 0 := (inv_pos.2 (ballMass_pos hn le_rfl)).ne'
  have hpos : (S (κ i)).eval 1 ≠ 0 := (eval_one_zonalSum_one_pos hα _).ne'
  have hker : ∀ z w : Rn n, z ∈ closedBall (0 : Rn n) 1 → w ∈ closedBall (0 : Rn n) 1 →
      K (κ i) z w = (ballMass n 0)⁻¹ * (2⁻¹ * ((S (κ i)).eval (⟪z, w⟫ + height z * height w) +
        (S (κ i)).eval (⟪z, w⟫ - height z * height w))) := by
    intro z w hz hw
    rw [(hK (κ i)).eq_zonalKer hn le_rfl z w, zonalKer_eq_zonalAvg le_rfl _ hz hw, zonalAvg,
      latMeasure, ite_eq_left rfl, integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, one_mul, neg_one_mul,
      ← sub_eq_add_neg, hS]
  have h0 : (0 : Rn n) ∈ closedBall (0 : Rn n) 1 := mem_closedBall_self zero_le_one
  have hh0 : height (0 : Rn n) = 1 := by simp [height]
  simp only [Pi.div_apply]
  rw [hker _ _ hi.1 hi.2, hker _ _ h0 h0, inner_zero_left, hh0, mul_one, zero_add, zero_sub,
    mul_div_mul_left _ _ hM, mul_div_mul_left _ _ (inv_ne_zero two_ne_zero), ← add_div,
    one_add_div hpos, div_div_div_cancel_right₀ hpos]

/-- The kernels of `μ_0` on the diagonal, at the scale `1 / k`, are those at the origin. -/
private theorem tendsto_diag_div_zero (hn : 1 ≤ n) {K : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n 0) K) {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) {y : ι → Rn n} {v : Rn n}
    (hy : Tendsto (fun i ↦ (κ i : ℝ) • y i) l (𝓝 v)) :
    Tendsto (fun i ↦ K (κ i) (y i) (y i) / K (κ i) 0 0) l (𝓝 1) := by
  have h := tendsto_kernel_div_zero hn hK hκ hy hy
  rwa [sub_self, norm_zero, div_self] at h
  exact (besselStar_zero_pos (by positivity)).ne'

/-- The kernels of `μ_0` at the origin, at the degrees `k + 2⌊ηk⌋` and `k`. -/
private theorem tendsto_diag_zero_shift (hn : 1 ≤ n) {K : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n 0) K) {η : ℝ} (hη : 0 ≤ η) :
    Tendsto (fun k : ℕ ↦ K (k + 2 * ⌊η * k⌋₊) 0 0 / K k 0 0) atTop (𝓝 ((1 + 2 * η) ^ n)) := by
  set m : ℕ → ℕ := fun k ↦ k + 2 * ⌊η * k⌋₊ with hm
  have hmk : Tendsto (fun k ↦ (m k : ℝ) / k) atTop (𝓝 (1 + 2 * η)) := by
    have h := (tendsto_nat_floor_mul_div_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine ((h.const_mul 2).const_add 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (k : ℝ) ≠ 0 := by positivity
    simp only [hm, Function.comp]
    push_cast
    rw [add_div, div_self this, mul_div_assoc]
  have hmtop : Tendsto m atTop atTop := tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ _) tendsto_id
  have hL : (ballMass n 0)⁻¹ ≠ 0 := (inv_pos.2 (ballMass_pos hn le_rfl)).ne'
  have h0 := tendsto_diag_ball_zero hn hK (x := 0) (mem_ball_self one_pos)
  have h := ((h0.comp hmtop).div h0 hL).mul (tendsto_dimPoly_div (n := n) hmk)
  rw [div_self hL, one_mul] at h
  refine h.congr fun k ↦ ?_
  have h1 : (dimPoly n (m k) : ℝ) ≠ 0 := by exact_mod_cast (dimPoly_pos n (m k)).ne'
  have h2 : (dimPoly n k : ℝ) ≠ 0 := by exact_mod_cast (dimPoly_pos n k).ne'
  have h3 : K k 0 0 ≠ 0 :=
    (hK.diag_pos (isAdmissible_ballMeasure hn le_rfl) k 0).ne'
  simp only [Function.comp, Pi.div_apply]
  field_simp
  rfl

/-- The kernels of `μ_a` and `μ_0` on the diagonal are equivalent at the scale `1 / k`. -/
private theorem tendsto_diag_div_diag (hn : 1 ≤ n) (ha : 0 ≤ a) {K K₀ : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n a) K) (hK₀ : IsPolyKernel (ballMeasure n 0) K₀)
    {ι : Type*} {l : Filter ι} {κ : ι → ℕ} (hκ : Tendsto κ l atTop) {y : ι → Rn n} {v : Rn n}
    (hy : Tendsto (fun i ↦ (κ i : ℝ) • y i) l (𝓝 v)) :
    Tendsto (fun i ↦ K (κ i) (y i) (y i) / K₀ (κ i) (y i) (y i)) l (𝓝 1) := by
  have hμ := isAdmissible_ballMeasure hn ha
  have hμ0 := isAdmissible_ballMeasure hn (le_refl (0 : ℝ))
  have hy0 := tendsto_zero_of_tendsto_smul hκ hy
  have hpos : ∀ k z, 0 < K₀ k z z := fun k z ↦ hK₀.diag_pos hμ0 k z
  -- the kernel of `μ_0` is the smaller one
  have hle : ∀ k z, K₀ k z z ≤ K k z z := by
    intro k z
    have h := (hK₀ k).diag_le_mul (hμ.isL2Space k) (hK k) le_rfl zero_le_one
      (fun f hf ↦ ?_) z
    · rwa [one_mul] at h
    rw [one_mul]
    refine integral_mono_measure (ballMeasure_le_ballMeasure_zero n ha)
      (ae_of_all _ fun w ↦ sq_nonneg _) ?_
    exact ((hμ0.isL2Space k).memLp f hf).integrable_sq
  have hup : ∀ η : ℝ, 0 < η → ∀ b : ℝ, (1 + η) * (1 + 2 * η) ^ n < b →
      ∀ᶠ i in l, K (κ i) (y i) (y i) / K₀ (κ i) (y i) (y i) < b := by
    intro η hη b hb
    set m : ℕ → ℕ := fun k ↦ k + 2 * ⌊η * k⌋₊ with hm
    have hmk : Tendsto (fun k ↦ (m k : ℝ) / k) atTop (𝓝 (1 + 2 * η)) := by
      have h := (tendsto_nat_floor_mul_div_atTop hη.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      refine ((h.const_mul 2).const_add 1).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have : (k : ℝ) ≠ 0 := by positivity
      simp only [hm, Function.comp]
      push_cast
      rw [add_div, div_self this, mul_div_assoc]
    have hmκ : Tendsto (fun i ↦ m (κ i)) l atTop :=
      tendsto_atTop_mono (fun i ↦ Nat.le_add_right _ _) hκ
    have hmy : Tendsto (fun i ↦ (m (κ i) : ℝ) • y i) l (𝓝 ((1 + 2 * η) • v)) := by
      refine ((hmk.comp hκ).smul hy).congr' ?_
      filter_upwards [hκ.eventually_ge_atTop 1] with i hi
      have : (κ i : ℝ) ≠ 0 := by positivity
      rw [Function.comp, smul_smul, div_mul_cancel₀ _ this]
    have hw : Tendsto (fun i ↦ (1 - ‖y i‖ ^ 2) ^ a) l (𝓝 1) := by
      have h := ((hy0.norm.pow 2).const_sub 1).rpow_const (p := a) (Or.inr ha)
      simpa using h
    have h := (((tendsto_diag_div_zero hn hK₀ hmκ hmy).mul
      ((tendsto_diag_zero_shift hn hK₀ hη.le).comp hκ)).div
      (tendsto_diag_div_zero hn hK₀ hκ hy) one_ne_zero).const_mul (1 + η)
    have h' := h.div hw one_ne_zero
    rw [one_mul, div_one, div_one] at h'
    obtain ⟨k₀, hk₀⟩ := exists_diag_le_mul_diag_zero hn ha hK hK₀ (r := 2⁻¹) (by norm_num) hη hη
    filter_upwards [h'.eventually_lt_const hb, hκ.eventually_ge_atTop k₀,
      hy0.eventually (closedBall_mem_nhds 0 (show (0 : ℝ) < 2⁻¹ by norm_num))] with i hi hk hyi
    refine lt_of_le_of_lt ?_ hi
    have h1 := (hk₀ (κ i) hk (y i) hyi).1
    have hwi : 0 < (1 - ‖y i‖ ^ 2) ^ a := by
      rw [dist_zero_right] at hyi
      exact Real.rpow_pos_of_pos (by nlinarith [norm_nonneg (y i)]) a
    have h2 := (hpos (m (κ i)) 0).ne'
    have h3 := (hpos (κ i) 0).ne'
    have h4 := hpos (κ i) (y i)
    simp only [Function.comp, Pi.div_apply]
    have e : (1 + η) * (K₀ (m (κ i)) (y i) (y i) / K₀ (m (κ i)) 0 0 *
        (K₀ (κ i + 2 * ⌊η * κ i⌋₊) 0 0 / K₀ (κ i) 0 0) /
        (K₀ (κ i) (y i) (y i) / K₀ (κ i) 0 0)) / (1 - ‖y i‖ ^ 2) ^ a =
        (1 + η) * K₀ (m (κ i)) (y i) (y i) / (1 - ‖y i‖ ^ 2) ^ a / K₀ (κ i) (y i) (y i) := by
      change (1 + η) * (_ / _ * (K₀ (m (κ i)) 0 0 / _) / _) / _ = _
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ h4.le
    rw [le_div_iff₀ hwi, mul_comm]
    exact h1
  refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun i ↦ ?_, fun b hb ↦ ?_⟩
  · refine hb.trans_le ?_
    rw [one_le_div (hpos _ _)]
    exact hle _ _
  · have hF : ContinuousAt (fun t : ℝ ↦ (1 + t) * (1 + 2 * t) ^ n) 0 := by fun_prop
    have hF' := hF.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [mul_zero, add_zero, one_pow, mul_one] at hF'
    obtain ⟨η, hη, hηb⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (hF'.eventually_lt_const hb)).exists
    exact hup η hη b hηb

/-- **Theorem of Kroó and Lubinsky** for the measures `μ_a`, at the centre of the ball. -/
theorem tendsto_kernel_div (hn : 1 ≤ n) (ha : 0 ≤ a) {K : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n a) K) {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) {x y : ι → Rn n} {u v : Rn n}
    (hx : Tendsto (fun i ↦ (κ i : ℝ) • x i) l (𝓝 u))
    (hy : Tendsto (fun i ↦ (κ i : ℝ) • y i) l (𝓝 v)) :
    Tendsto (fun i ↦ K (κ i) (x i) (y i) / K (κ i) 0 0) l
      (𝓝 (besselStar (n / 2) ‖u - v‖ / besselStar (n / 2) 0)) := by
  have hμ := isAdmissible_ballMeasure hn ha
  have hμ0 := isAdmissible_ballMeasure hn (le_refl (0 : ℝ))
  obtain ⟨K₀, hK₀, -⟩ := hμ0.exists_isPolyKernel
  have hpos : ∀ k z, 0 < K₀ k z z := fun k z ↦ hK₀.diag_pos hμ0 k z
  have h00 : Tendsto (fun i ↦ (κ i : ℝ) • (0 : Rn n)) l (𝓝 0) := by
    simp only [smul_zero]
    exact tendsto_const_nhds
  have h0 := tendsto_diag_div_diag hn ha hK hK₀ hκ h00
  have hrx := tendsto_diag_div_diag hn ha hK hK₀ hκ hx
  have hry := tendsto_diag_div_diag hn ha hK hK₀ hκ hy
  -- the difference of the two kernels is small, by the inequality of Lubinsky
  set E : ι → ℝ := fun i ↦ (K (κ i) (x i) (y i) - K₀ (κ i) (x i) (y i)) / K₀ (κ i) 0 0 with hE
  have hE0 : Tendsto E l (𝓝 0) := by
    have hB := ((hrx.mul (tendsto_diag_div_zero hn hK₀ hκ hx)).mul
      ((hry.sub_const 1).mul (tendsto_diag_div_zero hn hK₀ hκ hy))).sqrt
    rw [sub_self, zero_mul, mul_zero, Real.sqrt_zero] at hB
    refine squeeze_zero_norm (fun i ↦ ?_) hB
    refine Real.abs_le_sqrt ?_
    have h := IsKernel.sq_sub_le (ballMeasure_le_ballMeasure_zero n ha) (hμ0.isL2Space (κ i))
      (hK (κ i)) (hK₀ (κ i)) (x i) (y i)
    have h1 := (hpos (κ i) 0).ne'
    have h2 := (hpos (κ i) (x i)).ne'
    have h3 := (hpos (κ i) (y i)).ne'
    rw [hE]
    dsimp only
    rw [div_pow]
    refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
    field_simp
  have h := ((tendsto_kernel_div_zero hn hK₀ hκ hx hy).add hE0).div h0 one_ne_zero
  rw [add_zero, div_one] at h
  refine h.congr fun i ↦ ?_
  have h1 := (hpos (κ i) 0).ne'
  have h2 := (hK.diag_pos hμ (κ i) 0).ne'
  simp only [hE, Pi.div_apply]
  field_simp
  ring

end PolyInterp
