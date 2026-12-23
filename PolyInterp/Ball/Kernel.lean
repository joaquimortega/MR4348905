/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Distance
public import PolyInterp.Zonal.Localized
import PolyInterp.Ball.KernelBounds

/-!
# The reproducing kernels of the ball and the kernels of Petrushev and Xu

The reproducing kernel of `P_k` in `L²(μ_a)` is `μ_a(𝔹)⁻¹ T_{S_k}(x, y)`, where `S_k` is a partial
sum of zonal polynomials. The kernels `L_k^a` of Theorem A of the paper (`locKernel`) are defined in
the same way with a cut-off function in place of the characteristic function of `[0, k]`, and here
are the properties (1)–(6) of that theorem, with the explicit function `ballSize`, which is
comparable to `β_k(μ_a, x)` (Proposition 4). See `blueprint/C_ball.md`.

## Implementation notes

* The estimates of the integrals against `τ_a` are in `PolyInterp.Ball.KernelBounds`. The integral
  `∫ (1 + H (1 - u))⁻ᵐ dτ_a` is bounded with the explicit primitive `(v / (1 + c v)) ^ a / a`.
* In (2.5) the derivative is estimated with the exponent `m + 1` (the paper's argument gives
  `m - 1 / 2`), and `1 + k² (1 - ξ) ≥ (1 + k² (1 - t_y)) / 4` for `ξ` between `t_x` and `t_y`.
* NOTEBOOK: in Theorem A the paper defines `L_k = ∑ â(j / k) P_j` with the projections for `μ_a`,
  but (2.3) has the factor `1 / μ_a(𝔹)`; `locKernel` keeps this factor, so it is `μ_a(𝔹) L_k`
  (see `NOTEBOOK.md`, item 7).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

open Polynomial

variable {n : ℕ} {a : ℝ} {φ : ℝ → ℝ}

/-- The kernel `L_k^a(x, y) = ∑ φ(j / k) P_j(x, y)` of Petrushev and Xu, where `P_j` is the
reproducing kernel of the polynomials of degree `j` orthogonal to those of lower degree for the
*normalized* measure `μ_a / μ_a(𝔹)`. -/
def locKernel (a : ℝ) (φ : ℝ → ℝ) (k : ℕ) (x y : Rn n) : ℝ :=
  zonalKer a (zonalSum (ballParam n a) (fun j ↦ φ ((j : ℝ) / k)) (2 * k)) x y

/-- The size `kⁿ / (√(1 - |x|²) + 1 / k)^{2a}` of the reproducing kernel on the diagonal. -/
def ballSize (n : ℕ) (a : ℝ) (k : ℕ) (x : Rn n) : ℝ :=
  (k : ℝ) ^ n / (height x + 1 / k) ^ (2 * a)

/-- The size as `k ^ (n + 2 a) / (1 + k h(x)) ^ (2 a)`. -/
lemma ballSize_eq (a : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : Rn n) :
    ballSize n a k x = (k : ℝ) ^ ((n : ℝ) + 2 * a) / (1 + k * height x) ^ (2 * a) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := height_nonneg x
  have e : height x + 1 / k = (1 + k * height x) / k := by field_simp; ring
  rw [ballSize, e, Real.div_rpow (by positivity) hk0.le, div_div_eq_mul_div,
    Real.rpow_add hk0, Real.rpow_natCast]

/-- The sizes of two degrees `j ≤ k ≤ r j` are comparable. -/
theorem ballSize_le_rpow_mul (ha : 0 ≤ a) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {r : ℝ}
    (hr : (k : ℝ) ≤ r * j) (x : Rn n) :
    ballSize n a k x ≤ r ^ ((n : ℝ) + 2 * a) * ballSize n a j x := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hj.trans hjk
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hr1 : 1 ≤ r := le_of_mul_le_mul_right (by linarith) hj0
  have hr0 : 0 < r := by linarith
  have h0 := height_nonneg x
  have hden : height x + 1 / j ≤ r * (height x + 1 / k) := by
    have h1 : (1 : ℝ) / j ≤ r * (1 / k) := by
      rw [mul_one_div, div_le_div_iff₀ hj0 hk0, one_mul]
      exact hr
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left h0 hr1) h1
  have hnum : (k : ℝ) ^ n ≤ r ^ n * (j : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hk0.le hr n
  have hpow : (height x + 1 / j) ^ (2 * a) ≤ r ^ (2 * a) * (height x + 1 / k) ^ (2 * a) := by
    rw [← Real.mul_rpow hr0.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hden (by positivity)
  rw [ballSize, ballSize, Real.rpow_add hr0, Real.rpow_natCast, mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc (k : ℝ) ^ n * (height x + 1 / j) ^ (2 * a)
      ≤ (r ^ n * (j : ℝ) ^ n) * (r ^ (2 * a) * (height x + 1 / k) ^ (2 * a)) := by gcongr
    _ = r ^ n * r ^ (2 * a) * (j : ℝ) ^ n * (height x + 1 / k) ^ (2 * a) := by ring

/-- The size is positive. -/
theorem ballSize_pos (a : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : Rn n) : 0 < ballSize n a k x := by
  have := height_nonneg x
  unfold ballSize
  positivity

/-- The size varies slowly. -/
theorem ballSize_le_mul (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) :
    ballSize n a k y ≤ ballSize n a k x * (1 + k * ballDist x y) ^ (2 * a) := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hρ := (ballDist_mem_Icc x y).1
  have hx0 := height_nonneg x
  have hy0 := height_nonneg y
  have h := Real.rpow_le_rpow (by positivity) (one_add_mul_height_le hk0 hx hy)
    (by positivity : 0 ≤ 2 * a)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h
  rw [ballSize_eq a hk, ballSize_eq a hk, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linear_combination h

/-- Two polynomials that agree on the ball are equal. -/
private lemma eq_of_eqOn_ball (hn : 1 ≤ n) (ha : 0 ≤ a) {N : ℕ} {f g : Rn n → ℝ}
    (hf : f ∈ polySpace n N) (hg : g ∈ polySpace n N) (h : EqOn f g (closedBall 0 1)) :
    f = g := by
  refine sub_eq_zero.1 (((isAdmissible_ballMeasure hn ha).isL2Space N).eq_zero _
    (sub_mem hf hg) ?_)
  filter_upwards [ae_mem_ball_ballMeasure n a] with x hx
  simp [h (ball_subset_closedBall hx)]

/-- A sum with coefficients `1` in the degrees at most `k` reproduces `P_k` at the points of the
ball. -/
private lemma integral_zonalKer_zonalSum (hn : 1 ≤ n) (ha : 0 ≤ a) {b : ℕ → ℝ} {k N : ℕ}
    (hkN : k ≤ N) (hb : ∀ j ≤ k, b j = 1) {p : Rn n → ℝ} (hp : p ∈ polySpace n k) {x : Rn n}
    (hx : x ∈ closedBall 0 1) :
    (ballMass n a)⁻¹ * ∫ y, zonalKer a (zonalSum (ballParam n a) b N) x y * p y
      ∂ballMeasure n a = p x := by
  have hα := neg_half_le_ballParam hn ha
  obtain ⟨Q, hQk, hQ1, hQ⟩ := exists_integral_mul_zonalKer hn ha hp hx
  have h0 : -1 < ballParam n a := by linarith
  have hJ := (jacobiMeasure_real_univ_pos h0 h0).ne'
  rw [hQ, integral_zonalSum_mul hα hkN hb hQk, inv_mul_cancel_left₀ hJ, hQ1]

/-- The reproducing kernel of `P_k`. -/
theorem IsKernel.eq_zonalKer (hn : 1 ≤ n) (ha : 0 ≤ a) {k : ℕ} {K : Rn n → Rn n → ℝ}
    (hK : IsKernel (polySpace n k) (ballMeasure n a) K) (x y : Rn n) :
    K x y = (ballMass n a)⁻¹ * zonalKer a (zonalSum (ballParam n a) (fun _ ↦ 1) k) x y := by
  set g := zonalSum (ballParam n a) (fun _ ↦ 1) k
  set K' : Rn n → Rn n → ℝ := fun x y ↦ (ballMass n a)⁻¹ * zonalKer a g x y with hK'
  have hV := (isAdmissible_ballMeasure hn ha).isL2Space k
  have hmem : ∀ x, K' x ∈ polySpace n k := fun x ↦
    (polySpace n k).smul_mem _ (zonalKer_mem_polySpace a (natDegree_zonalSum_le _ _ _) x)
  -- at the points of the ball, by uniqueness
  have hball : ∀ x ∈ closedBall (0 : Rn n) 1, K x = K' x := by
    intro x hx
    have hrep : ∀ f ∈ polySpace n k, ∫ y, K' x y * f y ∂ballMeasure n a = f x := by
      intro f hf
      simp only [hK', mul_assoc]
      rw [integral_const_mul]
      exact integral_zonalKer_zonalSum hn ha le_rfl (fun _ _ ↦ rfl) hf hx
    have hd : K x - K' x ∈ polySpace n k := sub_mem (hK.mem x) (hmem x)
    by_contra hne
    refine (hV.integral_sq_pos hd (sub_ne_zero.2 hne)).ne' ?_
    have e : (fun y ↦ (K x - K' x) y ^ 2) =
        fun y ↦ K x y * (K x - K' x) y - K' x y * (K x - K' x) y := by
      funext y; simp only [Pi.sub_apply]; ring
    rw [e, integral_sub (hV.integrable_mul (hK.mem x) hd) (hV.integrable_mul (hmem x) hd),
      hK.reproducing _ hd x, hrep _ hd, sub_self]
  -- everywhere, since both sides are symmetric polynomials
  have hsymm : ∀ x y, K' x y = K' y x := fun x y ↦ by simp only [hK', zonalKer_comm a g x y]
  have h : K y = K' y := by
    refine eq_of_eqOn_ball hn ha (hK.mem y) (hmem y) fun z hz ↦ ?_
    rw [hK.symm hV y z, hsymm y z, hball z hz]
  rw [hK.symm hV x y, h, hsymm y x]

/-- The kernel is symmetric: property (2) of Theorem A. -/
theorem locKernel_comm (a : ℝ) (φ : ℝ → ℝ) (k : ℕ) (x y : Rn n) :
    locKernel a φ k x y = locKernel a φ k y x := zonalKer_comm _ _ _ _

/-- The kernel is a polynomial of degree at most `2 k` in each variable: property (1). -/
theorem locKernel_mem_polySpace (a : ℝ) (φ : ℝ → ℝ) (k : ℕ) (x : Rn n) :
    locKernel a φ k x ∈ polySpace n (2 * k) := by
  exact zonalKer_mem_polySpace a (natDegree_zonalSum_le _ _ _) x

/-- The kernel is continuous. -/
theorem continuous_locKernel (a : ℝ) (φ : ℝ → ℝ) (k : ℕ) :
    Continuous fun p : Rn n × Rn n ↦ locKernel a φ k p.1 p.2 := continuous_zonalKer _ _

/-- The kernel is continuous in the second variable. -/
theorem continuous_locKernel_right (a : ℝ) (φ : ℝ → ℝ) (k : ℕ) (x : Rn n) :
    Continuous fun y ↦ locKernel a φ k x y :=
  (continuous_locKernel a φ k).comp₂ continuous_const continuous_id

/-- An integral of polynomials of degree at most `N` is a polynomial of degree at most `N`. -/
private lemma integral_mul_mem_polySpace (hn : 1 ≤ n) (ha : 0 ≤ a) {N : ℕ}
    {G : Rn n → Rn n → ℝ} (hG : Continuous fun p : Rn n × Rn n ↦ G p.1 p.2)
    (hmem : ∀ y, (fun x ↦ G x y) ∈ polySpace n N) {q : Rn n → ℝ} (hq : Continuous q) :
    (fun x ↦ ∫ y, G x y * q y ∂ballMeasure n a) ∈ polySpace n N := by
  have hμ := isAdmissible_ballMeasure hn ha
  have := hμ.isFiniteMeasure
  obtain ⟨e, he⟩ := (hμ.isL2Space N).exists_isONB
  set c : Fin (Module.finrank ℝ (polySpace n N)) → Rn n → ℝ :=
    fun i y ↦ ∫ z, G z y * e i z ∂ballMeasure n a
  have hc : ∀ i, Continuous (c i) := fun i ↦ by
    have hei := continuous_of_mem_polySpace (he.mem i)
    have h : Continuous fun y ↦ ∫ z in closedBall 0 1, G z y * e i z ∂ballMeasure n a :=
      continuous_parametric_integral_of_continuous
        ((hG.comp continuous_swap).mul (hei.comp continuous_snd)) (isCompact_closedBall _ _)
    rwa [restrict_closedBall_ballMeasure] at h
  have e1 : (fun x ↦ ∫ y, G x y * q y ∂ballMeasure n a) =
      ∑ i, (∫ y, c i y * q y ∂ballMeasure n a) • e i := by
    funext x
    have h : ∀ y, G x y * q y = ∑ i, c i y * q y * e i x := fun y ↦ by
      rw [he.span _ (hmem y) x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ fun i _ ↦ (hμ.integrable ((hc i).fun_mul hq)).mul_const _]
    exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
  rw [e1]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (he.mem i)

/-- The kernel reproduces the polynomials of degree at most `k`: property (3). -/
theorem integral_locKernel_mul (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ) {k : ℕ}
    {p : Rn n → ℝ} (hp : p ∈ polySpace n k) (x : Rn n) :
    (ballMass n a)⁻¹ * ∫ y, locKernel a φ k x y * p y ∂ballMeasure n a = p x := by
  have h1 : ∀ j ≤ k, φ ((j : ℝ) / k) = 1 := fun j hj ↦
    hφ.eq_one _ (div_le_one_of_le₀ (by exact_mod_cast hj) k.cast_nonneg)
  have hmem : (fun x ↦ (ballMass n a)⁻¹ * ∫ y, locKernel a φ k x y * p y ∂ballMeasure n a) ∈
      polySpace n (2 * k) := by
    refine (polySpace n (2 * k)).smul_mem (ballMass n a)⁻¹
      (integral_mul_mem_polySpace hn ha (continuous_locKernel a φ k) (fun y ↦ ?_)
        (continuous_of_mem_polySpace hp))
    simp only [locKernel_comm a φ k _ y]
    exact locKernel_mem_polySpace a φ k y
  refine congrFun (eq_of_eqOn_ball hn ha hmem (polySpace_mono (by omega : k ≤ 2 * k) hp)
    fun z hz ↦ ?_) x
  exact integral_zonalKer_zonalSum hn ha (by omega) h1 hp hz

/-- The geometric mean of two sizes. -/
private lemma sqrt_ballSize_mul {k : ℕ} (hk : 1 ≤ k) (x y : Rn n) :
    √(ballSize n a k x * ballSize n a k y) =
      (k : ℝ) ^ ((n : ℝ) + 2 * a) / ((1 + k * height x) * (1 + k * height y)) ^ a := by
  have hx := height_nonneg x
  have hy := height_nonneg y
  have e : ∀ z : ℝ, 0 ≤ z → z ^ (2 * a) = (z ^ a) ^ 2 := fun z hz ↦ by
    rw [mul_comm, Real.rpow_mul hz, Real.rpow_two]
  rw [ballSize_eq a hk, ballSize_eq a hk, div_mul_div_comm, ← sq,
    ← Real.mul_rpow (by positivity) (by positivity), e _ (by positivity), ← div_pow,
    Real.sqrt_sq (by positivity)]

/-- The exponent `2 α + 2` of the estimates of the zonal sums is `n + 2 a`. -/
private lemma two_mul_ballParam_add_two (n : ℕ) (a : ℝ) :
    2 * ballParam n a + 2 = n + 2 * a := by
  unfold ballParam
  ring

/-- A polynomial composed with an affine map is integrable for `τ_a`. -/
private lemma integrable_eval_latMeasure (ha : 0 ≤ a) (g : ℝ[X]) (c d : ℝ) :
    Integrable (fun u ↦ g.eval (c + u * d)) (latMeasure a) := by
  have := isProbabilityMeasure_latMeasure ha
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun u ↦ g.eval (c + u * d)) (by fun_prop)
  exact .of_bound (by fun_prop) M ((ae_mem_latMeasure a).mono hM)

/-- The function of `u` that gives the decay of the kernels is integrable for `τ_a`. -/
private lemma integrable_inv_pow_latMeasure (ha : 0 ≤ a) {k : ℝ} (m : ℕ) {x y : Rn n}
    (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    Integrable (fun u ↦ ((1 + k ^ 2 * (1 - (⟪x, y⟫ + u * (height x * height y)))) ^ m)⁻¹)
      (latMeasure a) := by
  have := isProbabilityMeasure_latMeasure ha
  refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [ae_mem_latMeasure a] with u hu
  have h1 : 1 ≤ 1 + k ^ 2 * (1 - (⟪x, y⟫ + u * (height x * height y))) :=
    le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (by linarith [(inner_add_mul_height_mem hx hy hu).2]))
  rw [norm_inv, norm_pow, Real.norm_of_nonneg (by linarith)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)

/-- A bound of `g` on `[-1, 1]` with decay gives a bound of the kernel. -/
private lemma abs_zonalKer_le_integral (ha : 0 ≤ a) {g : ℝ[X]} {B k : ℝ} {m : ℕ}
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, |g.eval t| ≤ B / (1 + k ^ 2 * (1 - t)) ^ m) {x y : Rn n}
    (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) :
    |zonalKer a g x y| ≤ B * ∫ u,
      ((1 + k ^ 2 * (1 - (⟪x, y⟫ + u * (height x * height y)))) ^ m)⁻¹ ∂latMeasure a := by
  rw [zonalKer_eq_zonalAvg ha g hx hy, zonalAvg, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_inv_pow_latMeasure ha m hx hy).const_mul _) ?_
  filter_upwards [ae_mem_latMeasure a] with u hu
  exact hg _ (inner_add_mul_height_mem hx hy hu)

/-- The decay away from the diagonal: property (4), with the function `ballSize`. -/
theorem exists_abs_locKernel_le (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1, ∀ y ∈ closedBall (0 : Rn n) 1,
      |locKernel a φ k x y| ≤
        C * √(ballSize n a k x * ballSize n a k y) / (1 + k * ballDist x y) ^ γ := by
  obtain ⟨m, C₀, hC₀, hI⟩ := exists_integral_decay (n := n) ha γ
  obtain ⟨C₁, hC₁, hg⟩ :=
    exists_abs_eval_zonalSum_le (neg_half_le_ballParam hn ha) hφ 0 m
  refine ⟨C₁ * C₀, mul_pos hC₁ hC₀, fun k hk x hx y hy ↦ ?_⟩
  have hb := hg k (2 * k) hk (by omega)
  simp only [Nat.add_zero, two_mul_ballParam_add_two] at hb
  refine (abs_zonalKer_le_integral ha hb hx hy).trans ?_
  refine (mul_le_mul_of_nonneg_left (hI k hk x hx y hy) (by positivity)).trans_eq ?_
  rw [sqrt_ballSize_mul hk]
  ring

/-- The Lipschitz estimate: property (5), with the function `ballSize`. -/
theorem exists_abs_locKernel_sub_le (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ w ∈ closedBall (0 : Rn n) 1, ∀ y ∈ closedBall (0 : Rn n) 1,
      ∀ x ∈ closedBall (0 : Rn n) 1, ballDist x y ≤ 1 / k →
        |locKernel a φ k w x - locKernel a φ k w y| ≤
          C * (k * ballDist x y) * √(ballSize n a k w * ballSize n a k y) /
            (1 + k * ballDist w y) ^ γ := by
  have hα := neg_half_le_ballParam hn ha
  obtain ⟨m, C₀, hC₀, hI⟩ := exists_integral_decay (n := n) ha γ
  obtain ⟨C₁, hC₁, hg⟩ := exists_abs_eval_derivative_zonalSum_le hα hφ (m + 1)
  refine ⟨C₁ * 4 ^ (m + 2) * C₀, by positivity, fun k hk w hw y hy x hx hxy ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hρ := (ballDist_mem_Icc x y).1
  set g := zonalSum (ballParam n a) (fun j ↦ φ ((j : ℝ) / k)) (2 * k) with hgdef
  set K : ℝ := (k : ℝ) ^ ((n : ℝ) + 2 * a) with hK
  have e4 : (k : ℝ) ^ (2 * ballParam n a + 4) = K * (k : ℝ) ^ 2 := by
    rw [show 2 * ballParam n a + 4 = (2 * ballParam n a + 2) + (2 : ℕ) by push_cast; ring,
      Real.rpow_add_natCast hk0.ne', two_mul_ballParam_add_two]
  set B := C₁ * 4 ^ (m + 2) * ((k : ℝ) * ballDist x y) * K with hB
  have hB0 : 0 ≤ B := by positivity
  have hpt : ∀ᵐ u ∂latMeasure a,
      ‖g.eval (⟪w, x⟫ + u * (height w * height x)) -
          g.eval (⟪w, y⟫ + u * (height w * height y))‖ ≤
        B * ((1 + (k : ℝ) ^ 2 * (1 - (⟪w, y⟫ + u * (height w * height y)))) ^ m)⁻¹ := by
    filter_upwards [ae_mem_latMeasure a] with u hu
    have htx := inner_add_mul_height_mem hw hx hu
    have hty := inner_add_mul_height_mem hw hy hu
    set tx := ⟪w, x⟫ + u * (height w * height x) with htxdef
    set ty := ⟪w, y⟫ + u * (height w * height y) with htydef
    obtain ⟨hd, hlow⟩ := abs_sub_le_of_ballDist_le hk0 hw hx hy hxy hu htxdef htydef
    set q := 1 + (k : ℝ) ^ 2 * (1 - ty)
    have hq0 : 0 < q := by
      have := mul_nonneg (sq_nonneg (k : ℝ)) (by linarith [hty.2] : 0 ≤ 1 - ty)
      linarith
    have hsub : uIcc ty tx ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc hty htx
    have hder : ∀ ξ ∈ uIcc ty tx,
        ‖deriv (fun s ↦ g.eval s) ξ‖ ≤ C₁ * (K * (k : ℝ) ^ 2) / (q / 4) ^ (m + 1) := by
      intro ξ hξ
      rw [Polynomial.deriv, Real.norm_eq_abs]
      refine (hg k hk ξ (hsub hξ)).trans ?_
      rw [e4]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact pow_le_pow_left₀ (by positivity) (hlow ξ (by rwa [uIcc_comm])) _
    have hmv := (convex_uIcc ty tx).norm_image_sub_le_of_norm_deriv_le
      (f := fun s ↦ g.eval s) (fun s _ ↦ g.differentiableAt) hder left_mem_uIcc right_mem_uIcc
    refine hmv.trans ?_
    have hd' : ‖tx - ty‖ ≤ 4 * (k * ballDist x y) * q / k / k := by
      rw [Real.norm_eq_abs, le_div_iff₀ hk0, mul_comm]
      exact hd
    refine (mul_le_mul_of_nonneg_left hd' (by positivity)).trans_eq ?_
    rw [hB, div_pow, pow_succ q, pow_succ (4 : ℝ) (m + 1), pow_succ (4 : ℝ) m]
    field_simp
  have hL : locKernel a φ k w x - locKernel a φ k w y =
      ∫ u, (g.eval (⟪w, x⟫ + u * (height w * height x)) -
        g.eval (⟪w, y⟫ + u * (height w * height y))) ∂latMeasure a := by
    rw [integral_sub (integrable_eval_latMeasure ha _ _ _) (integrable_eval_latMeasure ha _ _ _),
      locKernel, locKernel, ← hgdef, zonalKer_eq_zonalAvg ha g hw hx,
      zonalKer_eq_zonalAvg ha g hw hy, zonalAvg, zonalAvg]
  rw [hL, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((integrable_inv_pow_latMeasure ha m hw hy).const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hI k hk w hw y hy) hB0).trans_eq ?_
  rw [sqrt_ballSize_mul hk, hB, ← hK]
  ring

/-- The decomposition `μ_a(𝔹)⁻¹ L_k = ∑ φ(i / k) e_i`, where `e_i = K_i - K_{i-1}` are the kernels
of the polynomials of degree `i` that are orthogonal to those of lower degree. It comes with the
properties of the `e_i`: they add up to `K_j`, are nonnegative on the diagonal and are
orthogonal. -/
private lemma exists_kernel_blocks (hn : 1 ≤ n) (ha : 0 ≤ a) {K : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ e : ℕ → Rn n → Rn n → ℝ, (∀ j x y, K j x y = ∑ i ∈ Finset.range (j + 1), e i x y) ∧
      (∀ (φ : ℝ → ℝ) (k : ℕ) (x y : Rn n), (ballMass n a)⁻¹ * locKernel a φ k x y =
        ∑ i ∈ Finset.range (2 * k + 1), φ ((i : ℝ) / k) * e i x y) ∧
      (∀ i x, e i x ∈ polySpace n i) ∧ (∀ i x, 0 ≤ e i x x) ∧
      (∀ i j x, ∫ y, e i x y * e j x y ∂ballMeasure n a = if i = j then e i x x else 0) := by
  have hμ := isAdmissible_ballMeasure hn ha
  set e : ℕ → Rn n → Rn n → ℝ := fun i x y ↦ (ballMass n a)⁻¹ *
    (zonalDim (ballParam n a) i * zonalKer a (zonal (ballParam n a) i) x y) with he
  have hsum : ∀ (b : ℕ → ℝ) (N : ℕ) (x y : Rn n),
      (ballMass n a)⁻¹ * zonalKer a (zonalSum (ballParam n a) b N) x y =
        ∑ i ∈ Finset.range (N + 1), b i * e i x y := by
    intro b N x y
    rw [zonalSum, zonalKer_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [he]; ring
  have hKsum : ∀ j x y, K j x y = ∑ i ∈ Finset.range (j + 1), e i x y := by
    intro j x y
    rw [(hK j).eq_zonalKer hn ha, hsum]
    simp only [one_mul]
  have hmem : ∀ i x, e i x ∈ polySpace n i := fun i x ↦
    (polySpace n i).smul_mem (ballMass n a)⁻¹ ((polySpace n i).smul_mem _
      (zonalKer_mem_polySpace a (natDegree_zonal_le _ i) x))
  have hint : ∀ {i j : ℕ} {f g : Rn n → ℝ}, f ∈ polySpace n i → g ∈ polySpace n j →
      Integrable (fun y ↦ f y * g y) (ballMeasure n a) := fun hf hg ↦
    hμ.integrable ((continuous_of_mem_polySpace hf).fun_mul (continuous_of_mem_polySpace hg))
  -- `e i` reproduces itself and is orthogonal to the polynomials of lower degree
  have hsucc : ∀ i x y, e (i + 1) x y = K (i + 1) x y - K i x y := fun i x y ↦ by
    rw [hKsum, hKsum, Finset.sum_range_succ _ (i + 1), add_sub_cancel_left]
  have horth : ∀ (i : ℕ) x {j : ℕ} {f : Rn n → ℝ}, f ∈ polySpace n j → j < i →
      ∫ y, e i x y * f y ∂ballMeasure n a = 0 := by
    intro i x j f hf hji
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    have hfl : f ∈ polySpace n l := polySpace_mono (by omega) hf
    have hfl' : f ∈ polySpace n (l + 1) := polySpace_mono (by omega) hf
    simp only [hsucc, sub_mul]
    rw [integral_sub (hint ((hK _).mem x) hf) (hint ((hK _).mem x) hf),
      (hK _).reproducing f hfl' x, (hK _).reproducing f hfl x, sub_self]
  have hself : ∀ i x, ∫ y, e i x y * e i x y ∂ballMeasure n a = e i x x := by
    intro i x
    cases i with
    | zero =>
      have h0 : ∀ y, e 0 x y = K 0 x y := fun y ↦ by rw [hKsum, Finset.sum_range_one]
      simp only [h0]
      exact (hK 0).reproducing _ ((hK 0).mem x) x
    | succ l =>
      have h : ∀ y, e (l + 1) x y * e (l + 1) x y =
          K (l + 1) x y * e (l + 1) x y - e (l + 1) x y * K l x y := fun y ↦ by
        nth_rw 1 [hsucc]; ring
      simp only [h]
      rw [integral_sub (hint ((hK _).mem x) (hmem _ x)) (hint (hmem _ x) ((hK _).mem x)),
        (hK _).reproducing _ (hmem _ x) x, horth _ x ((hK l).mem x) l.lt_succ_self, sub_zero]
  have hd : ∀ i x, 0 ≤ e i x x := fun i x ↦ by
    rw [← hself]
    exact integral_nonneg fun y ↦ mul_self_nonneg _
  refine ⟨e, hKsum, fun φ k x y ↦ hsum _ _ x y, hmem, hd, fun i j x ↦ ?_⟩
  split_ifs with h
  · subst h; exact hself i x
  rcases lt_or_gt_of_ne h with h | h
  · simp only [mul_comm (e i x _)]
    exact horth j x (hmem i x) h
  · exact horth i x (hmem j x) h

/-- A sum of nonnegative terms with weights in `[0, 1]` that are `1` up to `k` lies between the sum
up to `k` and the whole sum. -/
private lemma sum_le_sum_mul_le_sum {c d : ℕ → ℝ} {k N : ℕ} (hkN : k ≤ N) (hd : ∀ i, 0 ≤ d i)
    (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1) (h1 : ∀ i ≤ k, c i = 1) :
    ∑ i ∈ Finset.range (k + 1), d i ≤ ∑ i ∈ Finset.range (N + 1), c i * d i ∧
      ∑ i ∈ Finset.range (N + 1), c i * d i ≤ ∑ i ∈ Finset.range (N + 1), d i := by
  refine ⟨?_, Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (hd i) (hc i).2⟩
  have e : ∑ i ∈ Finset.range (k + 1), d i = ∑ i ∈ Finset.range (k + 1), c i * d i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [h1 i (Finset.mem_range_succ_iff.1 hi), one_mul]
  rw [e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun i _ _ ↦ mul_nonneg (hc i).1 (hd i)

/-- The kernels on the diagonal: `β_k ≤ μ_a(𝔹)⁻¹ L_k^a(x, x) ≤ β_{2k}`. -/
theorem diag_le_locKernel_le_diag (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel (ballMeasure n a) K) (k : ℕ) (x : Rn n) :
    K k x x ≤ (ballMass n a)⁻¹ * locKernel a φ k x x ∧
      (ballMass n a)⁻¹ * locKernel a φ k x x ≤ K (2 * k) x x := by
  obtain ⟨e, hKe, hL, -, hd, -⟩ := exists_kernel_blocks hn ha hK
  rw [hKe, hKe, hL]
  exact sum_le_sum_mul_le_sum (by omega) (hd · x) (fun i ↦ hφ.mem_Icc _) fun i hi ↦
    hφ.eq_one _ (div_le_one_of_le₀ (by exact_mod_cast hi) k.cast_nonneg)

/-- The norm of `L_k^a(x, ·)`, as in the proof of Theorem 7:
`β_k ≤ μ_a(𝔹)⁻² ‖L_k^a(x, ·)‖² ≤ β_{2k}`. -/
theorem diag_le_integral_locKernel_sq_le_diag (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel (ballMeasure n a) K) (k : ℕ) (x : Rn n) :
    K k x x ≤ (ballMass n a)⁻¹ ^ 2 * ∫ y, locKernel a φ k x y ^ 2 ∂ballMeasure n a ∧
      (ballMass n a)⁻¹ ^ 2 * ∫ y, locKernel a φ k x y ^ 2 ∂ballMeasure n a ≤ K (2 * k) x x := by
  obtain ⟨e, hKe, hL, hmem, hd, horth⟩ := exists_kernel_blocks hn ha hK
  have hμ := isAdmissible_ballMeasure hn ha
  have hint : ∀ i j, Integrable (fun y ↦ e i x y * e j x y) (ballMeasure n a) := fun i j ↦
    hμ.integrable ((continuous_of_mem_polySpace (hmem i x)).fun_mul
      (continuous_of_mem_polySpace (hmem j x)))
  have hsq : (ballMass n a)⁻¹ ^ 2 * ∫ y, locKernel a φ k x y ^ 2 ∂ballMeasure n a =
      ∑ i ∈ Finset.range (2 * k + 1), φ ((i : ℝ) / k) ^ 2 * e i x x := by
    rw [← integral_const_mul]
    simp only [← mul_pow, hL, sq (∑ _ ∈ _, _), Finset.sum_mul_sum]
    simp only [fun (i j : ℕ) (y : Rn n) ↦
      mul_mul_mul_comm (φ ((i : ℝ) / k)) (e i x y) (φ ((j : ℝ) / k)) (e j x y)]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
    simp only [integral_const_mul, horth, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left hi, sq]
  rw [hKe, hKe, hsq]
  refine sum_le_sum_mul_le_sum (by omega) (hd · x) (fun i ↦ ?_) fun i hi ↦ ?_
  · exact ⟨sq_nonneg _, pow_le_one₀ (hφ.mem_Icc _).1 (hφ.mem_Icc _).2⟩
  · rw [hφ.eq_one _ (div_le_one_of_le₀ (by exact_mod_cast hi) k.cast_nonneg), one_pow]

/-- The kernel of a square is nonnegative on the ball. -/
private lemma zonalKer_sq_nonneg (ha : 0 ≤ a) (G : ℝ[X]) {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) : 0 ≤ zonalKer a (G ^ 2) x y := by
  rw [zonalKer_eq_zonalAvg ha _ hx hy]
  exact integral_nonneg fun u ↦ by simp only [eval_pow]; exact sq_nonneg _

/-- The lower estimate of `T_{G²}(x, x)`, if `G` is large near `1`. -/
private lemma le_zonalKer_sq_self (ha : 0 ≤ a) {x : Rn n} (hx : x ∈ closedBall 0 1) {j : ℝ}
    (hj : 0 < j) {G : ℝ[X]} {c J δ c' : ℝ} (hcJ : 0 ≤ c * J) (hδ : 0 < δ)
    (hlow : ∀ t ∈ Icc (-1 : ℝ) 1, j ^ 2 * (1 - t) ≤ δ → c * J ≤ G.eval t)
    (hτ : ∀ s ∈ Ioc (0 : ℝ) 1, c' * s ^ a ≤ (latMeasure a).real (Icc (1 - s) 1)) :
    (c * J) ^ 2 * (c' * min δ 1 ^ a) / (1 + j * height x) ^ (2 * a) ≤
      zonalKer a (G ^ 2) x x := by
  have := isProbabilityMeasure_latMeasure ha
  have hh := height_nonneg x
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  set X : ℝ := 1 + j * height x with hX
  have hX1 : 1 ≤ X := le_add_of_nonneg_right (by positivity)
  have hX0 : 0 < X := by linarith
  set s : ℝ := δ' / X ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    exact (min_le_right _ _).trans (one_le_pow₀ hX1)
  have hsa : s ^ a = δ' ^ a / X ^ (2 * a) := by
    rw [hs, Real.div_rpow hδ'.le (by positivity), Real.rpow_mul hX0.le, Real.rpow_two]
  have hint := integrable_eval_latMeasure ha (G ^ 2) ⟪x, x⟫ (height x * height x)
  have h1 : ∫ u in Icc (1 - s) 1, (c * J) ^ 2 ∂latMeasure a ≤
      ∫ u in Icc (1 - s) 1, (G ^ 2).eval (⟪x, x⟫ + u * (height x * height x)) ∂latMeasure a := by
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
      measurableSet_Icc fun u hu ↦ ?_
    have hu' : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    rw [eval_pow]
    refine pow_le_pow_left₀ hcJ (hlow _ (inner_add_mul_height_mem hx hx hu') ?_) 2
    have e : 1 - (⟪x, x⟫ + u * (height x * height x)) = (1 - u) * height x ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      linear_combination -(height_sq hx)
    have h2 : (1 - u) * height x ^ 2 ≤ s * height x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hu.1]) (sq_nonneg _)
    have h3 : j ^ 2 * height x ^ 2 ≤ X ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [hX]; linarith) 2
    rw [e]
    calc j ^ 2 * ((1 - u) * height x ^ 2)
        ≤ j ^ 2 * (s * height x ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = s * (j ^ 2 * height x ^ 2) := by ring
      _ ≤ s * X ^ 2 := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = δ' := by rw [hs]; field_simp
      _ ≤ δ := min_le_left _ _
  have h4 : ∫ u in Icc (1 - s) 1, (G ^ 2).eval (⟪x, x⟫ + u * (height x * height x))
      ∂latMeasure a ≤ zonalKer a (G ^ 2) x x := by
    rw [zonalKer_eq_zonalAvg ha _ hx hx]
    refine setIntegral_le_integral hint (.of_forall fun u ↦ ?_)
    simp only [eval_pow]
    exact sq_nonneg _
  refine le_trans ?_ (h1.trans h4)
  rw [setIntegral_const, smul_eq_mul]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hτ s ⟨hs0, hs1⟩) (sq_nonneg _))
  rw [hsa]
  ring

/-- The upper estimate of `T_{G²}(x, y)`, if `G` decays away from `1`. -/
private lemma zonalKer_sq_le (ha : 0 ≤ a) {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) {j : ℝ} (hj : 0 < j) {G : ℝ[X]} {B C : ℝ} {m : ℕ}
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, |G.eval t| ≤ B / (1 + j ^ 2 * (1 - t)) ^ m)
    (hI : ∫ u, ((1 + j ^ 2 * (1 - (⟪x, y⟫ + u * (height x * height y)))) ^ m)⁻¹ ∂latMeasure a ≤
      C / (((1 + j * height x) * (1 + j * height y)) ^ a * (1 + j * ballDist x y) ^ a))
    (hC : 0 ≤ C) :
    zonalKer a (G ^ 2) x y ≤ B ^ 2 * (C / (1 + j * height x) ^ (2 * a)) := by
  have hh := height_nonneg x
  have hy0 := height_nonneg y
  set X : ℝ := 1 + j * height x
  have hX0 : 0 < X := by positivity
  have hq : ∀ t ∈ Icc (-1 : ℝ) 1, |(G ^ 2).eval t| ≤ B ^ 2 / (1 + j ^ 2 * (1 - t)) ^ m := by
    intro t ht
    have h1 : 1 ≤ 1 + j ^ 2 * (1 - t) :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by linarith [ht.2]))
    rw [eval_pow, abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hb t ht) 2).trans ?_
    rw [div_pow, ← pow_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (by linarith) _)
      (pow_le_pow_right₀ h1 (by omega))
  refine (le_abs_self _).trans ((abs_zonalKer_le_integral ha hq hx hy).trans ?_)
  refine mul_le_mul_of_nonneg_left (hI.trans ?_) (sq_nonneg _)
  have hslow := one_add_mul_height_le hj.le hx hy
  have hρ := (ballDist_mem_Icc x y).1
  have h2 : X ^ (2 * a) ≤ ((X * (1 + j * height y)) ^ a) * (1 + j * ballDist x y) ^ a := by
    rw [← Real.mul_rpow (by positivity) (by positivity), mul_assoc,
      Real.mul_rpow hX0.le (by positivity), two_mul, Real.rpow_add hX0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX0.le hslow ha)
      (Real.rpow_nonneg hX0.le _)
  exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hX0 _) h2

/-- The integral of `T_{G²}(x, ·)` for a cut-off sum `G`. -/
private lemma integral_zonalKer_sq_le (hn : 1 ≤ n) (ha : 0 ≤ a) {x : Rn n}
    (hx : x ∈ closedBall 0 1) {b : ℕ → ℝ} (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) {N : ℕ} {B : ℝ}
    (hB : (zonalSum (ballParam n a) b N).eval 1 ≤ B) :
    ∫ y, zonalKer a (zonalSum (ballParam n a) b N ^ 2) x y ∂ballMeasure n a ≤
      ballMass n a * B := by
  have hα := neg_half_le_ballParam hn ha
  have hM := ballMass_pos hn ha
  have h0 : -1 < ballParam n a := by linarith
  have hJ := (jacobiMeasure_real_univ_pos h0 h0).ne'
  obtain ⟨Q, hQk, hQ1, hQ⟩ :=
    exists_integral_mul_zonalKer hn ha (const_mem_polySpace (n := n) 1 0) hx
  have hQ' : Q = 1 := by
    have h := eq_C_of_natDegree_le_zero hQk
    rw [h, eval_C] at hQ1
    rw [h, hQ1, map_one]
  have h := hQ (zonalSum (ballParam n a) b N ^ 2)
  simp only [mul_one, hQ', eval_one, eval_pow] at h
  rw [integral_zonalSum_sq hα, inv_mul_cancel_left₀ hJ, inv_mul_eq_iff_eq_mul₀ hM.ne'] at h
  rw [h]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hB) hM.le
  rw [zonalSum, eval_finsetSum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [eval_mul, eval_C, eval_one_zonal hα, mul_one]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (hb i).1 (hb i).2 two_ne_zero)
    (zonalDim_pos hα i).le

/-- The lower estimate of Proposition 4 for the degrees `k ≥ 4`: the test polynomial is
`T_{G²}(x, ·)`, where `G` is a cut-off sum of degree about `k / 4`. -/
private lemma exists_le_diag_of_four_le (hn : 1 ≤ n) (ha : 0 ≤ a)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ c : ℝ, 0 < c ∧ ∀ j k : ℕ, 1 ≤ j → 4 * j ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      c * ((j : ℝ) ^ ((n : ℝ) + 2 * a) / (1 + j * height x) ^ (2 * a)) ≤ K k x x := by
  have hα := neg_half_le_ballParam hn ha
  have hμ := isAdmissible_ballMeasure hn ha
  have hM := ballMass_pos hn ha
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨m, C₀, hC₀, hI⟩ := exists_integral_decay (n := n) ha a
  obtain ⟨C₁, hC₁, hg⟩ := exists_abs_eval_zonalSum_le hα hφ 0 m
  obtain ⟨C₂, hC₂, hg0⟩ := exists_abs_eval_zonalSum_le hα hφ 0 0
  obtain ⟨c₃, δ, hc₃, hδ, hlow⟩ := exists_le_eval_zonalSum hα hφ
  obtain ⟨c₄, hc₄, hτ⟩ := exists_le_latMeasure_real ha
  set δ' := min δ 1
  set c₅ := c₃ ^ 2 * (c₄ * δ' ^ a) with hc₅
  set C₅ := C₁ ^ 2 * C₀ with hC₅
  have hc₅0 : 0 < c₅ := by positivity
  have hC₅0 : 0 < C₅ := by positivity
  refine ⟨c₅ ^ 2 / (C₅ * (ballMass n a * C₂)), by positivity, fun j k hj hjk x hx ↦ ?_⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hh := height_nonneg x
  set G := zonalSum (ballParam n a) (fun i ↦ φ ((i : ℝ) / j)) (2 * j) with hG
  have hb := hg j (2 * j) hj (by omega)
  have hb0 := hg0 j (2 * j) hj (by omega)
  simp only [Nat.add_zero, two_mul_ballParam_add_two, ← hG] at hb hb0
  have hlow' := hlow j hj
  simp only [two_mul_ballParam_add_two, ← hG] at hlow'
  set J : ℝ := (j : ℝ) ^ ((n : ℝ) + 2 * a)
  have hJ0 : 0 < J := Real.rpow_pos_of_pos hj0 _
  set X : ℝ := 1 + j * height x
  have hX1 : 1 ≤ X := le_add_of_nonneg_right (by positivity)
  have hX0 : 0 < X := by linarith
  set Z : ℝ := J ^ 2 / X ^ (2 * a) with hZ
  have hZ0 : 0 < Z := div_pos (pow_pos hJ0 _) (Real.rpow_pos_of_pos hX0 _)
  set p : Rn n → ℝ := zonalKer a (G ^ 2) x
  have hdeg : (G ^ 2).natDegree ≤ k := by
    have h : G.natDegree ≤ 2 * j := natDegree_zonalSum_le _ _ _
    exact natDegree_pow_le.trans (by omega)
  have hpmem : p ∈ polySpace n k := zonalKer_mem_polySpace a hdeg x
  have hpc : Continuous p := continuous_of_mem_polySpace hpmem
  have hp0 : ∀ y ∈ closedBall (0 : Rn n) 1, 0 ≤ p y := fun y hy ↦ zonalKer_sq_nonneg ha G hx hy
  have hpx : c₅ * Z ≤ p x := by
    refine le_of_eq_of_le ?_ (le_zonalKer_sq_self ha hx hj0 (G := G) (c := c₃) (J := J) (δ := δ)
      (by positivity) hδ hlow' hτ)
    rw [hc₅, hZ]
    ring
  have hsup : ∀ y ∈ closedBall (0 : Rn n) 1, p y ≤ C₅ * Z := fun y hy ↦ by
    refine (zonalKer_sq_le ha hx hy hj0 (G := G) (B := C₁ * J) hb (hI j hj x hx y hy)
      hC₀.le).trans_eq ?_
    rw [hC₅, hZ]
    ring
  have hpint : ∫ y, p y ∂ballMeasure n a ≤ ballMass n a * (C₂ * J) := by
    refine integral_zonalKer_sq_le hn ha hx (b := fun i ↦ φ ((i : ℝ) / j))
      (fun i ↦ hφ.mem_Icc _) (N := 2 * j) ?_
    have h1 := hb0 1 (by norm_num)
    rw [pow_zero, div_one] at h1
    exact (le_abs_self _).trans h1
  have hsq : ∫ y, p y ^ 2 ∂ballMeasure n a ≤ C₅ * Z * (ballMass n a * (C₂ * J)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpint (mul_nonneg hC₅0.le hZ0.le))
    rw [← integral_const_mul]
    refine integral_mono_ae (hμ.integrable (hpc.pow 2))
      (hμ.integrable (continuous_const.mul hpc)) ?_
    filter_upwards [ae_mem_ball_ballMeasure n a] with y hy
    have hy' := ball_subset_closedBall hy
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hsup y hy') (hp0 y hy')
  -- the extremal property
  have hext := (hK k).sq_le (hμ.isL2Space k) hpmem x
  have hKnn := (hK k).diag_nonneg x
  have h1 : (c₅ * Z) ^ 2 ≤ K k x x * (C₅ * Z * (ballMass n a * (C₂ * J))) :=
    (pow_le_pow_left₀ (mul_nonneg hc₅0.le hZ0.le) hpx 2).trans
      (hext.trans (mul_le_mul_of_nonneg_left hsq hKnn))
  have e : J / X ^ (2 * a) = Z / J := by rw [hZ]; field_simp
  rw [e, div_mul_div_comm, div_le_iff₀ (mul_pos (mul_pos hC₅0 (mul_pos hM hC₂)) hJ0)]
  refine le_of_mul_le_mul_right ?_ hZ0
  linear_combination h1

/-- **Proposition 4**, with the function `ballSize`. -/
theorem exists_diag_bounds_ball (hn : 1 ≤ n) (ha : 0 ≤ a) {K : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      C⁻¹ * ballSize n a k x ≤ K k x x ∧ K k x x ≤ C * ballSize n a k x := by
  have hμ := isAdmissible_ballMeasure hn ha
  have hM := ballMass_pos hn ha
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨C₁, hC₁, hdecay⟩ := exists_abs_locKernel_le hn ha hφ 0
  obtain ⟨c, hc, hlow⟩ := exists_le_diag_of_four_le hn ha hK
  set s : ℝ := (n : ℝ) + 2 * a with hs
  have hs0 : 0 ≤ s := by positivity
  set A := (ballMass n a)⁻¹ * C₁ with hA
  set B := (7 : ℝ) ^ s / c with hB
  set D := ballMass n a * 4 ^ s with hD
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hD0 : 0 < D := by positivity
  refine ⟨A + B + D, by positivity, fun k hk x hx ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hV := ballSize_pos a hk x
  have hh := height_nonneg x
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    have hKnn := (hK k).diag_nonneg x
    rcases lt_or_ge k 4 with h4 | h4
    · have h1 := (hK k).sq_le (hμ.isL2Space k) (const_mem_polySpace 1 k) x
      simp only [one_pow, integral_const, smul_eq_mul, mul_one, ← ballMass.eq_def] at h1
      have h2 : ballSize n a k x ≤ 4 ^ s := by
        rw [ballSize_eq a hk, ← hs]
        refine (div_le_self (by positivity) (Real.one_le_rpow
          (le_add_of_nonneg_right (by positivity)) (by positivity))).trans ?_
        exact Real.rpow_le_rpow hk0.le (by exact_mod_cast h4.le) hs0
      calc ballSize n a k x ≤ 4 ^ s * (K k x x * ballMass n a) :=
            h2.trans (le_mul_of_one_le_right (by positivity) h1)
        _ = D * K k x x := by rw [hD]; ring
        _ ≤ (A + B + D) * K k x x := mul_le_mul_of_nonneg_right (by linarith) hKnn
    · set j := k / 4
      have hj1 : 1 ≤ j := by omega
      have h1 := hlow j k hj1 (by omega) x hx
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
      have hjk : (j : ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
      have hkj : (k : ℝ) ≤ 7 * j := by exact_mod_cast (by omega : k ≤ 7 * j)
      have h2 : ballSize n a k x ≤
          7 ^ s * ((j : ℝ) ^ s / (1 + j * height x) ^ (2 * a)) := by
        rw [ballSize_eq a hk, ← hs, mul_div_assoc', ← Real.mul_rpow (by norm_num) hj0.le]
        refine div_le_div₀ (by positivity) (Real.rpow_le_rpow hk0.le hkj hs0)
          (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
        have := mul_le_mul_of_nonneg_right hjk hh
        linarith
      calc ballSize n a k x ≤ B * (c * ((j : ℝ) ^ s / (1 + j * height x) ^ (2 * a))) := by
            refine h2.trans_eq ?_
            rw [hB]; field_simp
        _ ≤ B * K k x x := mul_le_mul_of_nonneg_left h1 hB0.le
        _ ≤ (A + B + D) * K k x x := mul_le_mul_of_nonneg_right (by linarith) hKnn
  · have h1 := (diag_le_locKernel_le_diag hn ha hφ hK k x).1
    have h2 := hdecay k hk x hx x hx
    rw [Real.rpow_zero, div_one, Real.sqrt_mul_self hV.le] at h2
    calc K k x x ≤ (ballMass n a)⁻¹ * locKernel a φ k x x := h1
      _ ≤ (ballMass n a)⁻¹ * (C₁ * ballSize n a k x) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) (inv_nonneg.2 hM.le)
      _ = A * ballSize n a k x := by rw [hA, mul_assoc]
      _ ≤ (A + B + D) * ballSize n a k x := mul_le_mul_of_nonneg_right (by linarith) hV.le

/-- The kernel near the diagonal: property (6), with the function `ballSize`. -/
theorem exists_locKernel_bounds_near (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      ∀ y ∈ closedBall (0 : Rn n) 1, ballDist x y ≤ ε / k →
        C⁻¹ * ballSize n a k y ≤ locKernel a φ k x y ∧
          locKernel a φ k x y ≤ C * ballSize n a k y := by
  have hμ := isAdmissible_ballMeasure hn ha
  have hM := ballMass_pos hn ha
  obtain ⟨K, hK, -⟩ := hμ.exists_isPolyKernel
  obtain ⟨C₄, hC₄, hdiag⟩ := exists_diag_bounds_ball hn ha hK
  obtain ⟨C₅, hC₅, hlip⟩ := exists_abs_locKernel_sub_le hn ha hφ 0
  obtain ⟨C₆, hC₆, hdecay⟩ := exists_abs_locKernel_le hn ha hφ 0
  set c := ballMass n a / C₄ with hc
  set ε := min 1 (c / (2 * C₅))
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hC5ε : C₅ * ε ≤ c / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₅.le).trans_eq ?_
    field_simp
  refine ⟨2 / c + C₆ + C₅, ε, by positivity, hε0, min_le_left _ _, fun k hk x hx y hy hxy ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hV := ballSize_pos a hk y
  have h1 : ballDist x y ≤ 1 / k := hxy.trans (by gcongr; exact min_le_left _ _)
  have hkρ : (k : ℝ) * ballDist x y ≤ ε := by
    rw [le_div_iff₀ hk0, mul_comm] at hxy
    exact hxy
  have hsub := hlip k hk y hy y hy x hx h1
  rw [Real.rpow_zero, div_one, Real.sqrt_mul_self hV.le] at hsub
  have hsub' : |locKernel a φ k y x - locKernel a φ k y y| ≤ C₅ * ε * ballSize n a k y :=
    hsub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkρ hC₅.le) hV.le)
  have hyy := hdecay k hk y hy y hy
  rw [Real.rpow_zero, div_one, Real.sqrt_mul_self hV.le] at hyy
  have hlow : c * ballSize n a k y ≤ locKernel a φ k y y := by
    have h2 := ((hdiag k hk y hy).1).trans (diag_le_locKernel_le_diag hn ha hφ hK k y).1
    have h3 := mul_le_mul_of_nonneg_left h2 hM.le
    rw [mul_inv_cancel_left₀ hM.ne'] at h3
    refine le_of_eq_of_le ?_ h3
    rw [hc]; ring
  have h4 := mul_le_mul_of_nonneg_right hC5ε hV.le
  have h5 := abs_le.1 hsub'
  have h6 := (le_abs_self _).trans hyy
  rw [locKernel_comm a φ k x y]
  constructor
  · have h7 : (2 / c + C₆ + C₅)⁻¹ ≤ c / 2 := by
      rw [show c / 2 = (2 / c)⁻¹ by rw [inv_div]]
      exact inv_anti₀ (by positivity) (by linarith)
    have h8 := mul_le_mul_of_nonneg_right h7 hV.le
    linarith [h5.1]
  · have h7 : C₅ * ε ≤ C₅ := mul_le_of_le_one_right hC₅.le (min_le_left _ _)
    have h8 := mul_le_mul_of_nonneg_right h7 hV.le
    have h9 : 0 ≤ 2 / c * ballSize n a k y := mul_nonneg (by positivity) hV.le
    linarith [h5.2]

end PolyInterp
