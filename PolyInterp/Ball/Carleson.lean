/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Volume
import PolyInterp.Hilbert.Density

/-!
# Separation and Carleson measures in the ball

The version of Theorem 5 for the measures `μ_a` (the observation after its proof), and Theorem 7.
See `blueprint/C_ball.md`.

## Implementation notes

* Sufficiency reproduces `p²` with the kernel of degree `2 k`, as in the paper.
* In the necessity of Theorem 7 the test function is `L_j(x, ·)` with `j = ⌊k / 2⌋`; for `k = 1`,
  where `j = 0`, it is the constant `1`.
* NOTEBOOK: after the sufficiency argument the paper says that "the necessity follows"; what that
  argument proves is the sufficiency.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ}

/-- The measure `μ_a` is carried by the closed ball. -/
private lemma restrict_ballMeasure (n : ℕ) (a : ℝ) :
    (ballMeasure n a).restrict (closedBall 0 1) = ballMeasure n a :=
  Measure.restrict_eq_self_of_ae_mem
    ((ae_mem_ball_ballMeasure n a).mono fun _ hx ↦ ball_subset_closedBall hx)

/-- The sizes of two degrees `j ≤ k ≤ r j` are comparable. -/
private lemma ballSize_le_rpow_mul (ha : 0 ≤ a) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {r : ℝ}
    (hr : (k : ℝ) ≤ r * j) (x : Rn n) :
    ballSize n a k x ≤ r ^ ((n : ℝ) + 2 * a) * ballSize n a j x := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hj.trans hjk
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hr1 : 1 ≤ r := le_of_mul_le_mul_right (by linarith) hj0
  have hr0 : 0 < r := by linarith
  have h0 : 0 ≤ height x := Real.sqrt_nonneg _
  have hden : height x + 1 / j ≤ r * (height x + 1 / k) := by
    have h1 : (1 : ℝ) / j ≤ r * (1 / k) := by
      rw [mul_one_div, div_le_div_iff₀ hj0 hk0, one_mul]
      exact hr
    have h2 : height x ≤ r * height x := le_mul_of_one_le_left h0 hr1
    rw [mul_add]
    exact add_le_add h2 h1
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

/-- Lemma B with exponent `1`: the integral of `V_k(y) (1 + k ρ(x, y))^{-γ}` is bounded. -/
private lemma exists_lintegral_ballSize_le (hn : 1 ≤ n) (ha : 0 ≤ a) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ≥ γ₀, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ x ∈ closedBall (0 : Rn n) 1,
        ∫⁻ y, ENNReal.ofReal (ballSize n a k y / (1 + k * ballDist x y) ^ γ) ∂ballMeasure n a ≤
          ENNReal.ofReal C := by
  obtain ⟨γ₀, hγ₀, h⟩ := (isLocalized_ball hn ha).exists_lintegral_le zero_le_one
  refine ⟨γ₀, hγ₀, fun γ hγ ↦ ?_⟩
  obtain ⟨C, hC, hI⟩ := h γ hγ
  refine ⟨C, hC, fun k hk x hx ↦ ?_⟩
  simpa only [restrict_ballMeasure, Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
    using hI k hk x hx

/-- A bound of the square of a continuous function by the kernel of Lemma B gives a bound of its
norm in `L²(μ_a)`. -/
private lemma exists_integral_sq_le (hn : 1 ≤ n) (ha : 0 ≤ a) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ≥ γ₀, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ x ∈ closedBall (0 : Rn n) 1, ∀ (g : Rn n → ℝ) (M : ℝ), Continuous g → 0 ≤ M →
        (∀ y ∈ closedBall (0 : Rn n) 1,
          g y ^ 2 ≤ M * (ballSize n a k y / (1 + k * ballDist x y) ^ γ)) →
          ∫ y, g y ^ 2 ∂ballMeasure n a ≤ M * C := by
  obtain ⟨γ₀, hγ₀, h⟩ := exists_lintegral_ballSize_le hn ha
  refine ⟨γ₀, hγ₀, fun γ hγ ↦ ?_⟩
  obtain ⟨C, hC, hI⟩ := h γ hγ
  refine ⟨C, hC, fun k hk x hx g M hg hM hle ↦ ?_⟩
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM hC.le),
    ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ g y ^ 2) (hμ.integrable (hg.pow 2))
      (Eventually.of_forall fun y ↦ sq_nonneg (g y)), ENNReal.ofReal_mul hM]
  refine le_trans ?_ (mul_le_mul_right (hI k hk x hx) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_mem_ball_ballMeasure n a).mono fun y hy ↦ ?_)
  rw [← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal (hle y (ball_subset_closedBall hy))

/-- The kernel is continuous in the second variable. -/
private lemma continuous_locKernel_right (a : ℝ) (φ : ℝ → ℝ) (k : ℕ) (x : Rn n) :
    Continuous fun y ↦ locKernel a φ k x y := by
  have h := (continuous_locKernel (n := n) a φ k).comp
    (continuous_const.prodMk continuous_id : Continuous fun y : Rn n ↦ (x, y))
  simpa only [Function.comp_def, id] using h

/-- **Separation** in the ball with the measure `μ_a`. -/
theorem IsRieszFischer.exists_separated_ball (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {Λ : ℕ → Finset (Rn n)}
    (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1) (hΛ : IsRieszFischer (ballMeasure n a) K Λ) :
    ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → (Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / k ≤ ballDist x y := by
  classical
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  have hm : 0 < (ballMass n a)⁻¹ := inv_pos.2 (ballMass_pos hn ha)
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨Cp, hCp, hint⟩ := hΛ.exists_interpolant hμ hK
  obtain ⟨γ₀, hγ₀, hI⟩ := exists_integral_sq_le (n := n) hn ha
  obtain ⟨Cs, hCs, hsub⟩ := exists_abs_locKernel_sub_le hn ha hφ γ₀
  obtain ⟨CI, hCI, hI'⟩ := hI (2 * γ₀) (by linarith)
  obtain ⟨Cd, hCd, hdiag⟩ := exists_diag_bounds_ball hn ha hK
  set E : ℝ := (ballMass n a)⁻¹ ^ 2 * (Cs ^ 2 * 2 ^ (2 * a) * Cd * CI) * Cp with hE
  have hE0 : 0 < E := by positivity
  refine ⟨min 1 (√E)⁻¹, lt_min one_pos (inv_pos.2 (Real.sqrt_pos.2 hE0)),
    fun k hk b hb c hc hbc ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  change min 1 (√E)⁻¹ / k ≤ ballDist b c
  rw [div_le_iff₀ hk0, mul_comm]
  rcases le_or_gt (k * ballDist b c) 1 with hle | hlt
  swap
  · exact (min_le_left _ _).trans hlt.le
  have hbB := hΛB k hb
  have hcB := hΛB k hc
  have hbc' : ballDist b c ≤ 1 / k := (le_div_iff₀' hk0).2 hle
  have hρ : 0 ≤ k * ballDist b c := mul_nonneg hk0.le (ballDist_mem_Icc b c).1
  -- the polynomial that is `√β_k(b)` at `b` and vanishes at `c`
  obtain ⟨p, hp, hval, hnorm⟩ := hint k hk fun z ↦ if z = b then 1 else 0
  have hKb : 0 < K k b b := hK.diag_pos hμ k b
  have hpb : p b = √(K k b b) := by
    have h := hval b hb
    rwa [ite_eq_left rfl, div_eq_one_iff_eq (Real.sqrt_pos.2 hKb).ne'] at h
  have hpc : p c = 0 := by
    have h := hval c hc
    rw [ite_eq_right hbc.symm, div_eq_zero_iff] at h
    exact h.resolve_right (Real.sqrt_pos.2 (hK.diag_pos hμ k c)).ne'
  have hnorm' : ∫ x, p x ^ 2 ∂ballMeasure n a ≤ Cp := by
    refine hnorm.trans (le_of_eq ?_)
    simp [ite_pow, Finset.mem_coe.1 hb]
  have hpcont := continuous_of_mem_polySpace hp
  have hLcont := continuous_locKernel_right (n := n) a φ k
  set g : Rn n → ℝ := fun y ↦ locKernel a φ k b y - locKernel a φ k c y with hg
  have hgcont : Continuous g := (hLcont b).sub (hLcont c)
  have hrep : √(K k b b) = (ballMass n a)⁻¹ * ∫ y, g y * p y ∂ballMeasure n a := by
    have hi : ∀ z : Rn n, Integrable (fun y ↦ locKernel a φ k z y * p y) (ballMeasure n a) :=
      fun z ↦ hμ.integrable ((hLcont z).mul hpcont)
    simp only [hg, sub_mul]
    rw [integral_sub (hi b) (hi c), mul_sub, integral_locKernel_mul hn ha hφ hp,
      integral_locKernel_mul hn ha hφ hp, hpb, hpc, sub_zero]
  -- the norm of the difference of the kernels
  set M : ℝ := Cs ^ 2 * (k * ballDist b c) ^ 2 * ballSize n a k c with hM
  have hVc := ballSize_pos (n := n) a hk c
  have hg2 : ∫ y, g y ^ 2 ∂ballMeasure n a ≤ M * CI := by
    refine hI' k hk c hcB g M hgcont (by positivity) fun y hy ↦ ?_
    have h := hsub k hk y hy c hcB b hbB hbc'
    rw [locKernel_comm a φ k y b, locKernel_comm a φ k y c, ballDist_comm y c] at h
    have hVy := ballSize_pos (n := n) a hk y
    have hd : (0 : ℝ) < 1 + k * ballDist c y := by
      have := mul_nonneg hk0.le (ballDist_mem_Icc c y).1
      linarith
    refine (sq_le_sq.2 (h.trans (le_abs_self _))).trans_eq ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hVy.le hVc.le),
      ← Real.rpow_mul_natCast hd.le, Nat.cast_ofNat, mul_comm γ₀, hM]
    ring
  have hVcb : ballSize n a k c ≤ 2 ^ (2 * a) * (Cd * K k b b) := by
    have h1 := ballSize_le_mul (n := n) ha hk hbB hcB
    have h2 : ballSize n a k b ≤ Cd * K k b b := (inv_mul_le_iff₀ hCd).1 (hdiag k hk b hbB).1
    have h3 : (1 + k * ballDist b c) ^ (2 * a) ≤ 2 ^ (2 * a) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    rw [mul_comm (2 ^ (2 * a))]
    exact h1.trans (mul_le_mul h2 h3 (Real.rpow_nonneg (by linarith) _) (by positivity))
  have hcs := sq_integral_mul_le (ν := ballMeasure n a) (f := g) (g := p)
    ((memLp_two_iff_integrable_sq hgcont.aestronglyMeasurable).2 (hμ.integrable (hgcont.pow 2)))
    ((memLp_two_iff_integrable_sq hpcont.aestronglyMeasurable).2 (hμ.integrable (hpcont.pow 2)))
  have hkey : K k b b ≤ E * (k * ballDist b c) ^ 2 * K k b b := by
    have hp0 : 0 ≤ ∫ x, p x ^ 2 ∂ballMeasure n a := integral_nonneg fun x ↦ sq_nonneg _
    calc K k b b = √(K k b b) ^ 2 := (Real.sq_sqrt hKb.le).symm
      _ = (ballMass n a)⁻¹ ^ 2 * (∫ y, g y * p y ∂ballMeasure n a) ^ 2 := by rw [hrep, mul_pow]
      _ ≤ (ballMass n a)⁻¹ ^ 2 * ((M * CI) * Cp) := by
          gcongr
          exact hcs.trans (mul_le_mul hg2 hnorm' hp0 (by positivity))
      _ ≤ (ballMass n a)⁻¹ ^ 2 * ((Cs ^ 2 * (k * ballDist b c) ^ 2 *
            (2 ^ (2 * a) * (Cd * K k b b)) * CI) * Cp) := by
          rw [hM]
          gcongr
      _ = E * (k * ballDist b c) ^ 2 * K k b b := by rw [hE]; ring
  have h1 : 1 ≤ E * (k * ballDist b c) ^ 2 :=
    le_of_mul_le_mul_right (by rwa [one_mul]) hKb
  refine (min_le_right _ _).trans ?_
  rw [inv_le_iff_one_le_mul₀' (Real.sqrt_pos.2 hE0)]
  refine (one_le_sq_iff₀ (mul_nonneg (Real.sqrt_nonneg _) hρ)).1 ?_
  rwa [mul_pow, Real.sq_sqrt hE0.le]

/-- A polynomial of degree at most `k` is bounded at a point by its integral against the kernel
`V_k(x) (1 + k ρ(x, y))^{-γ}`: reproduce `p²` with the kernel of degree `2 k`. -/
private lemma exists_sq_le_lintegral (hn : 1 ≤ n) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ x ∈ closedBall (0 : Rn n) 1,
      ENNReal.ofReal (p x ^ 2) ≤
        ∫⁻ y, ENNReal.ofReal (ballSize n a k x / (1 + k * ballDist x y) ^ γ) *
          (ENNReal.ofReal D * ENNReal.ofReal (p y ^ 2)) ∂ballMeasure n a := by
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  have hm : 0 < (ballMass n a)⁻¹ := inv_pos.2 (ballMass_pos hn ha)
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨C, hC, hdec⟩ := exists_abs_locKernel_le hn ha hφ (γ + a)
  set D : ℝ := (ballMass n a)⁻¹ * C * 2 ^ ((n : ℝ) + 2 * a) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D, hD0, fun k hk p hp x hx ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : 1 ≤ 2 * k := by omega
  have hp2 : (fun y ↦ p y ^ 2) ∈ polySpace n (2 * k) := by
    simpa only [sq, two_mul] using mul_mem_polySpace hp hp
  have hpcont := continuous_of_mem_polySpace hp
  have hLcont := continuous_locKernel_right a φ (2 * k) x
  set F : Rn n → ℝ := fun y ↦
    ballSize n a k x / (1 + k * ballDist x y) ^ γ * (D * p y ^ 2) with hF
  have hbase : ∀ y : Rn n, (0 : ℝ) < 1 + k * ballDist x y := fun y ↦ by
    have := mul_nonneg hk0.le (ballDist_mem_Icc x y).1
    linarith
  have hFcont : Continuous F := by
    have hρ : Continuous fun y ↦ ballDist x y := by
      unfold ballDist
      fun_prop
    have hden : Continuous fun y ↦ (1 + k * ballDist x y) ^ γ :=
      (continuous_const.add (continuous_const.mul hρ)).rpow_const fun _ ↦ Or.inr hγ
    rw [hF]
    exact (continuous_const.div hden fun y ↦ (Real.rpow_pos_of_pos (hbase y) _).ne').mul
      (continuous_const.mul (hpcont.pow 2))
  have hF0 : ∀ y, 0 ≤ F y := fun y ↦ by
    have := ballSize_pos (n := n) a hk x
    have := Real.rpow_pos_of_pos (hbase y) γ
    positivity
  have hpt : ∀ y ∈ closedBall (0 : Rn n) 1,
      (ballMass n a)⁻¹ * (locKernel a φ (2 * k) x y * p y ^ 2) ≤ F y := by
    intro y hy
    set t : ℝ := 1 + (2 * k : ℕ) * ballDist x y with ht
    have hρ := (ballDist_mem_Icc x y).1
    have ht0 : 0 < t := by positivity
    have hsize : √(ballSize n a (2 * k) x * ballSize n a (2 * k) y) ≤
        ballSize n a (2 * k) x * t ^ a := by
      have hVx := ballSize_pos (n := n) a h2k x
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      refine (mul_le_mul_of_nonneg_left (ballSize_le_mul ha h2k hx hy) hVx.le).trans_eq ?_
      rw [← ht, mul_pow, ← Real.rpow_mul_natCast ht0.le, Nat.cast_ofNat, mul_comm a, sq]
      ring
    have hV2 : ballSize n a (2 * k) x ≤ 2 ^ ((n : ℝ) + 2 * a) * ballSize n a k x :=
      ballSize_le_rpow_mul ha hk (by omega) (by push_cast; rfl) x
    have ht1 : (1 + k * ballDist x y) ^ γ ≤ t ^ γ := by
      refine Real.rpow_le_rpow (hbase y).le ?_ hγ
      rw [ht]
      gcongr
      exact_mod_cast (by omega : k ≤ 2 * k)
    have hL : locKernel a φ (2 * k) x y ≤
        C * (2 ^ ((n : ℝ) + 2 * a) * ballSize n a k x) / (1 + k * ballDist x y) ^ γ := by
      have hVk := ballSize_pos (n := n) a hk x
      have := Real.rpow_pos_of_pos (hbase y) γ
      refine (le_abs_self _).trans ((hdec (2 * k) h2k x hx y hy).trans ?_)
      rw [← ht, Real.rpow_add ht0]
      calc C * √(ballSize n a (2 * k) x * ballSize n a (2 * k) y) / (t ^ γ * t ^ a)
          ≤ C * (ballSize n a (2 * k) x * t ^ a) / (t ^ γ * t ^ a) := by gcongr
        _ = C * ballSize n a (2 * k) x / t ^ γ := by
            rw [← mul_assoc, mul_div_mul_right _ _ (Real.rpow_pos_of_pos ht0 a).ne']
        _ ≤ _ := by gcongr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (sq_nonneg _))
      hm.le).trans_eq ?_
    simp only [hF, hD]
    ring
  have hreal : p x ^ 2 ≤ ∫ y, F y ∂ballMeasure n a := by
    rw [← integral_locKernel_mul hn ha hφ hp2 x, ← integral_const_mul]
    refine integral_mono_ae ((hμ.integrable (hLcont.mul (hpcont.pow 2))).const_mul _)
      (hμ.integrable hFcont) ?_
    exact (ae_mem_ball_ballMeasure n a).mono fun y hy ↦ hpt y (ball_subset_closedBall hy)
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hμ.integrable hFcont) (Eventually.of_forall hF0)]
  refine lintegral_congr fun y ↦ ?_
  have := ballSize_pos (n := n) a hk x
  have := Real.rpow_pos_of_pos (hbase y) γ
  rw [← ENNReal.ofReal_mul hD0.le, ← ENNReal.ofReal_mul (by positivity)]

/-- **Sufficiency** of the condition of Theorem 7, with the size in place of the volume. -/
private lemma exists_lintegral_sq_le_of_ball (hn : 1 ≤ n) (ha : 0 ≤ a) :
    ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ (ν : Measure (Rn n)) (A : ℝ≥0),
      (∀ x ∈ closedBall (0 : Rn n) 1, ν (distBall ballDist (closedBall 0 1) x (1 / k)) ≤
        A * ENNReal.ofReal (ballSize n a k x)⁻¹) →
        ∀ p ∈ polySpace n k, ∫⁻ x in closedBall 0 1, ENNReal.ofReal (p x ^ 2) ∂ν ≤
          C * A * ∫⁻ x, ENNReal.ofReal (p x ^ 2) ∂ballMeasure n a := by
  obtain ⟨γ₀, hγ₀, h⟩ := (isLocalized_ball hn ha).exists_lintegral_le_of_ball
  obtain ⟨C, hC⟩ := h γ₀ le_rfl 1 one_pos
  obtain ⟨D, -, hsq⟩ := exists_sq_le_lintegral (n := n) hn ha hγ₀.le
  refine ⟨C * D.toNNReal, fun k hk ν A hν p hp ↦ ?_⟩
  have hm : Measurable fun y ↦ ENNReal.ofReal (p y ^ 2) :=
    ((continuous_of_mem_polySpace hp).pow 2).measurable.ennreal_ofReal
  refine (hC k hk ν A hν (fun y ↦ ENNReal.ofReal (p y ^ 2))
    (fun y ↦ ENNReal.ofReal D * ENNReal.ofReal (p y ^ 2)) (hm.const_mul _)
    fun x hx ↦ ?_).trans_eq ?_
  · rw [restrict_ballMeasure]
    exact hsq k hk p hp x hx
  · rw [restrict_ballMeasure, lintegral_const_mul _ hm, ENNReal.coe_mul,
      ← ENNReal.ofReal.eq_def]
    ring

/-- **Necessity** of the condition of Theorem 7 in degrees `k ≥ 2`, testing with the kernels of
degree `⌊k / 2⌋`. -/
private lemma exists_measure_ball_le_of_isCarleson (hn : 1 ≤ n) (ha : 0 ≤ a)
    {ν : ℕ → Measure (Rn n)} {Cc : ℝ≥0}
    (hc : ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k,
      ∫⁻ x in closedBall 0 1, ENNReal.ofReal (p x ^ 2) ∂ν k ≤
        Cc * ∫⁻ x, ENNReal.ofReal (p x ^ 2) ∂ballMeasure n a) :
    ∃ C : ℝ≥0, ∀ k : ℕ, 2 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      ν k (distBall ballDist (closedBall 0 1) x (1 / k)) ≤
        C * ENNReal.ofReal (ballSize n a k x)⁻¹ := by
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  have hloc := isLocalized_ball (n := n) hn ha
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨Cn', ε, hCn, hε, hε1, hnear⟩ := exists_locKernel_bounds_near hn ha hφ
  obtain ⟨γ₀, hγ₀, hI⟩ := exists_integral_sq_le (n := n) hn ha
  obtain ⟨Cl, hCl, hdec⟩ := exists_abs_locKernel_le hn ha hφ γ₀
  obtain ⟨CI, hCI, hI'⟩ := hI (2 * γ₀) (by linarith)
  obtain ⟨Cm, hCm⟩ := hloc.exists_measure_ball_le hε 1
  set c₀ : ℝ := Cn'⁻¹ * (2 ^ (2 * a))⁻¹ with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set A : ℝ := Cc * (Cl ^ 2 * CI) / c₀ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set r : ℝ := 3 ^ ((n : ℝ) + 2 * a)
  refine ⟨Cm * A.toNNReal * r.toNNReal, fun k hk x hx ↦ ?_⟩
  set j := k / 2
  have hj1 : 1 ≤ j := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hsmall : ∀ z ∈ closedBall (0 : Rn n) 1,
      ν k (distBall ballDist (closedBall 0 1) z (ε / j)) ≤
        A.toNNReal * ENNReal.ofReal (ballSize n a j z)⁻¹ := by
    intro z hz
    have hV := ballSize_pos (n := n) a hj1 z
    have hLcont := continuous_locKernel_right a φ j z
    have hmem : locKernel a φ j z ∈ polySpace n k :=
      polySpace_mono (by omega) (locKernel_mem_polySpace a φ j z)
    have hlow : ∀ y ∈ distBall ballDist (closedBall 0 1) z (ε / j),
        ENNReal.ofReal ((c₀ * ballSize n a j z) ^ 2) ≤
          ENNReal.ofReal (locKernel a φ j z y ^ 2) := by
      rintro y ⟨hy, hzy⟩
      have h1 := (hnear j hj1 z hz y hy hzy.le).1
      have h2 := ballSize_le_mul (n := n) ha hj1 hy hz
      have h3 : j * ballDist y z ≤ 1 := by
        rw [ballDist_comm]
        exact ((lt_div_iff₀' hj0).1 hzy).le.trans hε1
      have h0 := mul_nonneg hj0.le (ballDist_mem_Icc y z).1
      have h4 : ballSize n a j z ≤ ballSize n a j y * 2 ^ (2 * a) :=
        h2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity))
          (ballSize_pos a hj1 y).le)
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (le_trans ?_ h1) 2)
      rw [hc₀, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hCn.le)
      rw [inv_mul_le_iff₀ (by positivity), mul_comm]
      exact h4
    have hnorm : ∫ y, locKernel a φ j z y ^ 2 ∂ballMeasure n a ≤
        Cl ^ 2 * ballSize n a j z * CI := by
      refine hI' j hj1 z hz _ _ hLcont (by positivity) fun y hy ↦ ?_
      have h := hdec j hj1 z hz y hy
      have hVy := ballSize_pos (n := n) a hj1 y
      have hd : (0 : ℝ) < 1 + j * ballDist z y := by
        have := mul_nonneg hj0.le (ballDist_mem_Icc z y).1
        linarith
      refine (sq_le_sq.2 (h.trans (le_abs_self _))).trans_eq ?_
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hV.le hVy.le),
        ← Real.rpow_mul_natCast hd.le, Nat.cast_ofNat, mul_comm γ₀]
      ring
    have htot : ENNReal.ofReal ((c₀ * ballSize n a j z) ^ 2) *
        ν k (distBall ballDist (closedBall 0 1) z (ε / j)) ≤
          ENNReal.ofReal (Cc * (Cl ^ 2 * ballSize n a j z * CI)) := by
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' (hloc.measurableSet_distBall _ _) hlow).trans ?_
      refine (lintegral_mono_set fun y
        (hy : y ∈ distBall ballDist (closedBall 0 1) z (ε / j)) ↦ hy.1).trans ?_
      refine (hc k (by omega) _ hmem).trans ?_
      rw [ENNReal.ofReal_mul Cc.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ locKernel a φ j z y ^ 2)
          (hμ.integrable (hLcont.pow 2)) (Eventually.of_forall fun y ↦ sq_nonneg _)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hnorm) _
    have hpos : 0 < (c₀ * ballSize n a j z) ^ 2 := by positivity
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hpos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos hpos] at htot
    refine htot.trans_eq ?_
    rw [← ENNReal.ofReal.eq_def, ← ENNReal.ofReal_mul hA0, hA]
    congr 1
    field_simp
  have hVj := ballSize_pos (n := n) a hj1 x
  have hVk := ballSize_pos (n := n) a (by omega : 1 ≤ k) x
  have hsub : distBall ballDist (closedBall 0 1) x (1 / k) ⊆
      distBall ballDist (closedBall 0 1) x (1 / j) := fun y hy ↦
    ⟨hy.1, hy.2.trans_le (one_div_le_one_div_of_le hj0 (by exact_mod_cast (by omega : j ≤ k)))⟩
  refine (measure_mono hsub).trans ((hCm j hj1 (ν k) _ hsmall x hx).trans ?_)
  have hVle : ballSize n a k x ≤ r * ballSize n a j x :=
    ballSize_le_rpow_mul ha hj1 (by omega) (by exact_mod_cast (by omega : k ≤ 3 * j)) x
  have hinv : (ballSize n a j x)⁻¹ ≤ r * (ballSize n a k x)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hVk, inv_mul_le_iff₀ hVj, mul_comm]
    exact hVle
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hinv) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul, ENNReal.coe_mul]
  simp only [ENNReal.ofReal]
  ring

/-- **Theorem 7.** The measures `ν k` are Carleson measures for `(P_k, μ_a)` if and only if
`ν_k(B(x, 1 / k)) ≤ C μ_a(B(x, 1 / k))`. -/
theorem isCarleson_ball_iff (hn : 1 ≤ n) (ha : 0 ≤ a) (ν : ℕ → Measure (Rn n)) :
    IsCarleson (closedBall 0 1) (ballMeasure n a) ν ↔
      ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
        ν k (distBall ballDist (closedBall 0 1) x (1 / k)) ≤
          C * ballMeasure n a (distBall ballDist (closedBall 0 1) x (1 / k)) := by
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  have := hμ.isFiniteMeasure
  have hloc := isLocalized_ball (n := n) hn ha
  obtain ⟨c, hc0, hlow⟩ := hloc.exists_le_measure 1 one_pos
  constructor
  · rintro ⟨Cc, hc⟩
    obtain ⟨C, hC⟩ := exists_measure_ball_le_of_isCarleson hn ha hc
    set C₁ : ℝ≥0∞ := Cc * ballMeasure n a univ / ENNReal.ofReal c
    set C₂ : ℝ≥0∞ := C / ENNReal.ofReal c
    have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc0).ne'
    have h1top : C₁ ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) hc'
    have h2top : C₂ ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hc'
    refine ⟨C₁.toNNReal + C₂.toNNReal, fun k hk x hx ↦ ?_⟩
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal h1top, ENNReal.coe_toNNReal h2top]
    have hV := ballSize_pos (n := n) a hk x
    have hlowx := hlow k hk x hx
    rcases hk.eq_or_lt with rfl | hk2
    · refine le_trans ?_ (mul_le_mul_left le_self_add _)
      have hV1 : ballSize n a 1 x ≤ 1 := by
        rw [ballSize, Nat.cast_one, one_pow, div_one]
        refine div_le_one_of_le₀ (Real.one_le_rpow ?_ (by positivity)) (Real.rpow_nonneg
          (add_nonneg (Real.sqrt_nonneg _) zero_le_one) _)
        exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
      have hcμ : ENNReal.ofReal c ≤
          ballMeasure n a (distBall ballDist (closedBall 0 1) x (1 / (1 : ℕ))) :=
        le_trans (ENNReal.ofReal_le_ofReal
          ((le_div_iff₀ hV).2 (mul_le_of_le_one_right hc0.le hV1))) hlowx
      have htot : ν 1 (distBall ballDist (closedBall 0 1) x (1 / (1 : ℕ))) ≤
          Cc * ballMeasure n a univ := by
        have h1 := hc 1 le_rfl _ (const_mem_polySpace 1 1)
        simp only [one_pow, ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply_univ] at h1
        exact (measure_mono fun y
          (hy : y ∈ distBall ballDist (closedBall 0 1) x (1 / (1 : ℕ))) ↦ hy.1).trans h1
      refine htot.trans ?_
      refine le_trans (le_of_eq (ENNReal.div_mul_cancel hc' ENNReal.ofReal_ne_top).symm) ?_
      exact mul_le_mul_right hcμ _
    · refine le_trans ?_ (mul_le_mul_left le_add_self _)
      refine (hC k hk2 x hx).trans ?_
      have e : (C : ℝ≥0∞) * ENNReal.ofReal (ballSize n a k x)⁻¹ =
          C₂ * ENNReal.ofReal (c / ballSize n a k x) := by
        rw [div_eq_mul_inv c, ENNReal.ofReal_mul hc0.le, ← mul_assoc,
          ENNReal.div_mul_cancel hc' ENNReal.ofReal_ne_top]
      rw [e]
      exact mul_le_mul_right hlowx _
  · rintro ⟨C, hC⟩
    obtain ⟨C₂, Q, hC₂, -, hup⟩ := hloc.exists_measure_le
    obtain ⟨Cs, hs⟩ := exists_lintegral_sq_le_of_ball (n := n) hn ha
    refine ⟨Cs * (C * C₂.toNNReal), fun k hk p hp ↦ ?_⟩
    rw [ENNReal.coe_mul]
    refine hs k hk (ν k) (C * C₂.toNNReal) (fun x hx ↦ (hC k hk x hx).trans ?_) p hp
    rw [ENNReal.coe_mul, mul_assoc, ← ENNReal.ofReal.eq_def, ← ENNReal.ofReal_mul hC₂.le,
      ← div_eq_mul_inv]
    have h := hup k hk x hx 1 le_rfl
    rw [Real.one_rpow, mul_one] at h
    exact mul_le_mul_right h _

/-- The Bessel inequality in degree `k + 1` for a separated sequence, used in the proof of the
density theorem. -/
theorem exists_sum_le_succ_ball (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    {Λ : ℕ → Finset (Rn n)} (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1)
    (hΛ : ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / k ≤ ballDist x y) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n (k + 1),
      ∑ b ∈ Λ k, p b ^ 2 / K k b b ≤ C * ∫ x, p x ^ 2 ∂ballMeasure n a := by
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  obtain ⟨ε, hε, hsep⟩ := hΛ
  obtain ⟨Cd, hCd, hdiag⟩ := exists_diag_bounds_ball hn ha hK
  set r : ℝ := 2 ^ ((n : ℝ) + 2 * a)
  have hr0 : 0 < r := by positivity
  obtain ⟨A, hA⟩ := (isLocalized_ball (n := n) hn ha).exists_sum_dirac_le hε
    (show 0 < (Cd * r)⁻¹ by positivity) 1
  obtain ⟨Cs, hs⟩ := exists_lintegral_sq_le_of_ball (n := n) hn ha
  refine ⟨(Cs * A : ℝ≥0), fun k hk p hp ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : 1 ≤ k + 1 := by omega
  set ν : Measure (Rn n) := ∑ b ∈ Λ k, ENNReal.ofReal (K k b b)⁻¹ • Measure.dirac b with hν
  have hsep' : (Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / (k + 1 : ℕ) ≤ ballDist x y :=
    (hsep k hk).mono' fun x y h ↦ le_trans
      (div_le_div_of_nonneg_left hε.le hk0 (by exact_mod_cast Nat.le_succ k)) h
  have hβ : ∀ b ∈ Λ k, (Cd * r)⁻¹ * ballSize n a (k + 1) b ≤ K k b b := by
    intro b hb
    have h1 : ballSize n a (k + 1) b ≤ r * ballSize n a k b :=
      ballSize_le_rpow_mul ha hk (by omega)
        (by exact_mod_cast (by omega : k + 1 ≤ 2 * k)) b
    have h2 : ballSize n a k b ≤ Cd * K k b b :=
      (inv_mul_le_iff₀ hCd).1 (hdiag k hk b (hΛB k hb)).1
    rw [inv_mul_le_iff₀ (by positivity), mul_comm Cd, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hr0.le)
  have h := hs (k + 1) hk1 ν A (hA (k + 1) hk1 (Λ k) (fun b ↦ K k b b) (hΛB k) hsep' hβ) p hp
  have hsum : ∫⁻ x in closedBall 0 1, ENNReal.ofReal (p x ^ 2) ∂ν =
      ENNReal.ofReal (∑ b ∈ Λ k, p b ^ 2 / K k b b) := by
    classical
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦
        div_nonneg (sq_nonneg _) (hK.diag_pos hμ k b).le, hν, ← Measure.sum_coe_finset,
      Measure.restrict_sum _ measurableSet_closedBall, lintegral_sum_measure, tsum_fintype,
      ← Finset.sum_coe_sort (Λ k)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Measure.restrict_smul, lintegral_smul_measure, setLIntegral_dirac,
      ite_eq_left (hΛB k b.property), smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2
        (hK.diag_pos hμ k b).le), inv_mul_eq_div]
  have hp0 : 0 ≤ ∫ x, p x ^ 2 ∂ballMeasure n a := integral_nonneg fun x ↦ sq_nonneg _
  rw [hsum, ← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ p y ^ 2)
    (hμ.integrable ((continuous_of_mem_polySpace hp).pow 2))
    (Eventually.of_forall fun y ↦ sq_nonneg _), ← ENNReal.coe_mul,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _) hp0)] at h
  exact h

end PolyInterp
