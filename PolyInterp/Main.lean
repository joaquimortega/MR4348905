/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Orthogonal.Basis
public import PolyInterp.Examples.Line
public import PolyInterp.Examples.Sparse
public import PolyInterp.Domain.Riemannian

/-!
# The theorems of the paper

J. Antezana, J. Marzo, J. Ortega-Cerdà, *Necessary conditions for interpolation by multivariate
polynomials*, Comput. Methods Funct. Theory **21** (2021), 831–849 (MR4348905).

The numbered results in the form of the paper. The hypothesis `BermanBoucksomWittNystrom Ω` in
`theorem1` and `theoremC` is the only result of the literature that is not proved. Other results of
the paper are in other files: the moment problem and (1.2) (`IsRieszFischer.exists_interpolant`,
`bessel_iff`), the equilibrium measure of the ball and of a convex domain (`eq_ballEquilibrium`,
`IsSmoothConvexDomain.exists_limit_bounds`), the metric of Section 2.2
(`IsSmoothConvexDomain.isAnisotropicDist_gluedDist`), the separation for `μ_a`
(`IsRieszFischer.exists_separated_ball`), (3.8) (`exists_ballMeasure_distBall_bounds`), the limit of
Kroó and Lubinsky (`tendsto_kernel_div`), the Remark after Theorem 2 (`not_forall_exists_le_ncard`),
the example of Section 3.4 (`isOrthogonalKernelBasis_line`), and a counterexample to the
Remark after Theorem 8 (`exists_isOpen_lt_limsup`).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {Ω : Set (Rn n)} {K : ℕ → Rn n → Rn n → ℝ} {ρ : Rn n → Rn n → ℝ}
  {Λ : ℕ → Finset (Rn n)}

/-! ## Auxiliary lemmas -/

/-- `min (N / √d) (N * k)` is comparable to `N / (√d + 1 / k)`. -/
private lemma min_div_sqrt_bounds {N k d : ℝ} (hN : 0 < N) (hk : 0 < k) (hd : 0 < d) :
    N / (√d + 1 / k) ≤ min (N / √d) (N * k) ∧
      min (N / √d) (N * k) ≤ 2 * (N / (√d + 1 / k)) := by
  have hs : 0 < √d := Real.sqrt_pos.2 hd
  have hk' : 0 < 1 / k := by positivity
  have h : min (N / √d) (N * k) = N / max (√d) (1 / k) := by
    have e : N * k = N / (1 / k) := by field_simp
    rw [e]
    rcases le_total (√d) (1 / k) with h | h
    · rw [max_eq_right h, min_eq_right (div_le_div_of_nonneg_left hN.le hs h)]
    · rw [max_eq_left h, min_eq_left (div_le_div_of_nonneg_left hN.le hk' h)]
  have hm : 0 < max (√d) (1 / k) := lt_max_of_lt_left hs
  have h1 : max (√d) (1 / k) ≤ √d + 1 / k := max_le (by linarith) (by linarith)
  have h2 : √d + 1 / k ≤ 2 * max (√d) (1 / k) := by
    linarith [le_max_left (√d) (1 / k), le_max_right (√d) (1 / k)]
  rw [h]
  refine ⟨div_le_div_of_nonneg_left hN.le hm h1, ?_⟩
  rw [← mul_div_assoc, div_le_div_iff₀ hm (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hN.le]

/-- Two-sided comparison of `K` with `S` gives a two-sided comparison with any `M` comparable
to `S`. -/
private lemma comparable_trans {C c S M K : ℝ} (hC : 0 < C) (hc : 1 ≤ c) (hM : 0 ≤ M)
    (h1 : S ≤ M) (h2 : M ≤ c * S) (hK : C⁻¹ * S ≤ K ∧ K ≤ C * S) :
    (C * c)⁻¹ * M ≤ K ∧ K ≤ C * c * M := by
  have hS : 0 ≤ S := by nlinarith
  constructor
  · refine le_trans ?_ hK.1
    rw [mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hC.le)
    rwa [inv_mul_le_iff₀ (by positivity)]
  · refine hK.2.trans (mul_le_mul (le_mul_of_one_le_right hC.le hc) h1 hS ?_)
    positivity

/-- `min (kⁿ / (1 - |x|)^a, k^{n + 2a})` is comparable to `ballSize`. -/
private lemma ballSize_min_bounds (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) {x : Rn n} (hx : ‖x‖ < 1) :
    ballSize n a k x ≤ min ((k : ℝ) ^ n / (1 - ‖x‖) ^ a) ((k : ℝ) ^ (n + 2 * a)) ∧
      min ((k : ℝ) ^ n / (1 - ‖x‖) ^ a) ((k : ℝ) ^ (n + 2 * a)) ≤
        6 ^ a * ballSize n a k x := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set d := 1 - ‖x‖ with hd
  have hd0 : 0 < d := by linarith
  set e : ℝ := (1 / k) ^ 2 with he
  have he0 : 0 < e := by positivity
  set M := max d e with hM
  have hM0 : 0 < M := lt_max_of_lt_left hd0
  have hsq : height x ^ 2 = d * (1 + ‖x‖) := by
    rw [height, Real.sq_sqrt (by nlinarith [norm_nonneg x]), hd]
    ring
  have hh : 0 ≤ height x := Real.sqrt_nonneg _
  have hdh : d ≤ height x ^ 2 := by nlinarith [norm_nonneg x]
  have hhd : height x ^ 2 ≤ 2 * d := by nlinarith [norm_nonneg x]
  set w := (height x + 1 / k) ^ 2
  have h1k : (0 : ℝ) < 1 / k := by positivity
  have hMw : M ≤ w := by
    refine max_le ?_ ?_ <;> nlinarith
  have hwM : w ≤ 6 * M := by
    nlinarith [sq_nonneg (height x - 1 / k), le_max_left d e, le_max_right d e]
  have hsize : ballSize n a k x = (k : ℝ) ^ n / w ^ a := by
    rw [ballSize, Real.rpow_mul (by positivity), Real.rpow_two]
  have hmin : min ((k : ℝ) ^ n / d ^ a) ((k : ℝ) ^ (n + 2 * a)) = (k : ℝ) ^ n / M ^ a := by
    have hea : (k : ℝ) ^ (n + 2 * a) = (k : ℝ) ^ n / e ^ a := by
      rw [Real.rpow_add hk0, Real.rpow_natCast, Real.rpow_mul hk0.le, Real.rpow_two, he,
        one_div, inv_pow, Real.inv_rpow (by positivity), div_inv_eq_mul]
    rw [hea]
    have hN : (0 : ℝ) ≤ (k : ℝ) ^ n := by positivity
    rcases le_total d e with h | h
    · rw [hM, max_eq_right h, min_eq_right]
      exact div_le_div_of_nonneg_left hN (by positivity) (Real.rpow_le_rpow hd0.le h ha)
    · rw [hM, max_eq_left h, min_eq_left]
      exact div_le_div_of_nonneg_left hN (by positivity) (Real.rpow_le_rpow he0.le h ha)
  have hw0 : 0 < w := hM0.trans_le hMw
  rw [hmin, hsize]
  refine ⟨div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow hM0.le hMw ha), ?_⟩
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := Real.rpow_le_rpow hw0.le hwM ha
  rw [Real.mul_rpow (by norm_num) hM0.le] at h
  calc (k : ℝ) ^ n * w ^ a ≤ (k : ℝ) ^ n * (6 ^ a * M ^ a) := by gcongr
    _ = 6 ^ a * (k : ℝ) ^ n * M ^ a := by ring

/-- On the sphere `ballSize` is `k^{n + 2a}`. -/
private lemma ballSize_sphere {k : ℕ} (hk : 1 ≤ k) {x : Rn n} (hx : ‖x‖ = 1) :
    ballSize n a k x = (k : ℝ) ^ (n + 2 * a) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [ballSize, height, hx, one_pow, sub_self, Real.sqrt_zero, zero_add, one_div,
    Real.inv_rpow hk0.le, div_inv_eq_mul, Real.rpow_add hk0, Real.rpow_natCast]

/-- `V^{α - 1}` is bounded by `C / K^{1 - α}` if `V` and `K` are comparable. -/
private lemma rpow_sub_one_le {C V K α : ℝ} (hC : 0 < C) (hV : 0 < V) (h1 : C⁻¹ * V ≤ K)
    (h2 : K ≤ C * V) : V ^ (α - 1) ≤ C ^ |1 - α| / K ^ (1 - α) := by
  have hK : 0 < K := lt_of_lt_of_le (by positivity) h1
  rw [le_div_iff₀ (by positivity), show α - 1 = -(1 - α) by ring, Real.rpow_neg hV.le,
    inv_mul_le_iff₀ (by positivity)]
  rcases le_total α 1 with h | h
  · rw [abs_of_nonneg (by linarith), mul_comm, ← Real.mul_rpow hC.le hV.le]
    exact Real.rpow_le_rpow hK.le h2 (by linarith)
  · rw [abs_of_nonpos (by linarith), neg_sub]
    calc K ^ (1 - α) ≤ (C⁻¹ * V) ^ (1 - α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = V ^ (1 - α) * C ^ (α - 1) := by
          rw [Real.mul_rpow (by positivity) hV.le, Real.inv_rpow hC.le, ← Real.rpow_neg hC.le,
            neg_sub, mul_comm]

/-- The diagonal of a zonal kernel is continuous. -/
private lemma continuous_zonalKer_diag (a : ℝ) (g : Polynomial ℝ) :
    Continuous fun y : Rn n ↦ zonalKer a g y y := by
  have hd : Continuous fun y : Rn n ↦ (y, y) := continuous_id.prodMk continuous_id
  have h := (continuous_zonalKer (n := n) a g).comp hd
  simpa only [Function.comp_def] using h

/-- Spheres, and so the boundaries of the balls, have Lebesgue measure zero. -/
private lemma volume_frontier_ball (hn : 1 ≤ n) (x : Rn n) (r : ℝ) :
    volume (frontier (ball x r)) = 0 := by
  have : NeZero n := ⟨by omega⟩
  exact measure_mono_null frontier_ball_subset_sphere (Measure.addHaar_sphere volume x r)

/-- A limit of the Bergman measures of a convex domain does not charge the sets of Lebesgue measure
zero. -/
private lemma measure_eq_zero_of_bergmanConvergence (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)} [IsFiniteMeasure μeq]
    (hlim : BergmanConvergence (volume.restrict Ω) K μeq) {A : Set (Rn n)} (hA : volume A = 0) :
    μeq A = 0 := by
  obtain ⟨C, -, -, h⟩ := hΩ.exists_limit_bounds hn hK hlim
  have hac : μeq ≪ volume :=
    ((Measure.absolutelyContinuous_of_le_smul h).trans
      (withDensity_absolutelyContinuous _ _)).trans Measure.absolutelyContinuous_restrict
  exact hac hA

/-- The theorem of Berman, Boucksom and Witt Nyström applied to a convex domain, which has the
Bernstein–Markov property. -/
private lemma bergmanConvergence_of_bbn (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hBBN : BermanBoucksomWittNystrom Ω) (hK : IsPolyKernel (volume.restrict Ω) K)
    {μeq : Measure (Rn n)} (hμeq : IsEquilibriumMeasure (closure Ω) μeq) :
    BergmanConvergence (volume.restrict Ω) K μeq :=
  hBBN K μeq (hΩ.exists_sq_le hn) hK hμeq

/-! ## The kernel on the diagonal -/

/-- **Theorem 3.** `β_k(x) ≃ min (kⁿ / √d(x, ∂Ω), kⁿ⁺¹)`. -/
theorem theorem3 (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω,
      C⁻¹ * min ((k : ℝ) ^ n / √(bdDist Ω x)) ((k : ℝ) ^ (n + 1)) ≤ K k x x ∧
        K k x x ≤ C * min ((k : ℝ) ^ n / √(bdDist Ω x)) ((k : ℝ) ^ (n + 1)) := by
  obtain ⟨C, hC, h⟩ := hΩ.exists_diag_bounds hn hK
  refine ⟨C * 2, by positivity, fun k hk x hx ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨h1, h2⟩ := min_div_sqrt_bounds (pow_pos hk0 n) hk0 (hΩ.bdDist_pos hn hx)
  rw [← pow_succ] at h1 h2
  exact comparable_trans hC one_le_two (le_min (by positivity) (by positivity)) h1 h2 (h k hk x hx)

/-- **Proposition 4.** `β_k(μ_a, x) ≃ min (kⁿ / d(x, ∂𝔹)^a, k^{n + 2a})`, for `|x| < 1`. -/
theorem proposition4 (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ ball (0 : Rn n) 1,
      C⁻¹ * min ((k : ℝ) ^ n / (1 - ‖x‖) ^ a) ((k : ℝ) ^ (n + 2 * a)) ≤ K k x x ∧
        K k x x ≤ C * min ((k : ℝ) ^ n / (1 - ‖x‖) ^ a) ((k : ℝ) ^ (n + 2 * a)) := by
  obtain ⟨C, hC, h⟩ := exists_diag_bounds_ball hn ha hK
  have h6 : (1 : ℝ) ≤ 6 ^ a := Real.one_le_rpow (by norm_num) ha
  refine ⟨C * 6 ^ a, by positivity, fun k hk x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := ballSize_min_bounds ha hk (mem_ball_zero_iff.1 hx)
  exact comparable_trans hC h6 ((ballSize_pos a hk x).le.trans h1) h1 h2
    (h k hk x (ball_subset_closedBall hx))

/-- **Proposition 4** on the sphere: `β_k(μ_a, x) ≃ k^{n + 2a}`, for `|x| = 1`. -/
theorem proposition4_sphere (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ sphere (0 : Rn n) 1,
      C⁻¹ * (k : ℝ) ^ (n + 2 * a) ≤ K k x x ∧ K k x x ≤ C * (k : ℝ) ^ (n + 2 * a) := by
  obtain ⟨C, hC, h⟩ := exists_diag_bounds_ball hn ha hK
  refine ⟨C, hC, fun k hk x hx ↦ ?_⟩
  rw [← ballSize_sphere hk (mem_sphere_zero_iff_norm.1 hx)]
  exact h k hk x (sphere_subset_closedBall hx)

/-! ## The kernels of Petrushev and Xu -/

/-- **Theorem A** (Petrushev and Xu), with the properties in the order of the paper. -/
theorem theoremA (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ L : ℕ → Rn n → Rn n → ℝ,
      (∀ k : ℕ, 1 ≤ k → ∀ y, (fun x ↦ L k x y) ∈ polySpace n (2 * k)) ∧
      (∀ k x y, L k x y = L k y x) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ y,
        p y = ((ballMeasure n a).real univ)⁻¹ * ∫ x, L k x y * p x ∂ballMeasure n a) ∧
      (∀ γ : ℝ, 0 < γ → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
        ∀ y ∈ closedBall (0 : Rn n) 1,
          |L k x y| ≤ c * √(K k x x * K k y y) / (1 + k * ballDist x y) ^ γ) ∧
      (∀ γ : ℝ, 0 < γ → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ w ∈ closedBall (0 : Rn n) 1,
        ∀ y ∈ closedBall (0 : Rn n) 1, ∀ x ∈ distBall ballDist (closedBall 0 1) y (1 / k),
          |L k w x - L k w y| ≤
            c * (k * ballDist x y * √(K k w w * K k y y)) / (1 + k * ballDist w y) ^ γ) ∧
      ∃ ε > (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ y ∈ closedBall (0 : Rn n) 1,
        ∀ x ∈ distBall ballDist (closedBall 0 1) y (ε / k),
          C⁻¹ * K k y y ≤ L k x y ∧ L k x y ≤ C * K k y y := by
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨C₁, hC₁, hdiag⟩ := exists_diag_bounds_ball hn ha hK
  have hVK : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1, ballSize n a k x ≤ C₁ * K k x x :=
    fun k hk x hx ↦ (inv_mul_le_iff₀ hC₁).1 (hdiag k hk x hx).1
  have hKV : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1, K k x x ≤ C₁ * ballSize n a k x :=
    fun k hk x hx ↦ (hdiag k hk x hx).2
  have hsqrt : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1, ∀ y ∈ closedBall (0 : Rn n) 1,
      √(ballSize n a k x * ballSize n a k y) ≤ C₁ * √(K k x x * K k y y) := by
    intro k hk x hx y hy
    refine (Real.sqrt_le_sqrt (mul_le_mul (hVK k hk x hx) (hVK k hk y hy)
      (ballSize_pos a hk y).le ((ballSize_pos a hk x).le.trans (hVK k hk x hx)))).trans_eq ?_
    rw [mul_mul_mul_comm, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hC₁.le]
  refine ⟨fun k ↦ locKernel a φ k, fun k _ y ↦ ?_, fun k x y ↦ locKernel_comm _ _ _ _ _,
    fun k _ p hp y ↦ ?_, fun γ _ ↦ ?_, fun γ _ ↦ ?_, ?_⟩
  · simp_rw [locKernel_comm a φ k _ y]
    exact locKernel_mem_polySpace a φ k y
  · rw [← ballMass, ← integral_locKernel_mul hn ha hφ hp y]
    simp_rw [locKernel_comm a φ k _ y]
  · obtain ⟨c, hc, h⟩ := exists_abs_locKernel_le (n := n) hn ha hφ γ
    refine ⟨c * C₁, by positivity, fun k hk x hx y hy ↦ (h k hk x hx y hy).trans ?_⟩
    have h0 : 0 ≤ ballDist x y := (ballDist_mem_Icc x y).1
    rw [mul_assoc]
    gcongr
    exact hsqrt k hk x hx y hy
  · obtain ⟨c, hc, h⟩ := exists_abs_locKernel_sub_le (n := n) hn ha hφ γ
    refine ⟨c * C₁, by positivity, fun k hk w hw y hy x hx ↦ ?_⟩
    have h0 : 0 ≤ ballDist x y := (ballDist_mem_Icc x y).1
    have h0' : 0 ≤ ballDist w y := (ballDist_mem_Icc w y).1
    refine (h k hk w hw y hy x hx.1 (ballDist_comm x y ▸ hx.2.le)).trans ?_
    rw [show c * C₁ * (k * ballDist x y * √(K k w w * K k y y)) =
      c * (k * ballDist x y) * (C₁ * √(K k w w * K k y y)) by ring]
    gcongr
    exact hsqrt k hk w hw y hy
  · obtain ⟨c, ε, hc, hε, -, h⟩ := exists_locKernel_bounds_near (n := n) hn ha hφ
    refine ⟨ε, hε, c * C₁, by positivity, fun k hk y hy x hx ↦ ?_⟩
    obtain ⟨h1, h2⟩ := h k hk x hx.1 y hy (ballDist_comm x y ▸ hx.2.le)
    constructor
    · refine le_trans ?_ h1
      rw [mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hC₁).2 (hKV k hk y hy))
        (inv_nonneg.2 hc.le)
    · rw [mul_assoc]
      exact h2.trans (mul_le_mul_of_nonneg_left (hVK k hk y hy) hc.le)

/-- **Lemma B** (Petrushev and Xu). -/
theorem lemmaB (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) {α : ℝ}
    (hα : 0 < α) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ≥ γ₀, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      ∫ y, K k y y ^ α / (1 + k * ballDist x y) ^ γ ∂ballMeasure n a ≤
        C / K k x x ^ (1 - α) := by
  obtain ⟨C₁, hC₁, hdiag⟩ := exists_diag_bounds_ball hn ha hK
  obtain ⟨γ₀, hγ₀, h⟩ := (isLocalized_ball (n := n) hn ha).exists_lintegral_le hα.le
  refine ⟨γ₀, hγ₀, fun γ hγ ↦ ?_⟩
  obtain ⟨C, hC, hint⟩ := h γ hγ
  refine ⟨C₁ ^ α * (C * C₁ ^ |1 - α|), by positivity, fun k hk x hx ↦ ?_⟩
  have hres : (ballMeasure n a).restrict (closedBall 0 1) = ballMeasure n a :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_mem_ball_ballMeasure n a).mono fun y hy ↦ ball_subset_closedBall hy)
  have hint := hint k hk x hx
  rw [hres] at hint
  have hKc : Continuous fun y ↦ K k y y := by
    have e : (fun y ↦ K k y y) = fun y ↦ (ballMass n a)⁻¹ *
        zonalKer a (zonalSum (ballParam n a) (fun _ ↦ 1) k) y y :=
      funext fun y ↦ (hK k).eq_zonalKer hn ha y y
    rw [e]
    exact continuous_const.mul (continuous_zonalKer_diag a _)
  have hρc : Continuous fun y : Rn n ↦ ballDist x y := by
    unfold ballDist
    fun_prop
  have hK0 : ∀ y ∈ closedBall (0 : Rn n) 1, 0 ≤ K k y y := fun y hy ↦
    (mul_nonneg (inv_nonneg.2 hC₁.le) (ballSize_pos a hk y).le).trans (hdiag k hk y hy).1
  have hae : ∀ᵐ y ∂ballMeasure n a, y ∈ closedBall (0 : Rn n) 1 :=
    (ae_mem_ball_ballMeasure n a).mono fun y hy ↦ ball_subset_closedBall hy
  have h0 : ∀ y, 0 ≤ 1 + k * ballDist x y := fun y ↦
    add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg k) (ballDist_mem_Icc x y).1)
  rw [integral_eq_lintegral_of_nonneg_ae
    (hae.mono fun y hy ↦ div_nonneg (Real.rpow_nonneg (hK0 y hy) _) (Real.rpow_nonneg (h0 y) _))
    ((hKc.measurable.pow_const α).div
      (((hρc.measurable.const_mul (k : ℝ)).const_add 1).pow_const γ)).aestronglyMeasurable]
  have hV := ballSize_pos (n := n) a hk x
  have hKx := (hdiag k hk x hx)
  have hR : 0 ≤ C₁ ^ α * (C * C₁ ^ |1 - α|) / K k x x ^ (1 - α) :=
    div_nonneg (by positivity) (Real.rpow_nonneg (hK0 x hx) _)
  refine ENNReal.toReal_le_of_le_ofReal hR ?_
  calc ∫⁻ y, ENNReal.ofReal (K k y y ^ α / (1 + k * ballDist x y) ^ γ) ∂ballMeasure n a
      ≤ ∫⁻ y, ENNReal.ofReal (C₁ ^ α) *
          ENNReal.ofReal (ballSize n a k y ^ α / (1 + k * ballDist x y) ^ γ) ∂ballMeasure n a := by
        refine lintegral_mono_ae (hae.mono fun y hy ↦ ?_)
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc,
          ← Real.mul_rpow hC₁.le (ballSize_pos a hk y).le]
        have := h0 y
        gcongr
        · exact hK0 y hy
        · exact (hdiag k hk y hy).2
    _ ≤ ENNReal.ofReal (C₁ ^ α) * ENNReal.ofReal (C * ballSize n a k x ^ (α - 1)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ ≤ ENNReal.ofReal (C₁ ^ α * (C * C₁ ^ |1 - α|) / K k x x ^ (1 - α)) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_div_assoc, mul_div_assoc]
        gcongr
        exact rpow_sub_one_le hC₁ hV hKx.1 hKx.2

/-! ## Separation and Carleson measures -/

/-- **Theorem 5.** -/
theorem theorem5 (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) (hρ : IsAnisotropicDist Ω ρ)
    (hK : IsPolyKernel (volume.restrict Ω) K) (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω)
    (hΛ : IsInterpolating (volume.restrict Ω) K Λ) :
    ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      ((Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / k ≤ ρ x y) ∧
        (Λ k : Set (Rn n)).PairwiseDisjoint fun x ↦ distBall ρ Ω x (ε / k) := by
  obtain ⟨ε, hε, h⟩ := hΛ.isRieszFischer.exists_separated hn hΩ hρ hK hΛΩ
  obtain ⟨δ, hδ, h'⟩ := hΛ.isRieszFischer.exists_pairwiseDisjoint hn hΩ hρ hK hΛΩ
  refine ⟨min ε δ, lt_min hε hδ, fun k hk ↦ ⟨?_, ?_⟩⟩
  · refine (h k hk).mono' fun x y hxy ↦ le_trans ?_ hxy
    gcongr
    exact min_le_left _ _
  · refine (h' k hk).mono fun x y hy ↦ ⟨hy.1, hy.2.trans_le ?_⟩
    gcongr
    exact min_le_right _ _

/-- **Theorem 6.** -/
theorem theorem6 (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) (hρ : IsAnisotropicDist Ω ρ)
    (ν : ℕ → Measure (Rn n)) :
    IsCarleson Ω (volume.restrict Ω) ν ↔
      ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω,
        ν k (distBall ρ Ω x (1 / k)) ≤ C * volume (distBall ρ Ω x (1 / k)) := by
  exact hΩ.isCarleson_iff hn hρ ν

/-- **Theorem 7.** -/
theorem theorem7 (hn : 1 ≤ n) (ha : 0 ≤ a) (ν : ℕ → Measure (Rn n)) :
    IsCarleson (closedBall 0 1) (ballMeasure n a) ν ↔
      ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
        ν k (distBall ballDist (closedBall 0 1) x (1 / k)) ≤
          C * ballMeasure n a (distBall ballDist (closedBall 0 1) x (1 / k)) := by
  exact isCarleson_ball_iff hn ha ν

/-! ## Density -/

/-- **Theorem 1.** The hypothesis `hBBN` is the theorem of Berman, Boucksom and Witt
Nyström. In the paper the balls are contained in `Ω`; this is not needed. -/
theorem theorem1 (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) (hBBN : BermanBoucksomWittNystrom Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)}
    (hμeq : IsEquilibriumMeasure (closure Ω) μeq) (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω)
    (hΛ : IsInterpolating (volume.restrict Ω) K Λ) (x : Rn n) (r : ℝ) :
    limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ ball x r).ncard : ℝ≥0∞) / dimPoly n k) atTop ≤
      μeq (ball x r) := by
  have := hμeq.isProbabilityMeasure
  have hlim := bergmanConvergence_of_bbn hn hΩ hBBN hK hμeq
  have h := (hΛ.limsupLE_convex hn hΩ hK hΛΩ hlim).measure_le_of_frontier
    (measure_eq_zero_of_bergmanConvergence hn hΩ hK hlim (volume_frontier_ball hn x r))
  simpa only [countingMeasure_apply] using h

/-- **Theorem 1** without results of the literature: `μeq` is any limit of the Bergman measures,
the ball is replaced by any set with boundary of Lebesgue measure zero, and the points of `Λ k` can
be anywhere in `ℝⁿ`. -/
theorem theorem1_of_bergmanConvergence (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence (volume.restrict Ω) K μeq)
    (hΛ : IsInterpolating (volume.restrict Ω) K Λ) {A : Set (Rn n)} (hA : volume (frontier A) = 0) :
    limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ A).ncard : ℝ≥0∞) / dimPoly n k) atTop ≤ μeq A := by
  have h := (hΛ.limsupLE hΩ.isAdmissible hK hlim).measure_le_of_frontier
    (measure_eq_zero_of_bergmanConvergence hn hΩ hK hlim hA)
  simpa only [countingMeasure_apply] using h

/-- **Theorem C** (Berman and Ortega-Cerdà), for all open sets. -/
theorem theoremC (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) (hBBN : BermanBoucksomWittNystrom Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)}
    (hμeq : IsEquilibriumMeasure (closure Ω) μeq) (hΛ : IsSampling (volume.restrict Ω) K Λ)
    {U : Set (Rn n)} (hU : IsOpen U) :
    μeq U ≤ liminf (fun k ↦ (((Λ k : Set (Rn n)) ∩ U).ncard : ℝ≥0∞) / dimPoly n k) atTop := by
  have := hμeq.isProbabilityMeasure
  have h := (hΛ.liminfGE hΩ.isAdmissible hK
    (bergmanConvergence_of_bbn hn hΩ hBBN hK hμeq)).measure_le hU
  simpa only [countingMeasure_apply] using h

/-- **Theorem C** without results of the literature: `μeq` is any limit of the Bergman measures. -/
theorem theoremC_of_bergmanConvergence (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence (volume.restrict Ω) K μeq) (hΛ : IsSampling (volume.restrict Ω) K Λ)
    {U : Set (Rn n)} (hU : IsOpen U) :
    μeq U ≤ liminf (fun k ↦ (((Λ k : Set (Rn n)) ∩ U).ncard : ℝ≥0∞) / dimPoly n k) atTop := by
  have h := (hΛ.liminfGE hΩ.isAdmissible hK hlim).measure_le hU
  simpa only [countingMeasure_apply] using h

/-- **Theorem 8**, sampling sequences, for all open sets. -/
theorem theorem8_sampling (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    (hΛ : IsSampling (ballMeasure n a) K Λ) {U : Set (Rn n)} (hU : IsOpen U) :
    ballEquilibrium n U ≤
      liminf (fun k ↦ (((Λ k : Set (Rn n)) ∩ U).ncard : ℝ≥0∞) / dimPoly n k) atTop := by
  have h := (hΛ.liminfGE_ball hn ha hK).measure_le hU
  simpa only [countingMeasure_apply] using h

/-- **Theorem 8**, interpolating sequences, for the sets with boundary of measure zero and points
anywhere in `ℝⁿ`. -/
theorem theorem8_interpolating (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    (hΛ : IsInterpolating (ballMeasure n a) K Λ) {A : Set (Rn n)} (hA : volume (frontier A) = 0) :
    limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ A).ncard : ℝ≥0∞) / dimPoly n k) atTop ≤
      ballEquilibrium n A := by
  have := isProbabilityMeasure_ballEquilibrium hn
  have h := (hΛ.limsupLE (isAdmissible_ballMeasure hn ha) hK
    (bergmanConvergence_ball hn ha hK)).measure_le_of_frontier
      ((ballEquilibrium_absolutelyContinuous n).trans Measure.absolutelyContinuous_restrict hA)
  simpa only [countingMeasure_apply] using h

/-- **Theorem 8** for Euclidean balls, as in the paper. -/
theorem theorem8 (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1) (x : Rn n) (r : ℝ) :
    (IsSampling (ballMeasure n a) K Λ → ballEquilibrium n (ball x r) ≤
      liminf (fun k ↦ (((Λ k : Set (Rn n)) ∩ ball x r).ncard : ℝ≥0∞) / dimPoly n k) atTop) ∧
    (IsInterpolating (ballMeasure n a) K Λ →
      limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ ball x r).ncard : ℝ≥0∞) / dimPoly n k) atTop ≤
        ballEquilibrium n (ball x r)) := by
  refine ⟨fun hs ↦ theorem8_sampling hn ha hK hs isOpen_ball, fun hi ↦ ?_⟩
  have := isProbabilityMeasure_ballEquilibrium hn
  have h := (hi.limsupLE_ball hn ha hK hΛB).measure_le_of_frontier
    ((ballEquilibrium_absolutelyContinuous n).trans Measure.absolutelyContinuous_restrict
      (volume_frontier_ball hn x r))
  simpa only [countingMeasure_apply] using h

/-- The Remark after Theorem 8, for the balls of the anisotropic distance. -/
theorem theorem8_distBall (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    {x : Rn n} (hx : x ∈ closedBall 0 1) (r : ℝ) :
    (IsSampling (ballMeasure n a) K Λ →
      ballEquilibrium n (distBall ballDist (closedBall 0 1) x r) ≤
        liminf (fun k ↦ (((Λ k : Set (Rn n)) ∩ distBall ballDist (closedBall 0 1) x r).ncard :
          ℝ≥0∞) / dimPoly n k) atTop) ∧
    (IsInterpolating (ballMeasure n a) K Λ →
      limsup (fun k ↦ (((Λ k : Set (Rn n)) ∩ distBall ballDist (closedBall 0 1) x r).ncard :
          ℝ≥0∞) / dimPoly n k) atTop ≤
        ballEquilibrium n (distBall ballDist (closedBall 0 1) x r)) := by
  refine ⟨fun hs ↦ ?_, fun hi ↦
    theorem8_interpolating hn ha hK hi (volume_frontier_distBall hn hx r)⟩
  obtain ⟨U, hU, hUeq⟩ := exists_isOpen_distBall_eq x r
  have hae : ∀ᵐ y ∂ballEquilibrium n, y ∈ ball (0 : Rn n) 1 :=
    Measure.ae_smul_measure (ae_mem_ball_ballMeasure n 0) _
  have hsub : ball 0 1 ∩ U ⊆ distBall ballDist (closedBall 0 1) x r :=
    hUeq ▸ inter_subset_inter_left U ball_subset_closedBall
  calc ballEquilibrium n (distBall ballDist (closedBall 0 1) x r)
      ≤ ballEquilibrium n (ball 0 1 ∩ U) := by
        refine measure_mono_ae (hae.mono fun y hy h ↦ ?_)
        exact ⟨hy, (hUeq ▸ h : y ∈ closedBall 0 1 ∩ U).2⟩
    _ ≤ liminf (fun k ↦ (((Λ k : Set (Rn n)) ∩ (ball 0 1 ∩ U)).ncard : ℝ≥0∞) / dimPoly n k)
          atTop := theorem8_sampling hn ha hK hs (isOpen_ball.inter hU)
    _ ≤ _ := by
        refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
        gcongr
        exact (Λ k).finite_toSet.inter_of_left _

/-- The density of the complete interpolating sequences (Section 3.4). -/
theorem tendsto_of_isSampling_of_isInterpolating (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K)
    (hs : IsSampling (ballMeasure n a) K Λ) (hi : IsInterpolating (ballMeasure n a) K Λ)
    (x : Rn n) (r : ℝ) :
    Tendsto (fun k ↦ (((Λ k : Set (Rn n)) ∩ ball x r).ncard : ℝ≥0∞) / dimPoly n k) atTop
      (𝓝 (ballEquilibrium n (ball x r))) := by
  exact tendsto_of_le_liminf_of_limsup_le (theorem8_sampling hn ha hK hs isOpen_ball)
    (theorem8_interpolating hn ha hK hi (volume_frontier_ball hn x r))

/-! ## Orthogonal bases -/

/-- **Proposition 9.** The number `A` depends only on `C`, `ε`, `n` and `a`. -/
theorem proposition9 (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∀ S : Finset (Rn n), (S : Set (Rn n)) ⊆ closedBall 0 1 →
      (∀ p ∈ polySpace n k, ∫ x, p x ^ 2 ∂ballMeasure n a ≤ C * ∑ b ∈ S, p b ^ 2 / K k b b) →
        ((S : Set (Rn n)).Pairwise fun b c ↦ ε / k ≤ ballDist b c) →
          ∀ x₀ : Rn n, ‖x₀‖ < 1 / 4 → ((S : Set (Rn n)) ∩ ball x₀ (A / k)).Nonempty := by
  obtain ⟨A, hA, h⟩ := exists_mem_distBall_of_sampling hn ha hK hC hε
  refine ⟨A, hA, fun k hk S hS hsamp hsep x₀ hx₀ ↦ ?_⟩
  obtain ⟨b, hb, hd⟩ := h k hk S hS hsamp hsep x₀ hx₀
  have hx : x₀ ∈ closedBall (0 : Rn n) 1 := mem_closedBall_zero_iff.2 (by linarith)
  refine ⟨b, hb, mem_ball'.2 ((dist_le_ballDist hx (hS hb)).trans_lt hd)⟩

/-- **Proposition 10.** -/
theorem proposition10 (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1) (hΛ : IsSampling (ballMeasure n a) K Λ)
    (hsep : ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (Λ k : Set (Rn n)).Pairwise fun b c ↦ ε / k ≤ ballDist b c) :
    ∃ C M₀ : ℝ, 0 < C ∧ 0 < M₀ ∧ ∀ M > M₀, ∀ k : ℕ, 4 * M ≤ k →
      C⁻¹ * M ^ n ≤ ((Λ k : Set (Rn n)) ∩ ball 0 (M / k)).ncard ∧
        (((Λ k : Set (Rn n)) ∩ ball 0 (M / k)).ncard : ℝ) ≤ C * M ^ n := by
  exact hΛ.exists_ncard_bounds hn ha hK hΛB hsep

/-- **Theorem D** (Fuglede) for exponentials. -/
theorem theoremD (hn : 2 ≤ n) {S : Set (Rn n)}
    (h : S.Pairwise fun u v ↦ ∫ x in closedBall (0 : Rn n) 1,
      Complex.exp (Complex.I * (⟪x, u⟫ : ℝ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (⟪x, v⟫ : ℝ))) = 0) : S.Finite := by
  refine finite_of_besselStar_eq_zero hn fun u hu v hv huv ↦ ?_
  have he : ∀ x : Rn n, Complex.exp (Complex.I * (⟪x, u⟫ : ℝ)) *
      starRingEnd ℂ (Complex.exp (Complex.I * (⟪x, v⟫ : ℝ))) =
        Complex.exp (Complex.I * (⟪x, u - v⟫ : ℝ)) := fun x ↦ by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
      inner_sub_right]
    push_cast
    ring_nf
  have h0 := h hu hv huv
  simp_rw [he] at h0
  rw [integral_exp_inner_ball (by omega), Complex.ofReal_eq_zero] at h0
  exact (mul_eq_zero.1 h0).resolve_left (by positivity)

/-- **Theorem D** (Fuglede) for the zeros of the Bessel function `J_{n/2}`. -/
theorem theoremD_bessel (hn : 2 ≤ n) {S : Set (Rn n)}
    (h : S.Pairwise fun u v ↦ Complex.besselJ (n / 2) ‖u - v‖ = 0) : S.Finite := by
  refine finite_of_besselStar_eq_zero hn fun u hu v hv huv ↦ ?_
  have hr : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
  have h0 : Complex.besselJ (n / 2) ‖u - v‖ = 0 := h hu hv huv
  have e := besselJ_eq_rpow_mul_besselStar (n / 2) hr
  push_cast at e
  rw [e] at h0
  exact (mul_eq_zero.1 (by exact_mod_cast h0)).resolve_left (Real.rpow_pos_of_pos hr _).ne'

/-- **Theorem 2.** -/
theorem theorem2 (hn : 1 < n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ¬ ∃ S : Set (Rn n),
      IsOrthogonalKernelBasis k (ballMeasure n a) (K k) S := by
  exact exists_forall_not_isOrthogonalKernelBasis hn ha hK

end PolyInterp
