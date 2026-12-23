/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Domain.Kernel
import PolyInterp.Hilbert.Density

/-!
# Separation and Carleson measures in a convex domain

Theorems 5 and 6 of the paper, for every anisotropic distance. See `blueprint/E_domain.md`.

## Implementation notes

* Sufficiency in Theorem 6 reproduces `p²` with the kernel of degree `2 k`, as in the paper.
* NOTEBOOK: the proof of Theorem 5 in the paper takes the second point in the tangent ball of the
  first one; this need not hold near the boundary. `exists_abs_sub_le` goes through a third point
  that is in the adapted balls of both (`exists_mem_adaptedBall`).
* The disjointness of the balls in Theorem 5 uses the triangle inequality of `modelDist`, since an
  anisotropic distance need not satisfy it.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)} {K : ℕ → Rn n → Rn n → ℝ} {ρ : Rn n → Rn n → ℝ}

/-- The sizes of two degrees `k ≤ m ≤ 2 k` are comparable. -/
private lemma domainSize_le_two_pow_mul {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hm : m ≤ 2 * k)
    (x : Rn n) : domainSize Ω m x ≤ 2 ^ (n + 1) * domainSize Ω k x := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hk.trans hkm
  have hm2 : (m : ℝ) ≤ 2 * k := by exact_mod_cast hm
  have h0 : 0 ≤ √(bdDist Ω x) := Real.sqrt_nonneg _
  have hden : √(bdDist Ω x) + 1 / k ≤ 2 * (√(bdDist Ω x) + 1 / m) := by
    have h : (1 : ℝ) / k ≤ 2 * (1 / m) := by
      rw [mul_one_div, div_le_div_iff₀ hk0 hm0, one_mul]
      exact hm2
    linarith
  have hnum : (m : ℝ) ^ n ≤ 2 ^ n * (k : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hm0.le hm2 n
  have hpk : (0 : ℝ) < √(bdDist Ω x) + 1 / k := add_pos_of_nonneg_of_pos h0 (by positivity)
  have hpm : (0 : ℝ) < √(bdDist Ω x) + 1 / m := add_pos_of_nonneg_of_pos h0 (by positivity)
  rw [domainSize, domainSize, mul_div_assoc', div_le_div_iff₀ hpm hpk]
  calc (m : ℝ) ^ n * (√(bdDist Ω x) + 1 / k)
      ≤ (2 ^ n * (k : ℝ) ^ n) * (2 * (√(bdDist Ω x) + 1 / m)) := by gcongr
    _ = 2 ^ (n + 1) * (k : ℝ) ^ n * (√(bdDist Ω x) + 1 / m) := by ring

/-- A polynomial at two points of an adapted ball: reproduce it with the kernel of the ball and use
the Lipschitz estimate of the kernel and Lemma B. -/
private lemma exists_abs_sub_le_of_isAdaptedBall (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {r C₀ : ℝ} (hr : 0 < r) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ k : ℕ, 1 ≤ k → ∀ q ∈ polySpace n k, ∀ x ∈ Ω, ∀ p,
      IsAdaptedBall Ω r C₀ x p → ∀ z ∈ ball p r, modelDist Ω x z ≤ δ / k →
        |q x - q z| ≤ C * (k * modelDist Ω x z) * √(domainSize Ω k x) * √(∫ w in Ω, q w ^ 2) := by
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  have hloc := hΩ.isLocalized hn
  have hμ := hΩ.isAdmissible
  obtain ⟨γ₀, hγ₀, hB⟩ := hloc.exists_lintegral_le le_rfl
  obtain ⟨CB, hCB, hI⟩ := hB γ₀ le_rfl
  obtain ⟨Cs, δ, hCs, hδ, hsub⟩ := exists_abs_scaledKernel_sub_le (C₀ := C₀) hn hΩ hφ hr γ₀
  refine ⟨Cs * √CB, δ, by positivity, hδ, fun k hk q hq x hx p hp z hz hxz ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hV := domainSize_pos Ω hk x
  set g : Rn n → ℝ := fun y ↦ scaledKernel φ k p r x y - scaledKernel φ k p r z y with hg
  have hker : ∀ w, Continuous fun y ↦ scaledKernel φ k p r w y :=
    continuous_scaledKernel φ k p r
  have hgc : Continuous g := (hker x).sub (hker z)
  have hqc := continuous_of_mem_polySpace hq
  have hνμ : volume.restrict (ball p r) ≤ volume.restrict Ω := Measure.restrict_mono_set _ hp.subset
  have hint : ∀ f : Rn n → ℝ, Continuous f → Integrable f (volume.restrict (ball p r)) :=
    fun f hf ↦ (hμ.integrable hf).mono_measure hνμ
  have hrep : q x - q z = ∫ y in ball p r, g y * q y := by
    simp only [hg, sub_mul]
    rw [integral_sub (hint _ (by exact (hker x).mul hqc)) (hint _ (by exact (hker z).mul hqc)),
      setIntegral_scaledKernel_mul hn hφ hk hq p hr,
      setIntegral_scaledKernel_mul hn hφ hk hq p hr]
  set M : ℝ := Cs * (k * modelDist Ω x z) * domainSize Ω k x with hM
  have hρ : 0 ≤ modelDist Ω x z := add_nonneg dist_nonneg (abs_nonneg _)
  have : 0 ≤ M := by positivity
  have hg2 : ∫ y in ball p r, g y ^ 2 ≤ M ^ 2 * (CB * (domainSize Ω k x)⁻¹) := by
    have hle : ∀ y ∈ ball p r, g y ^ 2 ≤
        M ^ 2 * (1 / (1 + k * modelDist Ω x y) ^ γ₀) := by
      intro y hy
      have hρy : 0 ≤ modelDist Ω x y := add_nonneg dist_nonneg (abs_nonneg _)
      have h1 : (1 : ℝ) ≤ 1 + k * modelDist Ω x y :=
        le_add_of_nonneg_right (mul_nonneg hk0.le hρy)
      have ht := Real.one_le_rpow h1 hγ₀.le
      have h := hsub k hk x hx p hp z hz hxz y hy
      refine (sq_le_sq.2 (h.trans (le_abs_self _))).trans ?_
      rw [← hM, div_pow, mul_one_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (one_pos.trans_le ht)
        (le_self_pow₀ ht two_ne_zero)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ g y ^ 2) (hint _ (hgc.pow 2))
        (Eventually.of_forall fun y ↦ sq_nonneg (g y)), ENNReal.ofReal_mul (sq_nonneg M)]
    have hI' := hI k hk x hx
    simp only [Real.rpow_zero, zero_sub, Real.rpow_neg_one,
      Measure.restrict_restrict_of_subset (Subset.refl Ω)] at hI'
    refine le_trans ?_ (mul_le_mul_right hI' _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_)
      (lintegral_mono_set hp.subset)
    rw [← ENNReal.ofReal_mul (sq_nonneg M)]
    exact ENNReal.ofReal_le_ofReal (hle y hy)
  have hcs := sq_integral_mul_le (ν := volume.restrict (ball p r)) (f := g) (g := q)
    ((memLp_two_iff_integrable_sq hgc.aestronglyMeasurable).2 (hint _ (hgc.pow 2)))
    ((memLp_two_iff_integrable_sq hqc.aestronglyMeasurable).2 (hint _ (hqc.pow 2)))
  have hq2 : ∫ y in ball p r, q y ^ 2 ≤ ∫ y in Ω, q y ^ 2 :=
    integral_mono_measure hνμ (Eventually.of_forall fun y ↦ sq_nonneg _)
      (hμ.integrable (hqc.pow 2))
  have hI0 : 0 ≤ ∫ y in Ω, q y ^ 2 := integral_nonneg fun y ↦ sq_nonneg _
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [hrep]
  refine hcs.trans ((mul_le_mul hg2 hq2 (integral_nonneg fun y ↦ sq_nonneg _)
    (by positivity)).trans_eq ?_)
  simp only [mul_pow, Real.sq_sqrt hCB.le, Real.sq_sqrt hV.le, Real.sq_sqrt hI0, hM]
  field_simp

/-- The polynomials vary slowly at the scale `1 / k` of the anisotropic distance. -/
theorem IsSmoothConvexDomain.exists_abs_sub_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ x ∈ Ω, ∀ y ∈ Ω,
      modelDist Ω x y ≤ δ / k → |p x - p y| ≤
        C * (k * modelDist Ω x y) * √(domainSize Ω k x) * √(∫ z in Ω, p z ^ 2) := by
  obtain ⟨r, C, δ₁, hr, hC, hδ₁, hmid⟩ := hΩ.exists_mem_adaptedBall hn
  obtain ⟨C₁, δ₂, hC₁, hδ₂, hsub⟩ := exists_abs_sub_le_of_isAdaptedBall (C₀ := C) hn hΩ hr
  have hloc := hΩ.isLocalized hn
  obtain ⟨Cv, qv, hCv, hqv, hsize⟩ := hloc.exists_size_le
  set δ : ℝ := min δ₁ (δ₂ / C)
  have hδ : 0 < δ := lt_min hδ₁ (div_pos hδ₂ hC)
  set M : ℝ := Cv * (1 + δ) ^ qv with hM
  have hM0 : 0 < M := by positivity
  refine ⟨C₁ * C * (1 + √M), δ, by positivity, hδ, fun k hk p hp x hx y hy hxy ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hρ : 0 ≤ modelDist Ω x y := add_nonneg dist_nonneg (abs_nonneg _)
  obtain ⟨a, b, z, ha, hb, hza, hzb, hxz, hyz⟩ :=
    hmid x hx y hy (hxy.trans ((div_le_self hδ.le hk1).trans (min_le_left _ _)))
  have hsmall : C * modelDist Ω x y ≤ δ₂ / k := by
    refine (mul_le_mul_of_nonneg_left hxy hC.le).trans ?_
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hk0.le
    exact (le_div_iff₀' hC).1 (min_le_right _ _)
  have h1 := hsub k hk p hp x hx a ha z hza (hxz.trans hsmall)
  have h2 := hsub k hk p hp y hy b hb z hzb (hyz.trans hsmall)
  have hVy : √(domainSize Ω k y) ≤ √M * √(domainSize Ω k x) := by
    rw [← Real.sqrt_mul hM0.le]
    refine Real.sqrt_le_sqrt ((hsize k hk x hx y hy).trans ?_)
    have h3 : k * modelDist Ω x y ≤ δ := (le_div_iff₀' hk0).1 hxy
    rw [hM, mul_right_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCv.le)
      (domainSize_pos Ω hk x).le
    exact Real.rpow_le_rpow (add_nonneg zero_le_one (mul_nonneg hk0.le hρ)) (by linarith) hqv
  set N := √(∫ w in Ω, p w ^ 2)
  set t := C₁ * (k * (C * modelDist Ω x y)) with ht
  have : 0 ≤ t := by positivity
  have h1' : |p x - p z| ≤ t * √(domainSize Ω k x) * N := by
    refine h1.trans ?_
    rw [ht]
    gcongr
  have h2' : |p y - p z| ≤ t * (√M * √(domainSize Ω k x)) * N := by
    refine h2.trans ?_
    rw [ht]
    gcongr
  have h3 := abs_sub_le (p x) (p z) (p y)
  rw [abs_sub_comm (p z)] at h3
  refine h3.trans ((add_le_add h1' h2').trans_eq ?_)
  rw [ht]
  ring

/-- **Theorem 5**: the points of `Λ k` are at distance at least `ε / k`. Only the Riesz–Fischer
property is needed. -/
theorem IsRieszFischer.exists_separated (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hρ : IsAnisotropicDist Ω ρ) (hK : IsPolyKernel (volume.restrict Ω) K)
    {Λ : ℕ → Finset (Rn n)} (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω)
    (hΛ : IsRieszFischer (volume.restrict Ω) K Λ) :
    ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → (Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / k ≤ ρ x y := by
  classical
  have hμ := hΩ.isAdmissible
  obtain ⟨Cρ, hCρ, hcomp⟩ := hρ
  obtain ⟨Cp, hCp, hint⟩ := hΛ.exists_interpolant hμ hK
  obtain ⟨Cs, δ, hCs, hδ, hsub⟩ := hΩ.exists_abs_sub_le hn
  obtain ⟨Cd, hCd, hdiag⟩ := hΩ.exists_diag_bounds hn hK
  set E : ℝ := Cs ^ 2 * Cd * Cp with hE
  have hE0 : 0 < E := by positivity
  set η : ℝ := min δ (√E)⁻¹
  have hη : 0 < η := lt_min hδ (inv_pos.2 (Real.sqrt_pos.2 hE0))
  refine ⟨Cρ⁻¹ * η, mul_pos (inv_pos.2 hCρ) hη, fun k hk b hb c hc hbc ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hbΩ := hΛΩ k hb
  have hcΩ := hΛΩ k hc
  have hρ0 : 0 ≤ modelDist Ω b c := add_nonneg dist_nonneg (abs_nonneg _)
  suffices h : η / k ≤ modelDist Ω b c by
    refine le_trans ?_ (hcomp b hbΩ c hcΩ).1
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 hCρ.le)
  by_contra hlt
  rw [not_le, lt_div_iff₀' hk0] at hlt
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
  have hnorm' : ∫ x in Ω, p x ^ 2 ≤ Cp := by
    refine hnorm.trans (le_of_eq ?_)
    simp [ite_pow, Finset.mem_coe.1 hb]
  have hsmall : modelDist Ω b c ≤ δ / k := by
    rw [le_div_iff₀' hk0]
    exact hlt.le.trans (min_le_left _ _)
  have h := hsub k hk p hp b hbΩ c hcΩ hsmall
  rw [hpb, hpc, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hV := domainSize_pos Ω hk b
  have hVK : domainSize Ω k b ≤ Cd * K k b b := (inv_mul_le_iff₀ hCd).1 (hdiag k hk b hbΩ).1
  have hI0 : 0 ≤ ∫ x in Ω, p x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  simp only [mul_pow, Real.sq_sqrt hKb.le, Real.sq_sqrt hV.le, Real.sq_sqrt hI0] at h2
  set t : ℝ := k * modelDist Ω b c with ht
  have ht0 : 0 ≤ t := mul_nonneg hk0.le hρ0
  have h3 : K k b b ≤ E * t ^ 2 * K k b b := by
    have h2' : K k b b ≤ Cs ^ 2 * t ^ 2 * domainSize Ω k b * ∫ x in Ω, p x ^ 2 := by
      rw [ht, mul_pow (k : ℝ)]
      exact h2
    refine h2'.trans ?_
    calc Cs ^ 2 * t ^ 2 * domainSize Ω k b * ∫ x in Ω, p x ^ 2
        ≤ Cs ^ 2 * t ^ 2 * (Cd * K k b b) * Cp := by gcongr
      _ = E * t ^ 2 * K k b b := by rw [hE]; ring
  have h4 : 1 ≤ E * t ^ 2 := le_of_mul_le_mul_right (by rwa [one_mul]) hKb
  have h5 : √E * t < 1 := by
    have := hlt.trans_le (min_le_right _ _)
    rwa [← one_div, lt_div_iff₀' (Real.sqrt_pos.2 hE0)] at this
  have h6 : (√E * t) ^ 2 < 1 :=
    pow_lt_one₀ (mul_nonneg (Real.sqrt_nonneg _) ht0) h5 two_ne_zero
  rw [mul_pow, Real.sq_sqrt hE0.le] at h6
  exact absurd h4 (not_le.2 h6)

/-- **Theorem 5**: the balls `B(λ, ε / k)` are pairwise disjoint. -/
theorem IsRieszFischer.exists_pairwiseDisjoint (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hρ : IsAnisotropicDist Ω ρ) (hK : IsPolyKernel (volume.restrict Ω) K)
    {Λ : ℕ → Finset (Rn n)} (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω)
    (hΛ : IsRieszFischer (volume.restrict Ω) K Λ) :
    ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (Λ k : Set (Rn n)).PairwiseDisjoint fun x ↦ distBall ρ Ω x (ε / k) := by
  obtain ⟨ε, hε, hsep⟩ := hΛ.exists_separated hn hΩ hρ hK hΛΩ
  obtain ⟨Cρ, hCρ, hcomp⟩ := hρ
  have hloc := hΩ.isLocalized hn
  refine ⟨ε / (2 * Cρ ^ 2), by positivity, fun k hk b hb c hc hbc ↦ ?_⟩
  refine Set.disjoint_left.2 fun w hwb hwc ↦ ?_
  have hbΩ := hΛΩ k hb
  have hcΩ := hΛΩ k hc
  have hmodel : ∀ a ∈ Ω, w ∈ distBall ρ Ω a (ε / (2 * Cρ ^ 2) / k) →
      modelDist Ω a w < Cρ * (ε / (2 * Cρ ^ 2) / k) := by
    intro a ha hw
    exact (inv_mul_lt_iff₀ hCρ).1 ((hcomp a ha w hw.1).1.trans_lt hw.2)
  have h1 := hmodel b hbΩ hwb
  have h2 := hmodel c hcΩ hwc
  have h3 := hloc.dist_triangle b hbΩ w hwb.1 c hcΩ
  rw [hloc.dist_comm w hwb.1 c hcΩ] at h3
  have h4 : ρ b c < ε / k := by
    refine (hcomp b hbΩ c hcΩ).2.trans_lt ?_
    have e : ε / (k : ℝ) = Cρ * (Cρ * (ε / (2 * Cρ ^ 2) / k) + Cρ * (ε / (2 * Cρ ^ 2) / k)) := by
      field_simp
      ring
    rw [e]
    exact mul_lt_mul_of_pos_left (h3.trans_lt (add_lt_add h1 h2)) hCρ
  exact absurd (hsep k hk hb hc hbc) (not_le.2 h4)

/-- A polynomial of degree at most `k` is bounded at a point by its integral against the kernel
`V_k(x) (1 + k ρ(x, y))^{-γ}`: reproduce `p²` with the kernel of degree `2 k`. -/
private lemma exists_sq_le_lintegral (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ x ∈ Ω,
      ENNReal.ofReal (p x ^ 2) ≤
        ∫⁻ y in Ω, ENNReal.ofReal (domainSize Ω k x / (1 + k * modelDist Ω x y) ^ γ) *
          (ENNReal.ofReal D * ENNReal.ofReal (p y ^ 2)) := by
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  have hμ := hΩ.isAdmissible
  obtain ⟨r, C₀, hr, -, had⟩ := hΩ.exists_isAdaptedBall hn
  obtain ⟨C, hC, hdec⟩ := exists_abs_scaledKernel_le (C₀ := C₀) hn hΩ hφ hr γ
  set D : ℝ := C * 2 ^ (n + 1)
  have hD : 0 < D := by positivity
  refine ⟨D, hD, fun k hk p hp x hx ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : 1 ≤ 2 * k := by omega
  obtain ⟨a, ha⟩ := had x hx
  have hp2 : (fun y ↦ p y ^ 2) ∈ polySpace n (2 * k) := by
    simpa only [sq, two_mul] using mul_mem_polySpace hp hp
  have hpc := continuous_of_mem_polySpace hp
  have hV := domainSize_pos Ω hk x
  set w : Rn n → ℝ := fun y ↦ domainSize Ω k x / (1 + k * modelDist Ω x y) ^ γ with hw
  have hbase : ∀ y, (1 : ℝ) ≤ 1 + k * modelDist Ω x y := fun y ↦
    le_add_of_nonneg_right (mul_nonneg hk0.le (add_nonneg dist_nonneg (abs_nonneg _)))
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦
    div_nonneg hV.le (Real.rpow_nonneg (zero_le_one.trans (hbase y)) _)
  have hker := continuous_scaledKernel φ (2 * k) a r x
  have hνμ : volume.restrict (ball a r) ≤ volume.restrict Ω := Measure.restrict_mono_set _ ha.subset
  have hpt : ∀ y ∈ ball a r, scaledKernel φ (2 * k) a r x y * p y ^ 2 ≤ w y * (D * p y ^ 2) := by
    intro y hy
    have h := hdec (2 * k) h2k x hx a ha y hy
    have hV2 := domainSize_le_two_pow_mul (Ω := Ω) hk (by omega : k ≤ 2 * k) le_rfl x
    have ht : (1 + k * modelDist Ω x y) ^ γ ≤ (1 + (2 * k : ℕ) * modelDist Ω x y) ^ γ := by
      refine Real.rpow_le_rpow (zero_le_one.trans (hbase y)) ?_ hγ
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
        (add_nonneg dist_nonneg (abs_nonneg _)))
      exact_mod_cast (by omega : k ≤ 2 * k)
    have htpos := Real.rpow_pos_of_pos (one_pos.trans_le (hbase y)) γ
    have hL : scaledKernel φ (2 * k) a r x y ≤ D * w y := by
      refine (le_abs_self _).trans (h.trans ?_)
      rw [hw]
      dsimp only
      rw [mul_div_assoc', show D = C * 2 ^ (n + 1) from rfl, mul_assoc]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hV2 hC.le) htpos ht
    exact (mul_le_mul_of_nonneg_right hL (sq_nonneg _)).trans_eq (by ring)
  have hwc : ContinuousOn (fun y ↦ w y * (D * p y ^ 2)) univ := by
    have hbd : Continuous fun y ↦ bdDist Ω y := continuous_infDist_pt _
    have hρ : Continuous fun y ↦ modelDist Ω x y :=
      (continuous_const.dist continuous_id).add (continuous_const.sub hbd.sqrt).abs
    have hden : Continuous fun y ↦ (1 + k * modelDist Ω x y) ^ γ :=
      (continuous_const.add (continuous_const.mul hρ)).rpow_const fun _ ↦ Or.inr hγ
    exact ((continuous_const.div hden fun y ↦
      (Real.rpow_pos_of_pos (one_pos.trans_le (hbase y)) _).ne').mul
        (continuous_const.mul (hpc.pow 2))).continuousOn
  have hFc := continuousOn_univ.1 hwc
  have hreal : p x ^ 2 ≤ ∫ y in ball a r, w y * (D * p y ^ 2) := by
    rw [← setIntegral_scaledKernel_mul hn hφ h2k hp2 a hr x]
    exact setIntegral_mono_on ((hμ.integrable (hker.mul (hpc.pow 2))).mono_measure hνμ)
      ((hμ.integrable hFc).mono_measure hνμ) measurableSet_ball hpt
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal ((hμ.integrable hFc).mono_measure hνμ)
    (Eventually.of_forall fun y ↦ mul_nonneg (hw0 y) (mul_nonneg hD.le (sq_nonneg _)))]
  refine le_trans (le_of_eq (lintegral_congr fun y ↦ ?_)) (lintegral_mono_set ha.subset)
  rw [ENNReal.ofReal_mul (hw0 y), ENNReal.ofReal_mul hD.le]

/-- **Sufficiency** of the condition of Theorem 6, with the size in place of the volume. -/
private lemma exists_lintegral_sq_le_of_ball (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ (ν : Measure (Rn n)) (A : ℝ≥0),
      (∀ x ∈ Ω, ν (distBall (modelDist Ω) Ω x (ε / k)) ≤
        A * ENNReal.ofReal (domainSize Ω k x)⁻¹) →
        ∀ p ∈ polySpace n k, ∫⁻ x in Ω, ENNReal.ofReal (p x ^ 2) ∂ν ≤
          C * A * ∫⁻ x in Ω, ENNReal.ofReal (p x ^ 2) := by
  obtain ⟨γ₀, hγ₀, h⟩ := (hΩ.isLocalized hn).exists_lintegral_le_of_ball
  obtain ⟨C, hC⟩ := h γ₀ le_rfl ε hε
  obtain ⟨D, -, hsq⟩ := exists_sq_le_lintegral hn hΩ hγ₀.le
  refine ⟨C * D.toNNReal, fun k hk ν A hν p hp ↦ ?_⟩
  have hm : Measurable fun y ↦ ENNReal.ofReal (p y ^ 2) :=
    ((continuous_of_mem_polySpace hp).pow 2).measurable.ennreal_ofReal
  refine (hC k hk ν A hν (fun y ↦ ENNReal.ofReal (p y ^ 2))
    (fun y ↦ ENNReal.ofReal D * ENNReal.ofReal (p y ^ 2)) (hm.const_mul _)
    fun x hx ↦ ?_).trans_eq ?_
  · rw [Measure.restrict_restrict_of_subset (Subset.refl Ω)]
    exact hsq k hk p hp x hx
  rw [Measure.restrict_restrict_of_subset (Subset.refl Ω), lintegral_const_mul _ hm,
    ENNReal.coe_mul, ← ENNReal.ofReal.eq_def]
  ring

/-- **Necessity** of the condition of Theorem 6, for the balls of `modelDist`: test with the peak
polynomials. -/
private lemma exists_measure_ball_le_of_isCarleson (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {ν : ℕ → Measure (Rn n)} (hc : IsCarleson Ω (volume.restrict Ω) ν) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω,
      ν k (distBall (modelDist Ω) Ω x (R / k)) ≤ C * ENNReal.ofReal (domainSize Ω k x)⁻¹ := by
  obtain ⟨Cc, hc⟩ := hc
  have hμ := hΩ.isAdmissible
  have hloc := hΩ.isLocalized hn
  obtain ⟨Cp, ε, hCp, hε, hpeak⟩ := hΩ.exists_peak hn
  obtain ⟨Cm, hCm⟩ := hloc.exists_measure_ball_le hε R
  set A : ℝ≥0 := Cc * Cp.toNNReal with hA
  refine ⟨Cm * A, fun k hk x hx ↦ ?_⟩
  rw [ENNReal.coe_mul]
  refine hCm k hk (ν k) A (fun z hz ↦ ?_) x hx
  obtain ⟨q, hq, h1, h2⟩ := hpeak k hk z hz
  have hlow : ∀ y ∈ distBall (modelDist Ω) Ω z (ε / k), 1 ≤ ENNReal.ofReal (q y ^ 2) :=
    fun y hy ↦ ENNReal.one_le_ofReal.2 (one_le_pow₀ (h1 y hy))
  calc ν k (distBall (modelDist Ω) Ω z (ε / k))
      = ∫⁻ _ in distBall (modelDist Ω) Ω z (ε / k), 1 ∂ν k := (setLIntegral_one _).symm
    _ ≤ ∫⁻ y in distBall (modelDist Ω) Ω z (ε / k), ENNReal.ofReal (q y ^ 2) ∂ν k :=
        setLIntegral_mono' (hloc.measurableSet_distBall _ _) hlow
    _ ≤ ∫⁻ y in Ω, ENNReal.ofReal (q y ^ 2) ∂ν k := lintegral_mono_set fun y
        (hy : y ∈ distBall (modelDist Ω) Ω z (ε / k)) ↦ hy.1
    _ ≤ Cc * ∫⁻ y in Ω, ENNReal.ofReal (q y ^ 2) := hc k hk q hq
    _ ≤ Cc * ENNReal.ofReal (Cp * (domainSize Ω k z)⁻¹) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ q y ^ 2)
          (hμ.integrable ((continuous_of_mem_polySpace hq).pow 2))
          (Eventually.of_forall fun y ↦ sq_nonneg _), ← div_eq_mul_inv]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _
    _ = A * ENNReal.ofReal (domainSize Ω k z)⁻¹ := by
        rw [hA, ENNReal.ofReal_mul hCp.le, ENNReal.coe_mul, mul_assoc, ← ENNReal.ofReal.eq_def]

/-- **Theorem 6.** The measures `ν k` are Carleson measures for `(P_k, χ_Ω dV)` if and only if
`ν_k(B(x, 1 / k)) ≤ C V(B(x, 1 / k))`. -/
theorem IsSmoothConvexDomain.isCarleson_iff (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hρ : IsAnisotropicDist Ω ρ) (ν : ℕ → Measure (Rn n)) :
    IsCarleson Ω (volume.restrict Ω) ν ↔
      ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω,
        ν k (distBall ρ Ω x (1 / k)) ≤ C * volume (distBall ρ Ω x (1 / k)) := by
  obtain ⟨Cρ, hCρ, hcomp⟩ := hρ
  have hloc := hΩ.isLocalized hn
  -- the balls of `ρ` and of `modelDist` are comparable
  have hout : ∀ k : ℕ, ∀ x ∈ Ω, distBall ρ Ω x (1 / k) ⊆
      distBall (modelDist Ω) Ω x (Cρ / k) := fun k x hx y hy ↦ by
    refine ⟨hy.1, ?_⟩
    rw [div_eq_mul_one_div]
    exact (inv_mul_lt_iff₀ hCρ).1 ((hcomp x hx y hy.1).1.trans_lt hy.2)
  have hin : ∀ k : ℕ, ∀ x ∈ Ω, distBall (modelDist Ω) Ω x (Cρ⁻¹ / k) ⊆
      distBall ρ Ω x (1 / k) := fun k x hx y hy ↦ by
    refine ⟨hy.1, (hcomp x hx y hy.1).2.trans_lt ?_⟩
    have h := mul_lt_mul_of_pos_left hy.2 hCρ
    rwa [mul_div_assoc', mul_inv_cancel₀ hCρ.ne'] at h
  constructor
  · intro hc
    obtain ⟨C, hC⟩ := exists_measure_ball_le_of_isCarleson hn hΩ hc Cρ
    obtain ⟨c, hc0, hlow⟩ := hloc.exists_le_measure Cρ⁻¹ (inv_pos.2 hCρ)
    have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc0).ne'
    set C' : ℝ≥0∞ := C / ENNReal.ofReal c
    have htop : C' ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hc'
    refine ⟨C'.toNNReal, fun k hk x hx ↦ ?_⟩
    rw [ENNReal.coe_toNNReal htop]
    have hvol : ENNReal.ofReal (c / domainSize Ω k x) ≤ volume (distBall ρ Ω x (1 / k)) :=
      (hlow k hk x hx).trans ((Measure.restrict_apply_le _ _).trans (measure_mono (hin k x hx)))
    refine (measure_mono (hout k x hx)).trans ((hC k hk x hx).trans ?_)
    have e : (C : ℝ≥0∞) * ENNReal.ofReal (domainSize Ω k x)⁻¹ =
        C' * ENNReal.ofReal (c / domainSize Ω k x) := by
      rw [div_eq_mul_inv c, ENNReal.ofReal_mul hc0.le, ← mul_assoc,
        ENNReal.div_mul_cancel hc' ENNReal.ofReal_ne_top]
    rw [e]
    exact mul_le_mul_right hvol _
  · rintro ⟨C, hC⟩
    obtain ⟨C₂, Q, hC₂, -, hup⟩ := hloc.exists_measure_le
    obtain ⟨Cs, hs⟩ := exists_lintegral_sq_le_of_ball hn hΩ (inv_pos.2 hCρ)
    set R : ℝ := max 1 Cρ
    set A : ℝ≥0 := C * (C₂ * R ^ Q).toNNReal with hA
    refine ⟨Cs * A, fun k hk p hp ↦ ?_⟩
    rw [ENNReal.coe_mul]
    refine hs k hk (ν k) A (fun x hx ↦ ?_) p hp
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hsub : distBall ρ Ω x (1 / k) ⊆ distBall (modelDist Ω) Ω x (R / k) := fun y hy ↦
      ⟨hy.1, (hout k x hx hy).2.trans_le (div_le_div_of_nonneg_right (le_max_right _ _) hk0.le)⟩
    have hvol : volume (distBall ρ Ω x (1 / k)) ≤
        ENNReal.ofReal (C₂ * R ^ Q / domainSize Ω k x) := by
      refine le_trans ?_ (hup k hk x hx R (le_max_left _ _))
      rw [Measure.restrict_eq_self volume fun y
        (hy : y ∈ distBall (modelDist Ω) Ω x (R / k)) ↦ hy.1]
      exact measure_mono hsub
    refine (measure_mono (hin k x hx)).trans ((hC k hk x hx).trans
      ((mul_le_mul_right hvol _).trans_eq ?_))
    rw [hA, ENNReal.coe_mul, mul_assoc, ← ENNReal.ofReal.eq_def,
      ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]

/-- The Bessel inequality in degree `k + 1` for a separated sequence, used in the proof of
Theorem 1. -/
theorem IsSmoothConvexDomain.exists_sum_le_succ (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {Λ : ℕ → Finset (Rn n)}
    (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω)
    (hΛ : ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / k ≤ modelDist Ω x y) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n (k + 1),
      ∑ b ∈ Λ k, p b ^ 2 / K k b b ≤ C * ∫ x in Ω, p x ^ 2 := by
  have hμ := hΩ.isAdmissible
  obtain ⟨ε, hε, hsep⟩ := hΛ
  obtain ⟨Cd, hCd, hdiag⟩ := hΩ.exists_diag_bounds hn hK
  obtain ⟨A, hA⟩ := (hΩ.isLocalized hn).exists_sum_dirac_le hε
    (show 0 < (Cd * 2 ^ (n + 1))⁻¹ by positivity) 1
  obtain ⟨Cs, hs⟩ := exists_lintegral_sq_le_of_ball hn hΩ one_pos
  refine ⟨(Cs * A : ℝ≥0), fun k hk p hp ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : 1 ≤ k + 1 := by omega
  set ν : Measure (Rn n) := ∑ b ∈ Λ k, ENNReal.ofReal (K k b b)⁻¹ • Measure.dirac b with hν
  have hsep' : (Λ k : Set (Rn n)).Pairwise fun x y ↦ ε / (k + 1 : ℕ) ≤ modelDist Ω x y :=
    (hsep k hk).mono' fun x y h ↦ le_trans
      (div_le_div_of_nonneg_left hε.le hk0 (by exact_mod_cast Nat.le_succ k)) h
  have hβ : ∀ b ∈ Λ k, (Cd * 2 ^ (n + 1))⁻¹ * domainSize Ω (k + 1) b ≤ K k b b := by
    intro b hb
    have h1 := domainSize_le_two_pow_mul (Ω := Ω) hk (Nat.le_succ k) (by omega) b
    have h2 : domainSize Ω k b ≤ Cd * K k b b :=
      (inv_mul_le_iff₀ hCd).1 (hdiag k hk b (hΛΩ k hb)).1
    rw [inv_mul_le_iff₀ (by positivity), mul_comm Cd, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h := hs (k + 1) hk1 ν A (hA (k + 1) hk1 (Λ k) (fun b ↦ K k b b) (hΛΩ k) hsep' hβ) p hp
  have hsum : ∫⁻ x in Ω, ENNReal.ofReal (p x ^ 2) ∂ν =
      ENNReal.ofReal (∑ b ∈ Λ k, p b ^ 2 / K k b b) := by
    classical
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦
        div_nonneg (sq_nonneg _) (hK.diag_pos hμ k b).le, hν, ← Measure.sum_coe_finset,
      Measure.restrict_sum _ hΩ.isOpen.measurableSet, lintegral_sum_measure, tsum_fintype,
      ← Finset.sum_coe_sort (Λ k)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Measure.restrict_smul, lintegral_smul_measure, setLIntegral_dirac,
      ite_eq_left (hΛΩ k b.property), smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2
        (hK.diag_pos hμ k b).le), inv_mul_eq_div]
  have hp0 : 0 ≤ ∫ x in Ω, p x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  rw [hsum, ← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ p y ^ 2)
    (hμ.integrable ((continuous_of_mem_polySpace hp).pow 2))
    (Eventually.of_forall fun y ↦ sq_nonneg _), ← ENNReal.coe_mul,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _) hp0)] at h
  exact h

end PolyInterp
