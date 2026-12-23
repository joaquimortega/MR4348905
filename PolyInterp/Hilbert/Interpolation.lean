/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Hilbert.OffDiagonal
public import PolyInterp.Hilbert.Transport

/-!
# The transport estimate for interpolating sequences

The dual basis of the normalized kernels of an interpolating sequence gives a transport plan between
the measures of the points and measures below the Bergman measures. The file has the proof of the
paper, from the Bessel inequality in degree `k + 1`, and a version without that hypothesis, which
splits off the part of the kernels orthogonal to `P_{k-1}`. Copied, with `M = ℝⁿ` and without
weight, from `RealSampling/Hilbert/Interpolation.lean` of the project MR3805019.
See `blueprint/A_hilbert.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {μ : Measure (Rn n)} {K : ℕ → Rn n → Rn n → ℝ} {Λ : ℕ → Finset (Rn n)}

/-- A real inequality that is used to cancel a norm. -/
theorem le_mul_of_sq_le_mul {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hC : 0 ≤ C)
    (h : x ^ 2 ≤ C * y * x) : x ≤ C * y := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hC hy
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0

/-- The Cauchy–Schwarz inequality in `L²`, for the squares. -/
theorem sq_integral_mul_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (∫ x, f x * g x ∂ν) ^ 2 ≤ (∫ x, f x ^ 2 ∂ν) * ∫ x, g x ^ 2 ∂ν := by
  have h := abs_sum_integral_mul_le (ν := ν) ({()} : Finset Unit) (u := fun _ ↦ f)
    (g := fun _ ↦ g) (fun _ _ ↦ hf) (fun _ _ ↦ hg) le_rfl le_rfl
  simp only [Finset.sum_singleton] at h
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (Real.sq_sqrt ?_)
  exact mul_nonneg (integral_nonneg fun x ↦ sq_nonneg _) (integral_nonneg fun x ↦ sq_nonneg _)

/-- The pairing with a combination of normalized kernels: `⟨p, κ_a⟩ = p(a) / √K(a, a)`. -/
theorem integral_mul_sum_normalizedKernel (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K) {k : ℕ}
    {p : Rn n → ℝ} (hp : p ∈ polySpace n k) (s : Finset (Rn n)) (c : Rn n → ℝ) :
    ∫ x, p x * ∑ a ∈ s, c a * normalizedKernel (K k) a x ∂μ =
      ∑ a ∈ s, c a * (p a / √(K k a a)) := by
  have hV := hμ.isL2Space k
  have hvmem : ∀ a, normalizedKernel (K k) a ∈ polySpace n k := fun a ↦
    (hK k).div_const_mem a _
  have h1 : ∀ a, ∫ x, p x * normalizedKernel (K k) a x ∂μ = p a / √(K k a a) := fun a ↦ by
    rw [← (hK k).reproducing p hp a, ← integral_div]
    congr 1 with x
    simp only [normalizedKernel]
    ring
  simp only [Finset.mul_sum, mul_left_comm (p _)]
  rw [integral_finsetSum _ fun a _ ↦ (hV.integrable_mul hp (hvmem a)).const_mul _]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul, h1]

/-- A combination of normalized kernels of degree `k` belongs to `P_k`. -/
theorem sum_normalizedKernel_mem (hK : IsPolyKernel μ K) (k : ℕ) (s : Finset (Rn n))
    (c : Rn n → ℝ) : (fun x ↦ ∑ a ∈ s, c a * normalizedKernel (K k) a x) ∈ polySpace n k := by
  have : (fun x ↦ ∑ a ∈ s, c a * normalizedKernel (K k) a x) =
      ∑ a ∈ s, c a • normalizedKernel (K k) a := by
    funext x
    simp
  rw [this]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ((hK k).div_const_mem a _)

/-- The Bessel property in terms of the point values (1.2). -/
theorem bessel_iff (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K) {C : ℝ} (hC : 0 < C) (k : ℕ)
    (S : Finset (Rn n)) :
    (∀ c : Rn n → ℝ, ∫ x, (∑ a ∈ S, c a * normalizedKernel (K k) a x) ^ 2 ∂μ ≤
        C * ∑ a ∈ S, c a ^ 2) ↔
      ∀ p ∈ polySpace n k, ∑ a ∈ S, p a ^ 2 / K k a a ≤ C * ∫ x, p x ^ 2 ∂μ := by
  have hV := hμ.isL2Space k
  have hdiv : ∀ (p : Rn n → ℝ) a, p a ^ 2 / K k a a = (p a / √(K k a a)) ^ 2 := fun p a ↦ by
    rw [div_pow, Real.sq_sqrt (hK.diag_pos hμ k a).le]
  simp only [hdiv]
  have hsum0 : ∀ c : Rn n → ℝ, 0 ≤ ∑ a ∈ S, c a ^ 2 := fun c ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hint0 : ∀ u : Rn n → ℝ, 0 ≤ ∫ x, u x ^ 2 ∂μ := fun u ↦
    integral_nonneg fun x ↦ sq_nonneg _
  constructor
  · intro h p hp
    set c : Rn n → ℝ := fun a ↦ p a / √(K k a a)
    have hu := sum_normalizedKernel_mem hK k S c
    have h1 := sq_integral_mul_le (hV.memLp p hp) (hV.memLp _ hu)
    rw [integral_mul_sum_normalizedKernel hμ hK hp] at h1
    simp only [← sq, c] at h1
    refine le_mul_of_sq_le_mul (hsum0 c) (hint0 p) hC.le (h1.trans ?_)
    refine (mul_le_mul_of_nonneg_left (h c) (hint0 p)).trans_eq ?_
    simp only [c]
    ring
  · intro h c
    have hu := sum_normalizedKernel_mem hK k S c
    set u : Rn n → ℝ := fun x ↦ ∑ a ∈ S, c a * normalizedKernel (K k) a x with hudef
    have h1 : ∫ x, u x ^ 2 ∂μ = ∑ a ∈ S, c a * (u a / √(K k a a)) := by
      rw [← integral_mul_sum_normalizedKernel hμ hK hu]
      simp only [sq, hudef]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq S c fun a ↦ u a / √(K k a a)
    rw [← h1] at h2
    refine le_mul_of_sq_le_mul (hint0 u) (hsum0 c) hC.le (h2.trans ?_)
    refine (mul_le_mul_of_nonneg_left (h u hu) (hsum0 c)).trans_eq ?_
    ring

/-- An interpolating set of degree `k` has at most `dim P_k` points. -/
theorem IsInterpolating.card_le (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsInterpolating μ K Λ) {k : ℕ} (hk : 1 ≤ k) : (Λ k).card ≤ dimPoly n k := by
  obtain ⟨C, hC, h⟩ := hΛ
  have hV := hμ.isL2Space k
  have := hV.finiteDimensional
  set v : Rn n → Rn n → ℝ := normalizedKernel (K k)
  have hvmem : ∀ a, v a ∈ polySpace n k := fun a ↦ (hK k).div_const_mem a _
  have hli : LinearIndependent ℝ fun a : Λ k ↦ (⟨v a, hvmem a⟩ : polySpace n k) := by
    refine Fintype.linearIndependent_iff.2 fun c hc a ↦ ?_
    let d : Rn n → ℝ := fun b ↦ if hb : b ∈ Λ k then c ⟨b, hb⟩ else 0
    have hd : ∀ b : Λ k, d b = c b := fun b ↦ by simp [d]
    have h0 : ∀ x, ∑ b ∈ Λ k, d b * v b x = 0 := fun x ↦ by
      have := congrFun (congrArg Subtype.val hc) x
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at this
      rw [← this, ← Finset.sum_coe_sort]
      simp only [hd]
    have h1 := (h k hk d).1
    replace h0 : ∀ x, ∑ b ∈ Λ k, d b * normalizedKernel (K k) b x = 0 := h0
    simp only [h0, zero_pow two_ne_zero, integral_zero] at h1
    have h2 : ∑ b ∈ Λ k, d b ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 (inv_pos.2 hC))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h2
    rw [← hd a]
    exact pow_eq_zero_iff two_ne_zero |>.1 (h2 a a.property)
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

/-- The Plancherel–Pólya inequality in degree `k` for an interpolating sequence. -/
theorem IsInterpolating.exists_sum_le (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsInterpolating μ K Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace n k,
      ∑ a ∈ Λ k, f a ^ 2 / K k a a ≤ C * ∫ x, f x ^ 2 ∂μ := by
  obtain ⟨C, hC, h⟩ := hΛ
  exact ⟨C, hC, fun k hk ↦ (bessel_iff hμ hK hC k (Λ k)).1 fun c ↦ (h k hk c).2⟩

/-- The dual functions of the normalized kernels of an interpolating set, and the second marginal
of the transport plan. -/
private theorem IsInterpolating.exists_dual (hμ : IsAdmissible μ)
    (hK : IsPolyKernel μ K) (hΛ : IsInterpolating μ K Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∃ g : Rn n → Rn n → ℝ,
      (∀ a ∈ Λ k, g a ∈ polySpace n k ∧ ∫ x, g a x ^ 2 ∂μ ≤ C ∧
        ∫ x, K k a x / √(K k a a) * g a x ∂μ = 1) ∧
      (∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂μ ≤ C * dimPoly n k) ∧
      ∀ x, 0 ≤ ∑ a ∈ Λ k, K k a x / √(K k a a) * g a x ∧
        ∑ a ∈ Λ k, K k a x / √(K k a a) * g a x ≤ K k x x := by
  classical
  have hcard : ∀ k, 1 ≤ k → (Λ k).card ≤ dimPoly n k := fun k hk ↦ hΛ.card_le hμ hK hk
  obtain ⟨C, hC, h⟩ := hΛ
  refine ⟨C, hC.le, fun k hk ↦ ?_⟩
  have hV := hμ.isL2Space k
  set ν := μ
  set v : Rn n → Rn n → ℝ := fun a x ↦ K k a x / √(K k a a)
  have hvmem : ∀ a, v a ∈ polySpace n k := fun a ↦ (hK k).div_const_mem a _
  obtain ⟨g, hg⟩ := hV.exists_dual_basis (Λ k) (fun a _ ↦ hvmem a) (inv_pos.2 hC)
    fun c ↦ (h k hk c).1
  set W := Submodule.span ℝ (v '' (Λ k : Set (Rn n)))
  have hWV : W ≤ polySpace n k := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, _, rfl⟩
    exact hvmem a
  have hgC : ∀ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν ≤ C := fun a ha ↦ by
    simpa only [inv_inv] using (hg a ha).2.1
  have hsum : ∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν ≤ C * dimPoly n k := by
    refine (Finset.sum_le_sum hgC).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard k hk) hC.le
  refine ⟨g, fun a ha ↦ ⟨hWV (hg a ha).1, hgC a ha, ?_⟩, hsum, fun x ↦ ?_⟩
  · simpa only [ite_eq_left] using (hg a ha).2.2 a ha
  have hVW := hV.mono hWV
  obtain ⟨KW, hKW⟩ := exists_isKernel hVW
  obtain ⟨α, hα⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 (hKW.mem x)
  have hcoef : ∀ b : Λ k, α b = g b x := fun b ↦ by
    have h1 : ∫ y, KW x y * g b y ∂ν = g b x := hKW.reproducing _ (hg b b.property).1 x
    have h2 : (fun y ↦ KW x y * g b y) = fun y ↦ ∑ a : Λ k, α a * (v a y * g b y) := by
      funext y
      rw [← hα]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    have h3 : ∀ a : Λ k, ∫ y, v a y * g b y ∂ν = if a = b then 1 else 0 := fun a ↦ by
      simpa only [Subtype.coe_inj] using (hg b b.property).2.2 a a.property
    rw [h2, integral_finsetSum _ fun (a : Λ k) _ ↦
      (hV.integrable_mul (hvmem a) (hWV (hg b b.property).1)).const_mul _] at h1
    simpa only [integral_const_mul, h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_eq_left] using h1
  have hdiag : KW x x = ∑ a ∈ Λ k, v a x * g a x := by
    rw [← Finset.sum_coe_sort]
    conv_lhs => rw [← hα]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Pi.smul_apply, smul_eq_mul, hcoef, mul_comm]
  change 0 ≤ ∑ a ∈ Λ k, v a x * g a x ∧ ∑ a ∈ Λ k, v a x * g a x ≤ K k x x
  rw [← hdiag]
  refine ⟨hKW.diag_nonneg x, ?_⟩
  simpa only [one_mul] using hKW.diag_le_mul hV (hK k) hWV zero_le_one
    (fun f _ ↦ (one_mul _).symm.le) x

/-- The transport estimate in the proof of Theorem 1, with the hypothesis of the paper that the
Plancherel–Pólya inequality holds also in degree `k + 1`. -/
theorem IsInterpolating.exists_abs_le_of_bessel (hμ : IsAdmissible μ)
    (hK : IsPolyKernel μ K) (hΛ : IsInterpolating μ K Λ)
    (hB : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace n (k + 1),
      ∑ a ∈ Λ k, f a ^ 2 / K k a a ≤ C * ∫ x, f x ^ 2 ∂μ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ κ : Rn n → ℝ, (∀ x, 0 ≤ κ x ∧ κ x ≤ K k x x) ∧
      Integrable κ (μ) ∧ ∀ (f : Rn n → ℝ) (L : ℝ≥0), LipschitzWith L f →
        |(dimPoly n k : ℝ)⁻¹ * ∑ a ∈ Λ k, f a -
            (dimPoly n k : ℝ)⁻¹ * ∫ x, f x * κ x ∂μ| ≤ C * L / √k := by
  have := hμ.isFiniteMeasure
  obtain ⟨S, hS, hS0⟩ := hμ.exists_isCompact
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn (f := fun x : Rn n ↦ x) continuousOn_id
  obtain ⟨C, hC0, hdual⟩ := hΛ.exists_dual hμ hK
  obtain ⟨D, hD⟩ := hB
  obtain ⟨C2, hC2pos, hC2⟩ : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ j : ℕ,
      (dimPoly n (j + 1) : ℝ) - dimPoly n j ≤ C2 * (dimPoly n (j + 1) / (j + 1)) :=
    ⟨n, Nat.cast_nonneg _, dimPoly_succ_sub n⟩
  have hN : ∀ k, (0 : ℝ) < dimPoly n k := fun k ↦ by exact_mod_cast dimPoly_pos n k
  set E : ℝ := max D 0 * (2 * n * R ^ 2 * C2) with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨√(E * C), fun k hk ↦ ?_⟩
  set ν := μ
  have hν0 : ν Sᶜ = 0 := hS0
  have hVk := hμ.isL2Space k
  obtain ⟨g, hg, hQ, hκ⟩ := hdual k hk
  set v : Rn n → Rn n → ℝ := fun a x ↦ K k a x / √(K k a a)
  have hvmem : ∀ a, v a ∈ polySpace n k := fun a ↦ (hK k).div_const_mem a _
  have hint : Integrable (fun x ↦ ∑ a ∈ Λ k, v a x * g a x) ν :=
    integrable_finsetSum _ fun a ha ↦ hVk.integrable_mul (hvmem a) (hg a ha).1
  refine ⟨fun x ↦ ∑ a ∈ Λ k, v a x * g a x, hκ, hint, fun f L hf ↦ ?_⟩
  have hmem : ∀ h : Rn n → ℝ, Continuous h → MemLp h 2 ν := fun h hh ↦
    memLp_of_continuous_of_compl hS hν0 hh 2
  have hvc : ∀ a, Continuous (v a) := fun a ↦ continuous_of_mem_polySpace (hvmem a)
  have hP : ∑ a ∈ Λ k, ∫ x, dist a x ^ 2 * v a x ^ 2 ∂ν ≤ E * (dimPoly n k / k) := by
    have hRae : ∀ᵐ x ∂ν, ‖x‖ ≤ R := by
      filter_upwards [mem_ae_iff.2 hν0] with x hx
      exact hR x hx
    have h1 := sum_integral_dist_sq_mul_div_sqrt_le hS hν0 hRae hVk (hK k) (Λ k)
      (w := fun a ↦ K k a a) (fun a ↦ (hK.diag_pos hμ k a).le) (D := max D 0) fun f hf ↦
        (hD k hk f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (integral_nonneg fun x ↦ sq_nonneg _))
    have h2 := integral_dist_sq_mul_sq_le_div hk hVk hRae (hK k) hC2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (le_max_right _ _)).trans_eq ?_)
    rw [hE]
    ring
  have htr := abs_sum_sub_integral_le (ν := ν) (Λ k) (v := v) (g := g) hf
    (fun a _ ↦ hmem _ (hvc a))
    (fun a ha ↦ hmem _ (continuous_of_mem_polySpace (hg a ha).1))
    (fun a _ ↦ hmem _ ((continuous_const.dist continuous_id).mul (hvc a))) le_rfl le_rfl
  have h1 : ∑ a ∈ Λ k, (∫ x, v a x * g a x ∂ν) * f a = ∑ a ∈ Λ k, f a :=
    Finset.sum_congr rfl fun a ha ↦ by rw [(hg a ha).2.2, one_mul]
  rw [h1] at htr
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (hN k).le)]
  refine (mul_le_mul_of_nonneg_left htr (inv_nonneg.2 (hN k).le)).trans ?_
  rw [mul_left_comm, mul_comm √(E * C), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
  exact inv_mul_sqrt_mul_le (hN k) (by positivity) hE0 hC0
    (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun x ↦ sq_nonneg _) hP hQ

/-- Adding the main term and the error term of the transport estimate. -/
private theorem mul_abs_add_le {n x y L B P Q a b C k : ℝ} (hn : 0 ≤ n) (hx : |x| ≤ L * P)
    (hy : |y| ≤ 2 * B * Q) (hP : n * P ≤ a / √k) (hQ : n * Q ≤ b / √k) (ha : a ≤ C)
    (hb : 2 * b ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B) : n * |x + y| ≤ C * (L + B) / √k := by
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hx hy)) hn).trans ?_
  rw [mul_add, mul_left_comm, mul_left_comm n (2 * B)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hP hL)
    (mul_le_mul_of_nonneg_left hQ (by positivity))).trans ?_
  have h : L * a + 2 * B * b ≤ C * (L + B) := by
    linarith [mul_le_mul_of_nonneg_left ha hL, mul_le_mul_of_nonneg_left hb hB]
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _))
  ring

/-- The estimate of the error term of a transport plan, for a bounded function. -/
private theorem abs_sum_integral_sub_mul_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset X) {β g : X → X → ℝ} {f : X → ℝ} (hf : AEStronglyMeasurable f ν) {B : ℝ≥0}
    (hβ : ∀ a ∈ s, MemLp (β a) 2 ν)
    (hg : ∀ a ∈ s, MemLp (g a) 2 ν) (hfB : ∀ x, |f x| ≤ B) :
    |∑ a ∈ s, ∫ x, (f a - f x) * (β a x * g a x) ∂ν| ≤
      2 * B * √((∑ a ∈ s, ∫ x, β a x ^ 2 ∂ν) * ∑ a ∈ s, ∫ x, g a x ^ 2 ∂ν) := by
  have hfb : ∀ a x, |f a - f x| ≤ 2 * B := fun a x ↦ by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hfB a) (hfB x))
  have hu : ∀ a ∈ s, MemLp (fun x ↦ (f a - f x) * β a x) 2 ν := fun a ha ↦
    (hβ a ha).of_le_mul (c := 2 * B)
      ((aestronglyMeasurable_const.sub hf).mul (hβ a ha).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hfb a x) (norm_nonneg _))
  have hsq : ∑ a ∈ s, ∫ x, ((f a - f x) * β a x) ^ 2 ∂ν ≤
      (2 * B) ^ 2 * ∑ a ∈ s, ∫ x, β a x ^ 2 ∂ν := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono (hu a ha).integrable_sq ((hβ a ha).integrable_sq.const_mul _) fun x ↦ ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right (sq_le_sq.2 ?_) (sq_nonneg _)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * B)]
    exact hfb a x
  simp only [← mul_assoc]
  refine (abs_sum_integral_mul_le s hu hg hsq le_rfl).trans_eq ?_
  rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- The part of the normalized kernels of `V` which is orthogonal to the kernels of `W ≤ V` is
small: a Plancherel–Pólya inequality in `V` with constant `D` bounds the sum of the squares of its
norms by `D (dim V - dim W)`. -/
private theorem sum_integral_sq_kernel_sub_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {V W : Submodule ℝ (X → ℝ)} (hV : IsL2Space V ν) (hW : W ≤ V) {K K' : X → X → ℝ}
    (hK : IsKernel V ν K) (hK' : IsKernel W ν K') (s : Finset X) (hpos : ∀ a, 0 < K a a) {D : ℝ}
    (hD : ∀ f ∈ V, ∑ a ∈ s, f a ^ 2 / K a a ≤ D * ∫ x, f x ^ 2 ∂ν) :
    ∑ a ∈ s, ∫ x, (K a x / √(K a a) - K' a x / √(K a a)) ^ 2 ∂ν ≤
      D * (Module.finrank ℝ V - Module.finrank ℝ W) := by
  have hVW := hV.mono hW
  have := hV.finiteDimensional
  obtain ⟨e, he, heW⟩ := hV.exists_isONB_sum hW
  have hdiff : ∀ a, K a a - K' a a = ∑ w, e (Sum.inr w) a ^ 2 := fun a ↦ by
    rw [hK.eq_sum he, hK'.eq_sum heW, Fintype.sum_sum_type]
    simp only [Function.comp_apply, sq, add_sub_cancel_left]
  have hnorm : ∀ a, ∫ x, (K a x / √(K a a) - K' a x / √(K a a)) ^ 2 ∂ν =
      ∑ w, e (Sum.inr w) a ^ 2 / K a a := fun a ↦ by
    have h1 : ∫ x, K a x ^ 2 ∂ν = K a a := (hK.diag_eq a).symm
    have h2 : ∫ x, K' a x ^ 2 ∂ν = K' a a := (hK'.diag_eq a).symm
    have h3 : ∫ x, K a x * K' a x ∂ν = K' a a := hK.reproducing _ (hW (hK'.mem a)) a
    have h4 : (fun x ↦ (K a x / √(K a a) - K' a x / √(K a a)) ^ 2) = fun x ↦
        (K a a)⁻¹ * (K a x ^ 2 - 2 * (K a x * K' a x) + K' a x ^ 2) := by
      funext x
      rw [div_sub_div_same, div_pow, Real.sq_sqrt (hpos a).le]
      ring
    have i1 : Integrable (fun x ↦ K a x ^ 2) ν := (hV.memLp _ (hK.mem a)).integrable_sq
    have i2 : Integrable (fun x ↦ K' a x ^ 2) ν := (hVW.memLp _ (hK'.mem a)).integrable_sq
    have i3 := (hV.integrable_mul (hK.mem a) (hW (hK'.mem a))).const_mul 2
    have i4 : Integrable (fun x ↦ K a x ^ 2 - 2 * (K a x * K' a x)) ν := i1.sub i3
    rw [h4, integral_const_mul, integral_add i4 i2, integral_sub i1 i3, integral_const_mul,
      h1, h2, h3, ← Finset.sum_div, ← hdiff]
    ring
  have hw : ∀ w, ∑ a ∈ s, e (Sum.inr w) a ^ 2 / K a a ≤ D := fun w ↦ by
    refine (hD _ (he.mem _)).trans_eq ?_
    simp only [sq (e _ _)]
    rw [he.integral_mul, ite_eq_left rfl, mul_one]
  have hle : Module.finrank ℝ W ≤ Module.finrank ℝ V := Submodule.finrank_mono hW
  simp only [hnorm]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun w _ ↦ hw w).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
    Nat.cast_sub hle]

/-- The off-diagonal estimate in degree `k - 1`, in terms of `dim P_k / k`. -/
private theorem integral_dist_sq_mul_sq_le_half {ν : Measure (Rn n)} {j k : ℕ}
    (hk : 2 ≤ k) (hj : k = j + 1) (hV : IsL2Space (polySpace n j) ν) {R : ℝ}
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) {K : Rn n → Rn n → ℝ} (hK : IsKernel (polySpace n j) ν K)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i : ℕ, (dimPoly n (i + 1) : ℝ) - dimPoly n i ≤
      C * (dimPoly n (i + 1) / (i + 1))) :
    ∫ x, ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν ∂ν ≤ 4 * n * R ^ 2 * C * (dimPoly n k / k) := by
  refine (integral_dist_sq_mul_sq_le_div (k := j) (by lia) hV hR hK hC).trans ?_
  have h : (dimPoly n j : ℝ) / j ≤ 2 * (dimPoly n k / k) := by
    rw [← mul_div_assoc,
      div_le_div_iff₀ (by exact_mod_cast (show 0 < j by lia))
        (by exact_mod_cast (show 0 < k by lia))]
    have h5 : (dimPoly n j : ℝ) ≤ dimPoly n k := by
      exact_mod_cast Submodule.finrank_mono (polySpace_mono (n := n) (show j ≤ k by lia))
    have h6 : (k : ℝ) ≤ 2 * j := by exact_mod_cast (show k ≤ 2 * j by lia)
    refine (mul_le_mul h5 h6 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hC0)
    (by positivity)).trans_eq ?_
  ring

/-- Splitting of the error term of a transport plan `v g ν` with total masses `1`, along a
decomposition `v = α + β` of its first factor. -/
private theorem sum_sub_integral_split {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset X) {v α β g : X → X → ℝ} {f : X → ℝ} {B : ℝ} (hf : AEStronglyMeasurable f ν)
    (hfB : ∀ x, |f x| ≤ B) (hv : ∀ a x, v a x = α a x + β a x)
    (hαg : ∀ a ∈ s, Integrable (fun x ↦ α a x * g a x) ν)
    (hβg : ∀ a ∈ s, Integrable (fun x ↦ β a x * g a x) ν)
    (h1 : ∀ a ∈ s, ∫ x, v a x * g a x ∂ν = 1) :
    ∑ a ∈ s, f a - ∫ x, f x * ∑ a ∈ s, v a x * g a x ∂ν =
      (∑ a ∈ s, (∫ x, α a x * g a x ∂ν) * f a - ∫ x, f x * ∑ a ∈ s, α a x * g a x ∂ν) +
        ∑ a ∈ s, ∫ x, (f a - f x) * (β a x * g a x) ∂ν := by
  have hfi : ∀ h : X → ℝ, Integrable h ν → Integrable (fun x ↦ f x * h x) ν := fun h hh ↦
    hh.bdd_mul (c := B) hf (ae_of_all _ hfB)
  have hvg : ∀ a ∈ s, Integrable (fun x ↦ v a x * g a x) ν := fun a ha ↦ by
    simp only [hv, add_mul]
    exact (hαg a ha).add (hβg a ha)
  have key : ∀ a ∈ s, f a - ∫ x, f x * (v a x * g a x) ∂ν =
      (∫ x, α a x * g a x ∂ν) * f a - ∫ x, f x * (α a x * g a x) ∂ν +
        ∫ x, (f a - f x) * (β a x * g a x) ∂ν := fun a ha ↦ by
    have h2 : ∫ x, (f a - f x) * (β a x * g a x) ∂ν =
        f a * ∫ x, β a x * g a x ∂ν - ∫ x, f x * (β a x * g a x) ∂ν := by
      rw [← integral_const_mul, ← integral_sub ((hβg a ha).const_mul _) (hfi _ (hβg a ha))]
      simp only [sub_mul]
    have h3 : ∫ x, α a x * g a x ∂ν + ∫ x, β a x * g a x ∂ν = 1 := by
      rw [← integral_add (hαg a ha) (hβg a ha), ← h1 a ha]
      simp only [hv, add_mul]
    have h4 : ∫ x, f x * (α a x * g a x) ∂ν + ∫ x, f x * (β a x * g a x) ∂ν =
        ∫ x, f x * (v a x * g a x) ∂ν := by
      rw [← integral_add (hfi _ (hαg a ha)) (hfi _ (hβg a ha))]
      simp only [hv, add_mul, mul_add]
    rw [h2]
    linear_combination -(f a) * h3 + h4
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun a ha ↦ hfi _ (hvg a ha),
    integral_finsetSum _ fun a ha ↦ hfi _ (hαg a ha), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl key

/-- The same estimate without the hypothesis in degree `k + 1`, for bounded Lipschitz functions. -/
theorem IsInterpolating.exists_abs_le (hμ : IsAdmissible μ)
    (hK : IsPolyKernel μ K) (hΛ : IsInterpolating μ K Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 2 ≤ k → ∃ κ : Rn n → ℝ, (∀ x, 0 ≤ κ x ∧ κ x ≤ K k x x) ∧
      Integrable κ (μ) ∧ ∀ (f : Rn n → ℝ) (L B : ℝ≥0), LipschitzWith L f →
        (∀ x, |f x| ≤ B) →
        |(dimPoly n k : ℝ)⁻¹ * ∑ a ∈ Λ k, f a -
            (dimPoly n k : ℝ)⁻¹ * ∫ x, f x * κ x ∂μ| ≤ C * (L + B) / √k := by
  have := hμ.isFiniteMeasure
  obtain ⟨S, hS, hS0⟩ := hμ.exists_isCompact
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn (f := fun x : Rn n ↦ x) continuousOn_id
  obtain ⟨C, hC0, hdual⟩ := hΛ.exists_dual hμ hK
  obtain ⟨D, hD0, hD⟩ := hΛ.exists_sum_le hμ hK
  obtain ⟨C2, hC2pos, hC2⟩ : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ j : ℕ,
      (dimPoly n (j + 1) : ℝ) - dimPoly n j ≤ C2 * (dimPoly n (j + 1) / (j + 1)) :=
    ⟨n, Nat.cast_nonneg _, dimPoly_succ_sub n⟩
  have hN : ∀ k, (0 : ℝ) < dimPoly n k := fun k ↦ by exact_mod_cast dimPoly_pos n k
  set E1 : ℝ := D * C2 with hE1
  set E3 : ℝ := D * (4 * n * R ^ 2 * C2) with hE3
  have hE10 : 0 ≤ E1 := by positivity
  have hE30 : 0 ≤ E3 := by positivity
  set C' : ℝ := max √(E3 * C) (2 * √(E1 * C))
  refine ⟨C', fun k hk2 ↦ ?_⟩
  obtain ⟨hk, j, hj⟩ : 1 ≤ k ∧ ∃ j, k = j + 1 := ⟨by lia, k - 1, by lia⟩
  set ν := μ
  have hν0 : ν Sᶜ = 0 := hS0
  have hRae : ∀ᵐ x ∂ν, ‖x‖ ≤ R := by
    filter_upwards [mem_ae_iff.2 hν0] with x hx
    exact hR x hx
  have hVk := hμ.isL2Space k
  have hVj := hμ.isL2Space j
  have hjk : polySpace n j ≤ polySpace n k := polySpace_mono (by lia)
  obtain ⟨K', hK'⟩ := exists_isKernel hVj
  obtain ⟨g, hg, hQ, hκ⟩ := hdual k hk
  set v : Rn n → Rn n → ℝ := fun a x ↦ K k a x / √(K k a a)
  set α : Rn n → Rn n → ℝ := fun a x ↦ K' a x / √(K k a a)
  set β : Rn n → Rn n → ℝ := fun a x ↦ v a x - α a x
  have hvmem : ∀ a, v a ∈ polySpace n k := fun a ↦ (hK k).div_const_mem a _
  have hαmem : ∀ a, α a ∈ polySpace n k := fun a ↦ hjk (hK'.div_const_mem a _)
  have hβmem : ∀ a, β a ∈ polySpace n k := fun a ↦ (polySpace n k).sub_mem (hvmem a) (hαmem a)
  have hint : Integrable (fun x ↦ ∑ a ∈ Λ k, v a x * g a x) ν :=
    integrable_finsetSum _ fun a ha ↦ hVk.integrable_mul (hvmem a) (hg a ha).1
  refine ⟨fun x ↦ ∑ a ∈ Λ k, v a x * g a x, hκ, hint, fun f L B hf hfB ↦ ?_⟩
  have hmem : ∀ h : Rn n → ℝ, Continuous h → MemLp h 2 ν := fun h hh ↦
    memLp_of_continuous_of_compl hS hν0 hh 2
  have hfm : AEStronglyMeasurable f ν := hf.continuous.aestronglyMeasurable
  -- the increments of the dimension
  have hNk : (dimPoly n k : ℝ) - dimPoly n j ≤ C2 * (dimPoly n k / k) := by
    have h := hC2 j
    rw [hj]
    exact_mod_cast h
  -- the part of the kernels which is orthogonal to `P_{k-1}`
  have hP : ∑ a ∈ Λ k, ∫ x, β a x ^ 2 ∂ν ≤ E1 * (dimPoly n k / k) := by
    refine (sum_integral_sq_kernel_sub_le hVk hjk (hK k) hK' (Λ k)
      (fun a ↦ hK.diag_pos hμ k a) (hD k hk)).trans ?_
    rw [hE1, mul_assoc]
    exact mul_le_mul_of_nonneg_left hNk hD0.le
  -- the first marginal of the main part
  have hA : ∑ a ∈ Λ k, ∫ x, dist a x ^ 2 * α a x ^ 2 ∂ν ≤ E3 * (dimPoly n k / k) := by
    have h1 := sum_integral_dist_sq_mul_div_sqrt_le hS hν0 hRae hVj hK' (Λ k)
      (w := fun a ↦ K k a a) (fun a ↦ (hK.diag_pos hμ k a).le) (D := D) (hj ▸ hD k hk)
    have h2 := integral_dist_sq_mul_sq_le_half (show 2 ≤ k by lia) hj hVj hRae hK' hC2pos hC2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hD0.le).trans_eq ?_)
    rw [hE3]
    ring
  have hαc : ∀ a, Continuous (α a) := fun a ↦ continuous_of_mem_polySpace (hαmem a)
  have htr := abs_sum_sub_integral_le (ν := ν) (Λ k) (v := α) (g := g) hf
    (fun a _ ↦ hmem _ (hαc a))
    (fun a ha ↦ hmem _ (continuous_of_mem_polySpace (hg a ha).1))
    (fun a _ ↦ hmem _ ((continuous_const.dist continuous_id).mul (hαc a))) le_rfl le_rfl
  -- the error term
  set err : Rn n → ℝ := fun a ↦ ∫ x, (f a - f x) * (β a x * g a x) ∂ν
  have herrsum : |∑ a ∈ Λ k, err a| ≤
      2 * B * √((∑ a ∈ Λ k, ∫ x, β a x ^ 2 ∂ν) * ∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν) :=
    abs_sum_integral_sub_mul_le (Λ k) hfm (fun a _ ↦ hVk.memLp _ (hβmem a))
      (fun a ha ↦ hVk.memLp _ (hg a ha).1) hfB
  -- the splitting
  have hsplit : ∑ a ∈ Λ k, f a - ∫ x, f x * ∑ a ∈ Λ k, v a x * g a x ∂ν =
      (∑ a ∈ Λ k, (∫ x, α a x * g a x ∂ν) * f a - ∫ x, f x * ∑ a ∈ Λ k, α a x * g a x ∂ν) +
        ∑ a ∈ Λ k, err a :=
    sum_sub_integral_split (Λ k) hfm hfB (fun a x ↦ (add_sub_cancel _ _).symm)
      (fun a ha ↦ hVk.integrable_mul (hαmem a) (hg a ha).1)
      (fun a ha ↦ hVk.integrable_mul (hβmem a) (hg a ha).1) (fun a ha ↦ (hg a ha).2.2)
  have h1 : (dimPoly n k : ℝ)⁻¹ *
      √((∑ a ∈ Λ k, ∫ x, dist a x ^ 2 * α a x ^ 2 ∂ν) * ∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν) ≤
      √(E3 * C) / √k :=
    inv_mul_sqrt_mul_le (hN k) (by positivity) hE30 hC0
      (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun x ↦ sq_nonneg _) hA hQ
  have h2 : (dimPoly n k : ℝ)⁻¹ *
      √((∑ a ∈ Λ k, ∫ x, β a x ^ 2 ∂ν) * ∑ a ∈ Λ k, ∫ x, g a x ^ 2 ∂ν) ≤
      √(E1 * C) / √k :=
    inv_mul_sqrt_mul_le (hN k) (by positivity) hE10 hC0
      (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun x ↦ sq_nonneg _) hP hQ
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (hN k).le), hsplit]
  exact mul_abs_add_le (inv_nonneg.2 (hN k).le) htr herrsum h1 h2
    (le_max_left _ _) (le_max_right _ _) L.coe_nonneg B.coe_nonneg

/-- The upper bound of the density, for a weak limit of the Bergman measures, from the estimate
of the transport plan. -/
theorem limsupLE_of_abs_le (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K) {C : ℝ}
    (h : ∀ k : ℕ, 2 ≤ k → ∃ κ : Rn n → ℝ, (∀ x, 0 ≤ κ x ∧ κ x ≤ K k x x) ∧
      Integrable κ (μ) ∧ ∀ (f : Rn n → ℝ) (L B : ℝ≥0), LipschitzWith L f →
        (∀ x, |f x| ≤ B) →
        |(dimPoly n k : ℝ)⁻¹ * ∑ a ∈ Λ k, f a -
            (dimPoly n k : ℝ)⁻¹ * ∫ x, f x * κ x ∂μ| ≤ C * (L + B) / √k)
    {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq] (hlim : BergmanConvergence μ K μeq) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) μeq := by
  have hN : ∀ k, (0 : ℝ) < dimPoly n k := fun k ↦ by exact_mod_cast dimPoly_pos n k
  refine limsupLE_of_lipschitz fun f ⟨L, hL⟩ ⟨B, hfB⟩ ↦ ?_
  set g : Rn n → ℝ := fun x ↦ (f x : ℝ) with hg
  have hgL : LipschitzWith L g :=
    LipschitzWith.of_dist_le_mul hL.dist_le_mul
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ (f x).coe_nonneg
  have hgB : ∀ x, |g x| ≤ B := fun x ↦ by
    rw [abs_of_nonneg (hg0 x)]
    exact NNReal.coe_le_coe.2 (hfB x)
  have hgi : Integrable g μeq :=
    Integrable.of_bound hgL.continuous.aestronglyMeasurable (B : ℝ) (ae_of_all _ hgB)
  -- the cut-off
  have : LocallyCompactSpace (Rn n) := inferInstance
  have := hμ.isFiniteMeasure
  obtain ⟨S, hSc, hS0⟩ := hμ.exists_isCompact
  obtain ⟨η, hηS, -, hηs, hη01⟩ :=
    exists_continuous_one_zero_of_isCompact hSc isClosed_empty (disjoint_empty S)
  have hη0 : ∀ x, 0 ≤ η x := fun x ↦ (hη01 x).1
  have hη1 : ∀ x, η x ≤ 1 := fun x ↦ (hη01 x).2
  have hηc : Continuous η := η.continuous
  set u : Rn n → ℝ := fun x ↦ g x * η x with hu
  have huc : Continuous u := hgL.continuous.mul hηc
  have hus : HasCompactSupport u := hηs.mul_left
  set t : ℕ → ℝ := fun k ↦
    (dimPoly n k : ℝ)⁻¹ * ∫ x, u x * K k x x ∂μ with ht
  set r : ℕ → ℝ := fun k ↦ t k + max C 0 * (L + B) / √k
  have hrlim : Tendsto r atTop (𝓝 (∫ x, u x ∂μeq)) := by
    have h2 : Tendsto (fun k : ℕ ↦ max C 0 * (L + B) / √k) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
    have := (hlim u huc hus).add h2
    rw [add_zero] at this
    exact this
  have hle : ∀ k, 2 ≤ k →
      ∫⁻ x, f x ∂countingMeasure (dimPoly n k) (Λ k) ≤ ENNReal.ofReal (r k) := by
    intro k hk
    have hF : ∫⁻ x, f x ∂countingMeasure (dimPoly n k) (Λ k) =
        ENNReal.ofReal ((dimPoly n k : ℝ)⁻¹ * ∑ a ∈ Λ k, g a) :=
      lintegral_countingMeasure_ofReal (dimPoly_pos n _) _ f
    rw [hF]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨κ, hκ, hκi, hest⟩ := h k hk
    have h1 := (abs_le.1 (hest g L B hgL hgB)).2
    have h2 : C * (L + B) / √k ≤ max C 0 * (L + B) / √k := by
      gcongr
      exact le_max_left _ _
    have h3 : ∫ x, g x * κ x ∂μ ≤ ∫ x, u x * K k x x ∂μ := by
      have hi : Integrable (fun x ↦ u x * K k x x) μ :=
        ((hK k).integrable_diag (hμ.isL2Space k)).bdd_mul (c := B)
          huc.aestronglyMeasurable (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, hu, abs_mul, abs_of_nonneg (hη0 x)]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hη1 x)).trans (hgB x))
      refine integral_mono_ae (hκi.bdd_mul (c := B) hgL.continuous.aestronglyMeasurable
        (ae_of_all _ hgB)) hi ?_
      filter_upwards [mem_ae_iff.2 hS0] with x hx
      simp only [hu, hηS hx, Pi.one_apply, mul_one]
      exact mul_le_mul_of_nonneg_left (hκ x).2 (hg0 x)
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (hN k).le)
    simp only [r, ht]
    linarith
  calc limsup (fun k ↦ ∫⁻ x, f x ∂countingMeasure (dimPoly n k) (Λ k)) atTop
      ≤ limsup (fun k ↦ ENNReal.ofReal (r k)) atTop :=
        limsup_le_limsup ((eventually_ge_atTop 2).mono hle)
    _ = ENNReal.ofReal (∫ x, u x ∂μeq) := (ENNReal.tendsto_ofReal hrlim).limsup_eq
    _ ≤ ENNReal.ofReal (∫ x, g x ∂μeq) := by
        refine ENNReal.ofReal_le_ofReal (integral_mono
          (huc.integrable_of_hasCompactSupport hus) hgi fun x ↦ ?_)
        exact mul_le_of_le_one_right (hg0 x) (hη1 x)
    _ = ∫⁻ x, f x ∂μeq := by
        rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)]
        simp only [hg, ENNReal.ofReal_coe_nnreal]

end PolyInterp
