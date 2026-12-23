/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Hilbert.OffDiagonal
public import PolyInterp.Hilbert.Transport

/-!
# The transport estimate for sampling sequences

From the dual frame of the normalized kernels, a transport plan between the measures of the points
and the Bergman measures whose cost tends to zero. Copied, with `M = ℝⁿ` and without weight, from
`RealSampling/Hilbert/Sampling.lean` of the project MR3805019. See `blueprint/A_hilbert.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {μ : Measure (Rn n)} {K : ℕ → Rn n → Rn n → ℝ} {Λ : ℕ → Finset (Rn n)}

/-- The Bessel inequality bounds the number of points: `#Λ_k ≤ C dim P_k`. -/
theorem IsSampling.exists_card_le (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsSampling μ K Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ((Λ k).card : ℝ) ≤ C * dimPoly n k := by
  obtain ⟨C, hC0, hC⟩ := hΛ
  refine ⟨C, fun k hk ↦ ?_⟩
  obtain ⟨e, he⟩ := (hμ.isL2Space k).exists_isONB
  have h1 : ∀ a : Rn n, ∑ i, e i a ^ 2 / K k a a = 1 := fun a ↦ by
    rw [← Finset.sum_div]
    simp only [sq]
    rw [← (hK k).eq_sum he, div_self (hK.diag_pos hμ k a).ne']
  have h2 : ∀ i, ∑ a ∈ Λ k, e i a ^ 2 / K k a a ≤ C := fun i ↦ by
    have h := (hC k hk (e i) (he.mem i)).1
    simp only [sq (e i _)] at h ⊢
    rw [he.integral_mul, ite_eq_left rfl, inv_mul_le_iff₀ hC0, mul_one] at h
    exact h
  calc ((Λ k).card : ℝ) = ∑ a ∈ Λ k, ∑ i, e i a ^ 2 / K k a a := by simp [h1]
    _ = ∑ i, ∑ a ∈ Λ k, e i a ^ 2 / K k a a := Finset.sum_comm
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (polySpace n k)), C := Finset.sum_le_sum fun i _ ↦ h2 i
    _ = C * dimPoly n k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, dimPoly]

/-- The quotient of two consecutive dimensions tends to one. -/
theorem tendsto_dimPoly_succ_div (n : ℕ) :
    Tendsto (fun k ↦ (dimPoly n (k + 1) : ℝ) / dimPoly n k) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / k) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  simpa only [one_pow] using tendsto_dimPoly_div (n := n) (j := fun k ↦ k + 1) h

/-- The estimate of the distance between `σ_k` and the Bergman measure ([2, Theorem 1]), in dual
form: there are weights `0 ≤ c_λ ≤ 1` with
`|(dim P_k)⁻¹ ∑ c_λ f(λ) - (dim P_k)⁻¹ ∫ f(x) K_k(x, x) dμ(x)| ≤ C Lip(f) / √k`.
The points are those of `Λ_{k+1}`. -/
theorem IsSampling.exists_weights (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsSampling μ K Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ c : Rn n → ℝ, (∀ a ∈ Λ (k + 1), 0 ≤ c a ∧ c a ≤ 1) ∧
      ∀ (f : Rn n → ℝ) (L : ℝ≥0), LipschitzWith L f →
        |(dimPoly n k : ℝ)⁻¹ * ∑ a ∈ Λ (k + 1), c a * f a -
            (dimPoly n k : ℝ)⁻¹ * ∫ x, f x * K k x x ∂μ| ≤ C * L / √k := by
  have := hμ.isFiniteMeasure
  obtain ⟨S, hS, hS0⟩ := hμ.exists_isCompact
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn (f := fun x : Rn n ↦ x) continuousOn_id
  obtain ⟨C3, hC3⟩ := hΛ.exists_card_le hμ hK
  obtain ⟨C, hCpos, hC⟩ := hΛ
  have hsucc : ∀ (k : ℕ), ∀ f ∈ polySpace n (k + 1),
      C⁻¹ * ∫ x, f x ^ 2 ∂μ ≤ ∑ a ∈ Λ (k + 1), f a ^ 2 / K (k + 1) a a ∧
        ∑ a ∈ Λ (k + 1), f a ^ 2 / K (k + 1) a a ≤ C * ∫ x, f x ^ 2 ∂μ :=
    fun k f hf ↦ by
      have h := hC (k + 1) (by lia) f hf
      exact ⟨(inv_mul_le_iff₀ hCpos).2 h.2, (inv_mul_le_iff₀ hCpos).1 h.1⟩
  obtain ⟨C2, hC2pos, hC2⟩ : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ j : ℕ,
      (dimPoly n (j + 1) : ℝ) - dimPoly n j ≤ C2 * (dimPoly n (j + 1) / (j + 1)) :=
    ⟨n, Nat.cast_nonneg _, dimPoly_succ_sub n⟩
  obtain ⟨C4, hC4⟩ : BddAbove (range fun k ↦ (dimPoly n (k + 1) : ℝ) / dimPoly n k) :=
    (tendsto_dimPoly_succ_div n).bddAbove_range
  have hN : ∀ k, (0 : ℝ) < dimPoly n k := fun k ↦ by exact_mod_cast dimPoly_pos n k
  have hC4' : ∀ k, (dimPoly n (k + 1) : ℝ) ≤ C4 * dimPoly n k := fun k ↦
    (div_le_iff₀ (hN k)).1 (hC4 (mem_range_self k))
  have hC40 : 0 ≤ C4 :=
    (div_nonneg (hN 1).le (hN 0).le).trans (hC4 (mem_range_self 0))
  set A : ℝ := C⁻¹
  have hA : 0 < A := inv_pos.2 hCpos
  set E : ℝ := C * (2 * n * R ^ 2 * C2) with hE
  set F : ℝ := max C3 0 * C4 * A⁻¹ with hF
  have hE0 : 0 ≤ E := by positivity
  have hF0 : 0 ≤ F := mul_nonneg (mul_nonneg (le_max_right _ _) hC40) (inv_nonneg.2 hA.le)
  refine ⟨√(E * F), fun k hk ↦ ?_⟩
  set ν := μ
  have hν0 : ν Sᶜ = 0 := hS0
  have hVk := hμ.isL2Space k
  set v : Rn n → Rn n → ℝ := fun a x ↦ K k a x / √(K (k + 1) a a) with hv
  have hvmem : ∀ a, v a ∈ polySpace n k := fun a ↦ (hK k).div_const_mem a _
  have hsq : ∀ a, √(K (k + 1) a a) ^ 2 = K (k + 1) a a := fun a ↦
    Real.sq_sqrt (hK.diag_pos hμ _ a).le
  have hframe : ∀ f ∈ polySpace n k, A * ∫ x, f x ^ 2 ∂ν ≤
      ∑ a ∈ Λ (k + 1), (∫ x, f x * v a x ∂ν) ^ 2 := by
    intro f hf
    have h1 : ∀ a, ∫ x, f x * v a x ∂ν = f a / √(K (k + 1) a a) := fun a ↦ by
      rw [← (hK k).reproducing f hf a, ← integral_div]
      congr 1 with x
      simp only [hv]
      ring
    simp only [h1, div_pow, hsq]
    exact (hsucc k f (polySpace_mono k.le_succ hf)).1
  obtain ⟨g, hg, hrec⟩ := hVk.exists_dual_frame (Λ (k + 1)) (fun a _ ↦ hvmem a) hA hframe
  refine ⟨fun a ↦ ∫ x, v a x * g a x ∂ν, fun a ha ↦ ⟨(hg a ha).2.2.1, (hg a ha).2.2.2⟩,
    fun f L hf ↦ ?_⟩
  have hdiag : ∀ x, ∑ a ∈ Λ (k + 1), v a x * g a x = K k x x := fun x ↦ by
    rw [hrec (K k x) ((hK k).mem x) x]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [(hK k).reproducing (v a) (hvmem a) x]
  have hmem : ∀ h : Rn n → ℝ, Continuous h → MemLp h 2 ν := fun h hh ↦
    memLp_of_continuous_of_compl hS hν0 hh 2
  have hvc : ∀ a, Continuous (v a) := fun a ↦ continuous_of_mem_polySpace (hvmem a)
  -- the first marginal
  have hP : ∑ a ∈ Λ (k + 1), ∫ x, dist a x ^ 2 * v a x ^ 2 ∂ν ≤
      E * (dimPoly n k / k) := by
    have hRae : ∀ᵐ x ∂ν, ‖x‖ ≤ R := by
      filter_upwards [mem_ae_iff.2 hν0] with x hx
      exact hR x hx
    have h1 := sum_integral_dist_sq_mul_div_sqrt_le hS hν0 hRae hVk (hK k) (Λ (k + 1))
      (w := fun a ↦ K (k + 1) a a) (fun a ↦ (hK.diag_pos hμ _ a).le) (D := C)
      fun f hf ↦ (hsucc k f hf).2
    have h2 := integral_dist_sq_mul_sq_le_div hk hVk hRae (hK k) hC2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    rw [hE]
    ring
  -- the second marginal
  have hQ : ∑ a ∈ Λ (k + 1), ∫ x, g a x ^ 2 ∂ν ≤ F * dimPoly n k := by
    refine (Finset.sum_le_sum fun a ha ↦ (hg a ha).2.1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : ((Λ (k + 1)).card : ℝ) ≤ max C3 0 * (C4 * dimPoly n k) :=
      (hC3 (k + 1) (by lia)).trans <|
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN _).le).trans <|
          mul_le_mul_of_nonneg_left (hC4' k) (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hA.le)).trans_eq ?_
    rw [hF]
    ring
  have htr := abs_sum_sub_integral_le (ν := ν) (Λ (k + 1)) (v := v) (g := g) hf
    (fun a _ ↦ hmem _ (hvc a))
    (fun a ha ↦ hmem _ (continuous_of_mem_polySpace (hg a ha).1))
    (fun a _ ↦ hmem _ ((continuous_const.dist continuous_id).mul (hvc a))) le_rfl le_rfl
  simp only [hdiag] at htr
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 (hN k).le)]
  refine (mul_le_mul_of_nonneg_left htr (inv_nonneg.2 (hN k).le)).trans ?_
  rw [mul_left_comm, mul_comm √(E * F), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
  exact inv_mul_sqrt_mul_le (hN k) (by positivity) hE0 hF0
    (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun x ↦ sq_nonneg _) hP hQ

/-- The density of a sampling sequence, from the transport estimate. -/
theorem IsSampling.liminfGE_bergman (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsSampling μ K Λ) {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence μ K μeq) :
    LiminfGE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) μeq := by
  have hN : ∀ k, (0 : ℝ) < dimPoly n k := fun k ↦ by exact_mod_cast dimPoly_pos n k
  obtain ⟨C, hC⟩ := hΛ.exists_weights hμ hK
  refine liminfGE_of_lipschitz fun f ⟨L, hL⟩ hfs ↦ ?_
  set g : Rn n → ℝ := fun x ↦ (f x : ℝ) with hg
  have hgL : LipschitzWith L g :=
    LipschitzWith.of_dist_le_mul hL.dist_le_mul
  have hgs : HasCompactSupport g := hfs.comp_left NNReal.coe_zero
  have hgi : Integrable g μeq := hgL.continuous.integrable_of_hasCompactSupport hgs
  set t : ℕ → ℝ := fun k ↦
    (dimPoly n k : ℝ)⁻¹ * ∫ x, g x * K k x x ∂μ with ht
  set r : ℕ → ℝ := fun k ↦
    (dimPoly n k : ℝ) / dimPoly n (k + 1) * (t k - C * L / √k)
  set F : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x, f x ∂countingMeasure (dimPoly n k) (Λ k)
  have hrlim : Tendsto r atTop (𝓝 (∫ x, g x ∂μeq)) := by
    have h1 : Tendsto (fun k ↦ (dimPoly n k : ℝ) / dimPoly n (k + 1)) atTop (𝓝 1) := by
      have := (tendsto_dimPoly_succ_div n).inv₀ one_ne_zero
      simpa only [inv_div, inv_one] using this
    have h2 : Tendsto (fun k : ℕ ↦ C * L / √k) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
    have := h1.mul ((hlim g hgL.continuous hgs).sub h2)
    rw [sub_zero, one_mul] at this
    exact this
  have hle : ∀ k, 1 ≤ k → ENNReal.ofReal (r k) ≤ F (k + 1) := by
    intro k hk
    have hF' : F (k + 1) =
        ENNReal.ofReal ((dimPoly n (k + 1) : ℝ)⁻¹ * ∑ a ∈ Λ (k + 1), g a) :=
      lintegral_countingMeasure_ofReal (dimPoly_pos n _) _ f
    rw [hF']
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨c, hc, h⟩ := hC k hk
    have h1 := (abs_le.1 (h g _ hgL)).1
    have h2 : ∑ a ∈ Λ (k + 1), c a * g a ≤ ∑ a ∈ Λ (k + 1), g a :=
      Finset.sum_le_sum fun a ha ↦ mul_le_of_le_one_left (f a).coe_nonneg (hc a ha).2
    have h3 : t k - C * L / √k ≤ (dimPoly n k : ℝ)⁻¹ * ∑ a ∈ Λ (k + 1), g a := by
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (hN k).le)
      simp only [ht]
      linarith
    refine (mul_le_mul_of_nonneg_left h3 (div_nonneg (hN _).le (hN _).le)).trans_eq ?_
    have := (hN k).ne'
    field_simp
  calc ∫⁻ x, f x ∂μeq = ENNReal.ofReal (∫ x, g x ∂μeq) := by
        rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun x ↦ (f x).coe_nonneg)]
        simp only [hg, ENNReal.ofReal_coe_nnreal]
    _ = liminf (fun k ↦ ENNReal.ofReal (r k)) atTop :=
        (ENNReal.tendsto_ofReal hrlim).liminf_eq.symm
    _ ≤ liminf (fun k ↦ F (k + 1)) atTop :=
        liminf_le_liminf ((eventually_ge_atTop 1).mono hle)
    _ = liminf F atTop := liminf_nat_add F 1

end PolyInterp
