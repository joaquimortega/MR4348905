/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Hilbert.Interpolation
public import PolyInterp.Hilbert.Sampling

/-!
# Transport plans and densities

The part of the proof of Theorem 1 that belongs to Hilbert space theory: the transport plan of Lev
and Ortega-Cerdà between the measures of the points of an interpolating sequence and measures below
the Bergman measures; the estimate of its cost by the off-diagonal estimate of the kernel; and the
corresponding theorem for sampling sequences. Adapted from the files `OffDiagonal.lean`,
`Interpolation.lean` and `Sampling.lean` of `RealSampling/Hilbert/` in the project MR3805019,
the formalization of the paper [2]. The estimates are in `OffDiagonal.lean`, `Interpolation.lean`
(which also has `bessel_iff` and `IsInterpolating.card_le`) and `Sampling.lean`.
See `blueprint/A_hilbert.md`.

## Implementation notes

* NOTEBOOK: in the proof of Theorem 1 the paper writes the denominator `K_k(x, x)` instead of
  `K_k(λ, λ)`.
* NOTEBOOK: the Bessel inequality in degree `k + 1`, which the paper calls problematic, can be
  avoided: `IsInterpolating.limsupLE` splits off the part of the kernels orthogonal to `P_{k-1}`.
* For sampling sequences the transport plan uses the points of `Λ_{k+1}` and the space `P_k`, with
  a shift of the index at the end, as in [2].
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {μ : Measure (Rn n)} {K : ℕ → Rn n → Rn n → ℝ} {Λ : ℕ → Finset (Rn n)}

/-- The off-diagonal estimate ([2, Theorem 17]). -/
theorem IsAdmissible.exists_integral_dist_sq_mul_sq_le (hμ : IsAdmissible μ)
    (hK : IsPolyKernel μ K) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      (dimPoly n k : ℝ)⁻¹ * ∫ x, ∫ y, dist x y ^ 2 * K k x y ^ 2 ∂μ ∂μ ≤ C / k := by
  have := hμ.isFiniteMeasure
  obtain ⟨S, hS, hS0⟩ := hμ.exists_isCompact
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn (f := fun x : Rn n ↦ x) continuousOn_id
  have hRae : ∀ᵐ x ∂μ, ‖x‖ ≤ R := by
    filter_upwards [mem_ae_iff.2 hS0] with x hx
    exact hR x hx
  refine ⟨2 * n * R ^ 2 * n, fun k hk ↦ ?_⟩
  have h := integral_dist_sq_mul_sq_le_div hk (hμ.isL2Space k) hRae (hK k) (dimPoly_succ_sub n)
  have hN : (0 : ℝ) < dimPoly n k := Nat.cast_pos.2 (dimPoly_pos n k)
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hN.le)).trans_eq ?_
  field_simp

/-- The Riesz–Fischer property in terms of the moment problem (page 832): for all values there is an
interpolating polynomial with control of the norm. -/
theorem IsRieszFischer.exists_interpolant (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsRieszFischer μ K Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ v : Rn n → ℝ, ∃ p ∈ polySpace n k,
      (∀ a ∈ Λ k, p a / √(K k a a) = v a) ∧ ∫ x, p x ^ 2 ∂μ ≤ C * ∑ a ∈ Λ k, v a ^ 2 := by
  classical
  obtain ⟨C, hC, h⟩ := hΛ
  refine ⟨C, hC, fun k hk v ↦ ?_⟩
  have hV := hμ.isL2Space k
  set w : Rn n → Rn n → ℝ := normalizedKernel (K k)
  have hwmem : ∀ a, w a ∈ polySpace n k := fun a ↦ (hK k).div_const_mem a _
  obtain ⟨g, hg⟩ := hV.exists_dual_basis (Λ k) (fun a _ ↦ hwmem a) (inv_pos.2 hC) (h k hk)
  set p : Rn n → ℝ := ∑ a ∈ Λ k, v a • g a
  have hspan : p ∈ Submodule.span ℝ (w '' (Λ k : Set (Rn n))) :=
    Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ (hg a ha).1
  have hle : Submodule.span ℝ (w '' (Λ k : Set (Rn n))) ≤ polySpace n k := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, _, rfl⟩
    exact hwmem a
  have hp : p ∈ polySpace n k := hle hspan
  have hgmem : ∀ a ∈ Λ k, g a ∈ polySpace n k := fun a ha ↦ hle (hg a ha).1
  have hpair : ∀ b ∈ Λ k, ∫ x, w b x * p x ∂μ = v b := fun b hb ↦ by
    simp only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_left_comm (w b _)]
    rw [integral_finsetSum _ fun a ha ↦
      (hV.integrable_mul (hwmem b) (hgmem a ha)).const_mul _]
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [integral_const_mul, (hg a ha).2.2 b hb]]
    simp [hb]
  have hval : ∀ b ∈ Λ k, p b / √(K k b b) = v b := fun b hb ↦ by
    rw [← hpair b hb, ← (hK k).reproducing p hp b, ← integral_div]
    congr 1 with x
    simp only [w, normalizedKernel]
    ring
  refine ⟨p, hp, hval, ?_⟩
  obtain ⟨d, hd⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 hspan
  let c : Rn n → ℝ := fun a ↦ if ha : a ∈ Λ k then d ⟨a, ha⟩ else 0
  have hpc : p = fun x ↦ ∑ a ∈ Λ k, c a * w a x := by
    funext x
    rw [← hd, ← Finset.sum_coe_sort (Λ k), Finset.sum_apply]
    simp [c]
  have h1 : ∫ x, p x ^ 2 ∂μ = ∑ a ∈ Λ k, c a * v a := by
    have h2 := integral_mul_sum_normalizedKernel hμ hK hp (Λ k) c
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hval a ha]] at h2
    rw [← h2]
    congr 1 with x
    rw [sq]
    conv_lhs => arg 2; rw [hpc]
  have h3 : ∑ a ∈ Λ k, c a ^ 2 ≤ C * ∫ x, p x ^ 2 ∂μ := by
    have h4 := h k hk c
    rw [inv_mul_le_iff₀ hC] at h4
    rw [hpc]
    exact h4
  have h5 := Finset.sum_mul_sq_le_sq_mul_sq (Λ k) c v
  rw [← h1] at h5
  have h0 : (0 : ℝ) ≤ ∑ a ∈ Λ k, v a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine le_mul_of_sq_le_mul (integral_nonneg fun x ↦ sq_nonneg _) h0 hC.le (h5.trans ?_)
  refine (mul_le_mul_of_nonneg_right h3 h0).trans_eq ?_
  ring

/-- Conversely, if the moment problem can be solved with control of the norm, the sequence has the
Riesz–Fischer property. -/
theorem isRieszFischer_of_interpolant (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ v : Rn n → ℝ, ∃ p ∈ polySpace n k,
      (∀ a ∈ Λ k, p a / √(K k a a) = v a) ∧ ∫ x, p x ^ 2 ∂μ ≤ C * ∑ a ∈ Λ k, v a ^ 2) :
    IsRieszFischer μ K Λ := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun k hk c ↦ ?_⟩
  have hV := hμ.isL2Space k
  obtain ⟨p, hp, hval, hnorm⟩ := h k hk c
  have hu := sum_normalizedKernel_mem hK k (Λ k) c
  have h1 := sq_integral_mul_le (hV.memLp p hp) (hV.memLp _ hu)
  rw [integral_mul_sum_normalizedKernel hμ hK hp,
    Finset.sum_congr rfl fun a ha ↦ by rw [hval a ha, ← sq]] at h1
  have h0 : (0 : ℝ) ≤ ∑ a ∈ Λ k, c a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu0 : 0 ≤ ∫ x, (∑ a ∈ Λ k, c a * normalizedKernel (K k) a x) ^ 2 ∂μ :=
    integral_nonneg fun x ↦ sq_nonneg _
  rw [inv_mul_le_iff₀ hC]
  refine le_mul_of_sq_le_mul h0 hu0 hC.le (h1.trans ?_)
  refine (mul_le_mul_of_nonneg_right hnorm hu0).trans_eq ?_
  ring

/-- An interpolating sequence has the Riesz–Fischer property. -/
theorem IsInterpolating.isRieszFischer (hΛ : IsInterpolating μ K Λ) : IsRieszFischer μ K Λ :=
  let ⟨C, hC, h⟩ := hΛ
  ⟨C, hC, fun k hk c ↦ (h k hk c).1⟩

/-- **The density of an interpolating sequence**, as in the proof of Theorem 1: if the Bessel
inequality holds in degree `k + 1` and the Bergman measures converge to `μeq`, then
`lim sup σ_k ≤ μeq`. -/
theorem IsInterpolating.limsupLE_of_bessel (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsInterpolating μ K Λ)
    (hB : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n (k + 1),
      ∑ a ∈ Λ k, p a ^ 2 / K k a a ≤ C * ∫ x, p x ^ 2 ∂μ)
    {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq] (hlim : BergmanConvergence μ K μeq) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) μeq := by
  obtain ⟨C, hC⟩ := hΛ.exists_abs_le_of_bessel hμ hK hB
  refine limsupLE_of_abs_le hμ hK (C := max C 0) (fun k hk ↦ ?_) hlim
  obtain ⟨κ, hκ, hκi, hest⟩ := hC k (by lia)
  refine ⟨κ, hκ, hκi, fun f L B hf _ ↦ (hest f L hf).trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right B.coe_nonneg) L.coe_nonneg
    (le_max_right _ _)

/-- **The density of an interpolating sequence**, without the Bessel inequality in degree `k + 1`
and for points anywhere in `ℝⁿ`. -/
theorem IsInterpolating.limsupLE (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsInterpolating μ K Λ) {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence μ K μeq) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) μeq := by
  obtain ⟨C, hC⟩ := hΛ.exists_abs_le hμ hK
  exact limsupLE_of_abs_le hμ hK hC hlim

/-- **The density of a sampling sequence** ([2, Theorem 1]): if the Bergman measures converge to
`μeq`, then `lim inf σ_k ≥ μeq`. -/
theorem IsSampling.liminfGE (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K) (hΛ : IsSampling μ K Λ)
    {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq] (hlim : BergmanConvergence μ K μeq) :
    LiminfGE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) μeq := by
  exact hΛ.liminfGE_bergman hμ hK hlim

end PolyInterp
