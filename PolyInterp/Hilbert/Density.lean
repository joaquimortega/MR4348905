/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Hilbert.PolySpace
public import PolyInterp.Hilbert.Transport

/-!
# Transport plans and densities

The part of the proof of Theorem 1 that belongs to Hilbert space theory: the transport plan of Lev
and Ortega-Cerdà between the measures of the points of an interpolating sequence and measures below
the Bergman measures; the estimate of its cost by the off-diagonal estimate of the kernel; and the
corresponding theorem for sampling sequences. Adapted from the files `OffDiagonal.lean`,
`Interpolation.lean` and `Sampling.lean` of `RealSampling/Hilbert/` in the project MR3805019,
the formalization of the paper [2]. See `blueprint/A_hilbert.md`.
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
  sorry

/-- The Riesz–Fischer property in terms of the moment problem (page 832): for all values there is an
interpolating polynomial with control of the norm. -/
theorem IsRieszFischer.exists_interpolant (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsRieszFischer μ K Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ v : Rn n → ℝ, ∃ p ∈ polySpace n k,
      (∀ a ∈ Λ k, p a / √(K k a a) = v a) ∧ ∫ x, p x ^ 2 ∂μ ≤ C * ∑ a ∈ Λ k, v a ^ 2 := by
  sorry

/-- Conversely, if the moment problem can be solved with control of the norm, the sequence has the
Riesz–Fischer property. -/
theorem isRieszFischer_of_interpolant (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ v : Rn n → ℝ, ∃ p ∈ polySpace n k,
      (∀ a ∈ Λ k, p a / √(K k a a) = v a) ∧ ∫ x, p x ^ 2 ∂μ ≤ C * ∑ a ∈ Λ k, v a ^ 2) :
    IsRieszFischer μ K Λ := by
  sorry

/-- The Bessel property in terms of the point values (1.2). -/
theorem bessel_iff (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K) {C : ℝ} (hC : 0 < C) (k : ℕ)
    (S : Finset (Rn n)) :
    (∀ c : Rn n → ℝ, ∫ x, (∑ a ∈ S, c a * normalizedKernel (K k) a x) ^ 2 ∂μ ≤
        C * ∑ a ∈ S, c a ^ 2) ↔
      ∀ p ∈ polySpace n k, ∑ a ∈ S, p a ^ 2 / K k a a ≤ C * ∫ x, p x ^ 2 ∂μ := by
  sorry

/-- An interpolating sequence has the Riesz–Fischer property. -/
theorem IsInterpolating.isRieszFischer (hΛ : IsInterpolating μ K Λ) : IsRieszFischer μ K Λ :=
  let ⟨C, hC, h⟩ := hΛ
  ⟨C, hC, fun k hk c ↦ (h k hk c).1⟩

/-- An interpolating set of degree `k` has at most `dim P_k` points. -/
theorem IsInterpolating.card_le (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsInterpolating μ K Λ) {k : ℕ} (hk : 1 ≤ k) : (Λ k).card ≤ dimPoly n k := by
  sorry

/-- **The density of an interpolating sequence**, as in the proof of Theorem 1: if the Bessel
inequality holds in degree `k + 1` and the Bergman measures converge to `μeq`, then
`lim sup σ_k ≤ μeq`. -/
theorem IsInterpolating.limsupLE_of_bessel (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsInterpolating μ K Λ)
    (hB : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n (k + 1),
      ∑ a ∈ Λ k, p a ^ 2 / K k a a ≤ C * ∫ x, p x ^ 2 ∂μ)
    {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq] (hlim : BergmanConvergence μ K μeq) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) μeq := by
  sorry

/-- **The density of an interpolating sequence**, without the Bessel inequality in degree `k + 1`
and for points anywhere in `ℝⁿ`. -/
theorem IsInterpolating.limsupLE (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsInterpolating μ K Λ) {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence μ K μeq) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) μeq := by
  sorry

/-- **The density of a sampling sequence** ([2, Theorem 1]): if the Bergman measures converge to
`μeq`, then `lim inf σ_k ≥ μeq`. -/
theorem IsSampling.liminfGE (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K) (hΛ : IsSampling μ K Λ)
    {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq] (hlim : BergmanConvergence μ K μeq) :
    LiminfGE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) μeq := by
  sorry

end PolyInterp
