/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Hilbert.Density
public import PolyInterp.Domain.Carleson

/-!
# The density of interpolating sequences in a convex domain

Theorem 1 of the paper. The equilibrium measure enters only through the limit of the Bergman
measures `(dim P_k)⁻¹ β_k dV`; the statement for the equilibrium measure uses the theorem of
Berman, Boucksom and Witt Nyström as a hypothesis. See `blueprint/G_density.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)} {K : ℕ → Rn n → Rn n → ℝ}

/-- `lim sup σ_k(A) ≤ σ₀(A)` for the measurable sets with boundary of measure zero. -/
theorem LimsupLE.limsup_measure_le {σ : ℕ → Measure (Rn n)} {σ₀ : Measure (Rn n)}
    [IsFiniteMeasure σ₀] (h : LimsupLE σ σ₀) {A : Set (Rn n)} (hA : σ₀ (frontier A) = 0) :
    limsup (fun k ↦ σ k A) atTop ≤ σ₀ A := by
  sorry

/-- `lim inf σ_k(U) ≥ σ₀(U)` for the open sets. -/
theorem LiminfGE.le_liminf_measure {σ : ℕ → Measure (Rn n)} {σ₀ : Measure (Rn n)}
    (h : LiminfGE σ σ₀) {U : Set (Rn n)} (hU : IsOpen U) :
    σ₀ U ≤ liminf (fun k ↦ σ k U) atTop := by
  sorry

/-- The function `d(x, ∂Ω)^{-1/2}` is integrable in `Ω`. -/
theorem IsSmoothConvexDomain.integrableOn_inv_sqrt_bdDist (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) : IntegrableOn (fun x ↦ (√(bdDist Ω x))⁻¹) Ω := by
  sorry

/-- A limit of the Bergman measures of `Ω` is absolutely continuous, by Theorem 3. -/
theorem IsSmoothConvexDomain.absolutelyContinuous (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)} [IsFiniteMeasure μeq]
    (hlim : BergmanConvergence (volume.restrict Ω) K μeq) : μeq ≪ volume.restrict Ω := by
  sorry

/-- **Theorem 1** for the limit `μeq` of the Bergman measures, whatever it is. -/
theorem IsInterpolating.limsupLE_convex (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {Λ : ℕ → Finset (Rn n)}
    (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω) (hΛ : IsInterpolating (volume.restrict Ω) K Λ)
    {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence (volume.restrict Ω) K μeq) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) μeq := by
  sorry

end PolyInterp
