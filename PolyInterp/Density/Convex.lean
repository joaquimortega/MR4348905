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

/-- The function `d(x, ∂Ω)^{-1/2}` is integrable in `Ω`. -/
theorem IsSmoothConvexDomain.integrableOn_inv_sqrt_bdDist (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) : IntegrableOn (fun x ↦ (√(bdDist Ω x))⁻¹) Ω := by
  sorry

/-- The Bernstein–Markov property of Lebesgue measure on a convex domain. -/
theorem IsSmoothConvexDomain.exists_sq_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C N : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ x ∈ Ω,
      p x ^ 2 ≤ C * (k : ℝ) ^ N * ∫ y in Ω, p y ^ 2 := by
  sorry

/-- A limit of the Bergman measures of `Ω` is comparable to `d(x, ∂Ω)^{-1/2} dV` (Section 2.1 of
the paper, for the equilibrium measure). -/
theorem IsSmoothConvexDomain.exists_limit_bounds (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)} [IsFiniteMeasure μeq]
    (hlim : BergmanConvergence (volume.restrict Ω) K μeq) :
    ∃ C : ℝ≥0, 0 < C ∧
      (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (√(bdDist Ω x))⁻¹) ≤ C • μeq ∧
      μeq ≤ C • (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (√(bdDist Ω x))⁻¹ := by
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
