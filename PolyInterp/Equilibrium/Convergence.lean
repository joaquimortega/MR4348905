/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.ConvexBody
public import Pluripotential.Equilibrium
public import PolyInterp.Domain.Kernel

/-!
# The theorem of Berman, Boucksom and Witt Nyström for convex domains

The general theorem of `Pluripotential.Equilibrium` applied to Lebesgue measure on a smooth bounded
convex domain of `ℝⁿ`, in terms of the definitions of the paper.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace PolyInterp

variable {n : ℕ}

/-- The envelope of the weight `0` is twice the extremal function of Siciak. -/
theorem polyEnvelope_eq_two_mul_siciak (hn : 1 ≤ n) {L : Set (Rn n)} (hi : (interior L).Nonempty)
    (z : Cn n) :
    Pluripotential.polyEnvelope (toCn '' L) (fun _ ↦ 0) z = 2 * siciak L z := by
  sorry

/-- The reproducing kernel on the diagonal is the Bergman function of the image of the measure in
`ℂⁿ`. -/
theorem IsPolyKernel.diag_eq_bergmanFun {Ω : Set (Rn n)} (hΩ : IsSmoothConvexDomain Ω)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel (volume.restrict Ω) K) {k : ℕ}
    {e : Pluripotential.Idx n k → MvPolynomial (Fin n) ℂ}
    (he : Pluripotential.IsPolyONB ((volume.restrict Ω).map toCn) (fun _ ↦ 0) k e) (x : Rn n) :
    K k x x = Pluripotential.bergmanFun (fun _ ↦ 0) k e (toCn x) := by
  sorry

/-- **Theorem of Berman, Boucksom and Witt Nyström** for Lebesgue measure on a smooth bounded convex
domain. -/
theorem IsSmoothConvexDomain.bermanBoucksomWittNystrom {Ω : Set (Rn n)}
    (hΩ : IsSmoothConvexDomain Ω) : BermanBoucksomWittNystrom Ω := by
  sorry

end PolyInterp
