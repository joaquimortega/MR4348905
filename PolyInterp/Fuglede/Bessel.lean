/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Zonal.MehlerHeine
public import PolyInterp.Ball.Average
public import TauCeti.Analysis.SpecialFunctions.Bessel.Basic

/-!
# The Fourier transform of the ball and the zeros of Bessel functions

`∫_𝔹 e^{i⟨x, ξ⟩} dx = (2π)^{n/2} J*_{n/2}(|ξ|)`, and an asymptotic property of the zeros of `J_ν`:
the distance between two large zeros `r < r'` is close to a multiple of `π`, with an error
`O((r' - r) / r²)`. See `blueprint/H_orthogonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ}

/-- The Fourier transform of the characteristic function of the unit ball. -/
theorem integral_exp_inner_ball (hn : 1 ≤ n) (ξ : Rn n) :
    ∫ x in closedBall (0 : Rn n) 1, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℝ)) =
      ((2 * Real.pi) ^ ((n : ℝ) / 2) * besselStar (n / 2) ‖ξ‖ : ℝ) := by
  sorry

/-- The function `√r J_ν(r)` satisfies `f'' = -(1 - (ν² - 1/4) / r²) f`. -/
theorem exists_hasDerivAt_sqrt_mul_bessel {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ f' : ℝ → ℝ, ∀ r : ℝ, 0 < r →
      HasDerivAt (fun s ↦ √s * (s ^ ν * besselStar ν s)) (f' r) r ∧
        HasDerivAt f' (-(1 - (ν ^ 2 - 1 / 4) / r ^ 2) * (√r * (r ^ ν * besselStar ν r))) r := by
  sorry

/-- **Differences of zeros.** If `r < r'` are large zeros of `J_ν` then
`|sin (r' - r)| ≤ C (r' - r) / r²`. -/
theorem exists_abs_sin_sub_le {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r r' : ℝ, R ≤ r → r ≤ r' → besselStar ν r = 0 →
      besselStar ν r' = 0 → |Real.sin (r' - r)| ≤ C * (r' - r) / r ^ 2 := by
  sorry

/-- If `ν > 1/2`, two large zeros of `J_ν` do not differ by a multiple of `π`, if their
difference is bounded. -/
theorem exists_sin_sub_ne_zero {ν : ℝ} (hν : 1 / 2 < ν) (D : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ r r' : ℝ, R ≤ r → r < r' → r' ≤ r + D → besselStar ν r = 0 →
      besselStar ν r' = 0 → Real.sin (r' - r) ≠ 0 := by
  sorry

end PolyInterp
