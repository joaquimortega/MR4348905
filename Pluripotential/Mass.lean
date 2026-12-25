/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Piola

/-!
# Total mass and weak continuity of the Monge–Ampère density

The Monge–Ampère mass of a smooth plurisubharmonic function of logarithmic growth is at most `1`,
and the Monge–Ampère density depends continuously on the function, for the uniform convergence.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

/-- A smooth convex function which is `0` on `(-∞, -1]` and the identity on `[1, ∞)`. -/
theorem exists_smooth_convex_pos_part : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, 0 ≤ deriv θ s) ∧
    (∀ s, deriv θ s ≤ 1) ∧ (∀ s, 0 ≤ deriv (deriv θ) s) ∧ (∀ s ≤ -1, θ s = 0) ∧
    (∀ s, 1 ≤ s → θ s = s) ∧ ∀ s, max s 0 ≤ θ s := by
  sorry

/-- **Gluing.** Let `v` and `w` be smooth and plurisubharmonic, `v + 1 ≤ w` on the ball of radius
`r` and `w + 1 < v` on the sphere of radius `R > r`. There is a smooth plurisubharmonic function
equal to `w` on the ball of radius `r` and to `v` outside the ball of radius `R`, and at least
`max v w` in the ball of radius `R`. -/
theorem exists_glue {v w : Cn n → ℝ} (hv : IsSmoothPsh v) (hw : IsSmoothPsh w) {r R : ℝ}
    (hrR : r < R) (h1 : ∀ z ∈ closedBall (0 : Cn n) r, v z + 1 ≤ w z)
    (h2 : ∀ z ∈ sphere (0 : Cn n) R, w z + 1 < v z) :
    ∃ g : Cn n → ℝ, IsSmoothPsh g ∧ (∀ z ∈ closedBall (0 : Cn n) r, g z = w z) ∧
      (∀ z, R ≤ ‖z‖ → g z = v z) ∧ ∀ z ∈ closedBall (0 : Cn n) R, max (v z) (w z) ≤ g z := by
  sorry

/-- Smooth plurisubharmonic functions that are equal outside a ball have the same Monge–Ampère mass
in the ball. -/
theorem setIntegral_maDensity_eq_of_eqOn {u v : Cn n → ℝ} (hu : IsSmoothPsh u) (hv : IsSmoothPsh v)
    {R : ℝ} (h : ∀ z, R ≤ ‖z‖ → u z = v z) :
    ∫ z in ball (0 : Cn n) R, maDensity u z = ∫ z in ball (0 : Cn n) R, maDensity v z := by
  sorry

/-- **Total mass**: a smooth plurisubharmonic function with `u ≤ L log (1 + ‖z‖²) + C` has
Monge–Ampère mass at most `Lⁿ`. -/
theorem IsSmoothPsh.integral_maDensity_le {u : Cn n → ℝ} (hu : IsSmoothPsh u) {L : ℝ} (hL : 0 ≤ L)
    (hg : HasLogGrowth L u) :
    Integrable (maDensity u) ∧ ∫ z, maDensity u z ≤ L ^ n := by
  sorry

/-- **Lower bound of the mass**, uniform in the class `|u - log (1 + ‖z‖²)| ≤ C`. -/
theorem exists_le_setIntegral_maDensity (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ u : Cn n → ℝ, IsSmoothPsh u → (∀ z, |u z - logWeight z| ≤ C) →
      1 - η ≤ ∫ z in ball (0 : Cn n) R, maDensity u z := by
  sorry

/-- `tr (adj A · B) ≤ det (A + B)` for positive semidefinite matrices. -/
theorem trace_adjugate_mul_le_det_add {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (A.adjugate * B).trace.re ≤ (A + B).det.re := by
  sorry

/-- **Weak continuity** of the Monge–Ampère density. The constant depends only on `f` and `L`. -/
theorem exists_abs_integral_maDensity_sub_le {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : Cn n → ℝ, IsSmoothPsh u → HasLogGrowth L u → IsSmoothPsh v →
      HasLogGrowth L v → ∀ δ : ℝ, 0 ≤ δ → (∀ z ∈ tsupport f, |u z - v z| ≤ δ) →
        |∫ z, f z * (maDensity u z - maDensity v z)| ≤ C * δ := by
  sorry

end Pluripotential
