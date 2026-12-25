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
    ∀ s, 1 ≤ s → θ s = s := by
  sorry

theorem IsSmoothPsh.integrable_maDensity {w : Cn n → ℝ} (hw : IsSmoothPsh w)
    (hg : HasLogGrowth w) : Integrable (maDensity w) := by
  sorry

/-- **Total mass**: a smooth plurisubharmonic function with `w ≤ log (1 + ‖z‖²) + C` has
Monge–Ampère mass at most `1`. -/
theorem IsSmoothPsh.integral_maDensity_le_one {w : Cn n → ℝ} (hw : IsSmoothPsh w)
    (hg : HasLogGrowth w) : ∫ z, maDensity w z ≤ 1 := by
  sorry

/-- `a tr (adj A) ≤ det (A + a)` for a positive semidefinite matrix. -/
theorem mul_trace_adjugate_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {a : ℝ}
    (ha : 0 ≤ a) : a * A.adjugate.trace.re ≤ (A + (a : ℂ) • 1).det.re := by
  sorry

/-- `|tr (adj A · B)| ≤ (∑ |Bᵢⱼ|) tr (adj A)` for a positive semidefinite matrix `A`. -/
theorem norm_trace_adjugate_mul_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(A.adjugate * B).trace‖ ≤ (∑ i, ∑ j, ‖B i j‖) * A.adjugate.trace.re := by
  sorry

/-- **Weak continuity** of the Monge–Ampère density. -/
theorem exists_abs_integral_maDensity_sub_le {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : Cn n → ℝ, IsSmoothPsh u → HasLogGrowth u → IsSmoothPsh v →
      HasLogGrowth v → ∀ δ : ℝ, (∀ z ∈ tsupport f, |u z - v z| ≤ δ) →
        |∫ z, f z * (maDensity u z - maDensity v z)| ≤ C * δ := by
  sorry

end Pluripotential
