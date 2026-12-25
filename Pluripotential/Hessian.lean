/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Defs

/-!
# The complex Hessian

Algebra of `complexHessian`, its sign for functions with the sub-mean value property, the model
weight `logWeight` and the regularized maximum.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

/-- The Levi form: `∑ vᵢ v̄ⱼ ∂²u/∂zᵢ∂z̄ⱼ = ¼ (D²u(v, v) + D²u(iv, iv))`. -/
theorem sum_mul_complexHessian {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) (v : Cn n) :
    ∑ i, ∑ j, v i * starRingEnd ℂ (v j) * complexHessian u z i j =
      (((fderiv ℝ (fderiv ℝ u) z v v +
        fderiv ℝ (fderiv ℝ u) z (Complex.I • v) (Complex.I • v)) / 4 : ℝ) : ℂ) := by
  sorry

theorem isHermitian_complexHessian {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) :
    (complexHessian u z).IsHermitian := by
  sorry

theorem posSemidef_complexHessian_iff {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) :
    (complexHessian u z).PosSemidef ↔ ∀ v : Cn n, 0 ≤ fderiv ℝ (fderiv ℝ u) z v v +
      fderiv ℝ (fderiv ℝ u) z (Complex.I • v) (Complex.I • v) := by
  sorry

theorem complexHessian_add {u v : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z)
    (hv : ContDiffAt ℝ 2 v z) :
    complexHessian (fun w ↦ u w + v w) z = complexHessian u z + complexHessian v z := by
  sorry

theorem complexHessian_const_mul (a : ℝ) {u : Cn n → ℝ} {z : Cn n} (hu : ContDiffAt ℝ 2 u z) :
    complexHessian (fun w ↦ a * u w) z = (a : ℂ) • complexHessian u z := by
  sorry

theorem complexHessian_add_const (u : Cn n → ℝ) (a : ℝ) (z : Cn n) :
    complexHessian (fun w ↦ u w + a) z = complexHessian u z := by
  sorry

theorem complexHessian_congr {u v : Cn n → ℝ} {z : Cn n} (h : u =ᶠ[𝓝 z] v) :
    complexHessian u z = complexHessian v z := by
  sorry

theorem contDiff_complexHessian_apply {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin n) :
    ContDiff ℝ ∞ fun z ↦ complexHessian u z i j := by
  sorry

theorem contDiff_det_complexHessian {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun z ↦ (complexHessian u z).det := by
  sorry

/-- The complex Hessian vanishes outside the support. -/
theorem complexHessian_eq_zero_of_notMem_tsupport {u : Cn n → ℝ} {z : Cn n} (h : z ∉ tsupport u) :
    complexHessian u z = 0 := by
  sorry

theorem IsSmoothPsh.maDensity_nonneg {u : Cn n → ℝ} (hu : IsSmoothPsh u) (z : Cn n) :
    0 ≤ maDensity u z := by
  sorry

theorem IsSmoothPsh.continuous_maDensity {u : Cn n → ℝ} (hu : IsSmoothPsh u) :
    Continuous (maDensity u) := by
  sorry

theorem IsSmoothPsh.add_const {u : Cn n → ℝ} (hu : IsSmoothPsh u) (a : ℝ) :
    IsSmoothPsh fun z ↦ u z + a := by
  sorry

/-- The combination `a u + b v`, `a, b ≥ 0`, of smooth plurisubharmonic functions. -/
theorem IsSmoothPsh.combo {u v : Cn n → ℝ} (hu : IsSmoothPsh u) (hv : IsSmoothPsh v) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IsSmoothPsh fun z ↦ a * u z + b * v z := by
  sorry

/-- A smooth function with the sub-mean value property is plurisubharmonic. -/
theorem IsSubmean.isSmoothPsh {u : Cn n → ℝ} (h : IsSubmean u) (hu : ContDiff ℝ ∞ u) :
    IsSmoothPsh u := by
  sorry

/-- The regularized maximum: if `θ` is smooth and convex with `0 ≤ θ' ≤ 1`, then `v + θ (w - v)` is
plurisubharmonic. -/
theorem IsSmoothPsh.regularizedMax {v w : Cn n → ℝ} (hv : IsSmoothPsh v) (hw : IsSmoothPsh w)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ s, 0 ≤ deriv θ s) (h1 : ∀ s, deriv θ s ≤ 1)
    (h2 : ∀ s, 0 ≤ deriv (deriv θ) s) : IsSmoothPsh fun z ↦ v z + θ (w z - v z) := by
  sorry

theorem isSmoothPsh_logWeight : IsSmoothPsh (logWeight : Cn n → ℝ) := by
  sorry

/-- The Hessian of `logWeight` is positive definite, uniformly on the bounded sets. -/
theorem exists_smul_one_le_complexHessian_logWeight (R : ℝ) :
    ∃ a > (0 : ℝ), ∀ z : Cn n, ‖z‖ ≤ R →
      (complexHessian logWeight z - (a : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  sorry

theorem det_complexHessian_logWeight (z : Cn n) :
    (complexHessian logWeight z).det = (((1 + ‖z‖ ^ 2) ^ (n + 1))⁻¹ : ℝ) := by
  sorry

theorem integrable_maDensity_logWeight : Integrable (maDensity (logWeight : Cn n → ℝ)) := by
  sorry

theorem integral_maDensity_logWeight : ∫ z : Cn n, maDensity logWeight z = 1 := by
  sorry

end Pluripotential
