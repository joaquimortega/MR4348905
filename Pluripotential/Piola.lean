/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Hessian

/-!
# Integration by parts for the Monge–Ampère density

The rows of the adjugate matrix of the complex Hessian of a smooth function have divergence zero.
This gives the integration by parts of `g ↦ tr (adj H(w) H(g))`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

/-- The derivative `∂f/∂zᵢ = ½ (∂f/∂xᵢ - i ∂f/∂yᵢ)`. -/
@[expose] noncomputable def wirt (i : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  (fderiv ℝ f z (EuclideanSpace.single i 1) -
    Complex.I * fderiv ℝ f z (Complex.I • EuclideanSpace.single i 1)) / 2

/-- The derivative `∂f/∂z̄ᵢ = ½ (∂f/∂xᵢ + i ∂f/∂yᵢ)`. -/
@[expose] noncomputable def wirtBar (i : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  (fderiv ℝ f z (EuclideanSpace.single i 1) +
    Complex.I * fderiv ℝ f z (Complex.I • EuclideanSpace.single i 1)) / 2

theorem complexHessian_eq_wirt {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (z : Cn n) (i j : Fin n) :
    complexHessian u z i j = wirt i (wirtBar j fun w ↦ (u w : ℂ)) z := by
  sorry

theorem complexHessian_eq_wirtBar {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (z : Cn n) (i j : Fin n) :
    complexHessian u z i j = wirtBar j (wirt i fun w ↦ (u w : ℂ)) z := by
  sorry

/-- **Piola identity**: the divergence of the adjugate matrix of the complex Hessian is zero. -/
theorem sum_wirt_adjugate {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (z : Cn n) (j : Fin n) :
    ∑ i, wirt i (fun w ↦ (complexHessian u w).adjugate j i) z = 0 := by
  sorry

theorem sum_wirtBar_adjugate {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (z : Cn n) (i : Fin n) :
    ∑ j, wirtBar j (fun w ↦ (complexHessian u w).adjugate j i) z = 0 := by
  sorry

/-- Integration by parts of a Wirtinger derivative. -/
theorem integral_mul_wirt {f g : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (i : Fin n) :
    ∫ z, f z * wirt i g z = -∫ z, wirt i f z * g z := by
  sorry

theorem integral_mul_wirtBar {f g : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (i : Fin n) :
    ∫ z, f z * wirtBar i g z = -∫ z, wirtBar i f z * g z := by
  sorry

/-- The operator `g ↦ tr (adj H(w) H(g))` is symmetric. -/
theorem integral_mul_trace_adjugate {w f g : Cn n → ℝ} (hw : ContDiff ℝ ∞ w)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ z, (f z : ℂ) * ((complexHessian w z).adjugate * complexHessian g z).trace =
      ∫ z, (g z : ℂ) * ((complexHessian w z).adjugate * complexHessian f z).trace := by
  sorry

/-- Jacobi's formula, integrated on a segment of matrices. -/
theorem det_sub_det_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    A.det - B.det =
      ∫ s in (0 : ℝ)..1, ((B + (s : ℂ) • (A - B)).adjugate * (A - B)).trace := by
  sorry

/-- Monge–Ampère densities that differ in a compact set have the same integral. -/
theorem integral_det_sub_eq_zero {u v : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport fun z ↦ u z - v z) :
    ∫ z, ((complexHessian u z).det - (complexHessian v z).det) = 0 := by
  sorry

/-- The difference of two Monge–Ampère densities, tested with `f`. -/
theorem integral_mul_det_sub {u v f : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ z, (f z : ℂ) * ((complexHessian u z).det - (complexHessian v z).det) =
      ∫ s in (0 : ℝ)..1, ∫ z, ((u z - v z : ℝ) : ℂ) *
        ((complexHessian (fun w ↦ v w + s * (u w - v w)) z).adjugate *
          complexHessian f z).trace := by
  sorry

end Pluripotential
