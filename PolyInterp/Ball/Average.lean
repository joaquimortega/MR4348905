/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Hilbert.PolySpace
public import PolyInterp.Zonal.Basic

/-!
# Averages of zonal functions on the ball

For a polynomial `g` in one variable, the kernel
`T_g(x, y) = ∫ g(⟨x, y⟩ + u √(1 - |x|²) √(1 - |y|²)) dτ_a(u)` on the unit ball, where
`τ_a` is the probability measure on `[-1, 1]` with density
`c (1 - u²)^{a - 1}`, and half the sum of the masses at `±1` for `a = 0`. The main result is
`exists_integral_mul_zonalKer`: the integral of `T_g(x, ·)` against a polynomial for the measure
`μ_a` is a one-variable integral for the weight of the Gegenbauer polynomials with parameter
`a + (n - 1) / 2`. The reproducing kernels of the ball (Xu) and the kernels of Petrushev and Xu are
of this form. See `blueprint/C_ball.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

open Polynomial

variable {n : ℕ} {a : ℝ}

/-- The last coordinate `√(1 - |x|²)` of the point of the sphere of `ℝⁿ⁺¹` over the point `x` of the
ball. -/
def height (x : Rn n) : ℝ := √(1 - ‖x‖ ^ 2)

/-- The parameter `α = a + n / 2 - 1` of the Jacobi polynomials that correspond to `μ_a` in
dimension `n`. -/
def ballParam (n : ℕ) (a : ℝ) : ℝ := a + n / 2 - 1

/-- The probability measure `τ_a` on `[-1, 1]`. -/
def latMeasure (a : ℝ) : Measure ℝ :=
  if a = 0 then (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))
  else (jacobiMeasure (a - 1) (a - 1) univ)⁻¹ • jacobiMeasure (a - 1) (a - 1)

/-- `τ_a` is a probability measure. -/
theorem isProbabilityMeasure_latMeasure (ha : 0 ≤ a) : IsProbabilityMeasure (latMeasure a) := by
  sorry

/-- `τ_a` is carried by `[-1, 1]`. -/
theorem ae_mem_latMeasure (ha : 0 ≤ a) : ∀ᵐ u ∂latMeasure a, u ∈ Icc (-1 : ℝ) 1 := by
  sorry

/-- The kernel `T_g(x, y)` for points of the ball. -/
def zonalAvg (a : ℝ) (g : ℝ[X]) (x y : Rn n) : ℝ :=
  ∫ u, g.eval (⟪x, y⟫ + u * (height x * height y)) ∂latMeasure a

/-- The polynomial in `x` and `y` that coincides with `T_g(x, y)` on the ball: the odd powers of `u`
have integral zero. -/
def zonalKer (a : ℝ) (g : ℝ[X]) (x y : Rn n) : ℝ :=
  ∑ m ∈ Finset.range (g.natDegree + 1), g.coeff m * ∑ i ∈ Finset.range (m / 2 + 1),
    (m.choose (2 * i) : ℝ) * (∫ u, u ^ (2 * i) ∂latMeasure a) * ⟪x, y⟫ ^ (m - 2 * i) *
      ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) ^ i

/-- The two kernels coincide on the ball. -/
theorem zonalKer_eq_zonalAvg (ha : 0 ≤ a) (g : ℝ[X]) {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) : zonalKer a g x y = zonalAvg a g x y := by
  sorry

/-- The kernel is symmetric. -/
theorem zonalKer_comm (a : ℝ) (g : ℝ[X]) (x y : Rn n) : zonalKer a g x y = zonalKer a g y x := by
  sorry

/-- The kernel is linear in `g`. -/
theorem zonalKer_sum {ι : Type*} (a : ℝ) (s : Finset ι) (c : ι → ℝ) (g : ι → ℝ[X]) (x y : Rn n) :
    zonalKer a (∑ i ∈ s, C (c i) * g i) x y = ∑ i ∈ s, c i * zonalKer a (g i) x y := by
  sorry

/-- As a function of `y` the kernel is a polynomial of degree at most the degree of `g`. -/
theorem zonalKer_mem_polySpace (a : ℝ) {g : ℝ[X]} {N : ℕ} (hg : g.natDegree ≤ N) (x : Rn n) :
    zonalKer a g x ∈ polySpace n N := by
  sorry

/-- The kernel is continuous. -/
theorem continuous_zonalKer (a : ℝ) (g : ℝ[X]) :
    Continuous fun p : Rn n × Rn n ↦ zonalKer a g p.1 p.2 := by
  sorry

/-- The argument of `g` in the definition of `T_g` is in `[-1, 1]`. -/
theorem inner_add_mul_height_mem {x y : Rn n} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1)
    {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : ⟪x, y⟫ + u * (height x * height y) ∈ Icc (-1 : ℝ) 1 := by
  sorry

/-- A bound of `g` on `[-1, 1]` is a bound of the kernel on the ball. -/
theorem abs_zonalKer_le (ha : 0 ≤ a) {g : ℝ[X]} {M : ℝ}
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, |g.eval t| ≤ M) {x y : Rn n}
    (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1) : |zonalKer a g x y| ≤ M := by
  sorry

/-- The measure `μ_a` is finite, positive and carried by the ball. -/
theorem isAdmissible_ballMeasure (hn : 1 ≤ n) (ha : 0 ≤ a) : IsAdmissible (ballMeasure n a) := by
  sorry

/-- The total mass of `μ_a`. -/
def ballMass (n : ℕ) (a : ℝ) : ℝ := (ballMeasure n a).real univ

/-- The total mass of `μ_a` is positive. -/
theorem ballMass_pos (hn : 1 ≤ n) (ha : 0 ≤ a) : 0 < ballMass n a := by
  sorry

/-- `μ_a` is carried by the open ball. -/
theorem ae_mem_ball_ballMeasure (hn : 1 ≤ n) (a : ℝ) : ∀ᵐ x ∂ballMeasure n a, x ∈ ball 0 1 := by
  sorry

/-- An integral with respect to `μ_a`. -/
theorem integral_ballMeasure (a : ℝ) (f : Rn n → ℝ) :
    ∫ x, f x ∂ballMeasure n a = ∫ x in closedBall 0 1, (1 - ‖x‖ ^ 2) ^ (a - 1 / 2) * f x := by
  sorry

/-- **Reduction to one variable.** For a point `x` of the ball and a polynomial `q` of degree at
most `k` there is a polynomial `Q` in one variable of degree at most `k`, with `Q(1) = q(x)`, such
that the integral of `T_g(x, ·) q` is that of `g Q`, for normalized measures and all `g`. -/
theorem exists_integral_mul_zonalKer (hn : 1 ≤ n) (ha : 0 ≤ a) {k : ℕ} {q : Rn n → ℝ}
    (hq : q ∈ polySpace n k) {x : Rn n} (hx : x ∈ closedBall 0 1) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k ∧ Q.eval 1 = q x ∧ ∀ g : ℝ[X],
      (ballMass n a)⁻¹ * ∫ y, zonalKer a g x y * q y ∂ballMeasure n a =
        ((jacobiMeasure (ballParam n a) (ballParam n a)).real univ)⁻¹ *
          ∫ t, g.eval t * Q.eval t ∂jacobiMeasure (ballParam n a) (ballParam n a) := by
  sorry

end PolyInterp
