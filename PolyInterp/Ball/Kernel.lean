/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Distance
public import PolyInterp.Zonal.Localized

/-!
# The reproducing kernels of the ball and the kernels of Petrushev and Xu

The reproducing kernel of `P_k` in `L²(μ_a)` is `μ_a(𝔹)⁻¹ T_{S_k}(x, y)`, where `S_k` is a partial
sum of zonal polynomials. The kernels `L_k^a` of Theorem A of the paper (`locKernel`) are defined in
the same way with a cut-off function in place of the characteristic function of `[0, k]`, and here
are the properties (1)–(6) of that theorem, with the explicit function `ballSize`, which is
comparable to `β_k(μ_a, x)` (Proposition 4). See `blueprint/C_ball.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

open Polynomial

variable {n : ℕ} {a : ℝ} {φ : ℝ → ℝ}

/-- The kernel `L_k^a(x, y) = ∑ φ(j / k) P_j(x, y)` of Petrushev and Xu, where `P_j` is the
reproducing kernel of the polynomials of degree `j` orthogonal to those of lower degree for the
*normalized* measure `μ_a / μ_a(𝔹)`. -/
def locKernel (a : ℝ) (φ : ℝ → ℝ) (k : ℕ) (x y : Rn n) : ℝ :=
  zonalKer a (zonalSum (ballParam n a) (fun j ↦ φ ((j : ℝ) / k)) (2 * k)) x y

/-- The size `kⁿ / (√(1 - |x|²) + 1 / k)^{2a}` of the reproducing kernel on the diagonal. -/
def ballSize (n : ℕ) (a : ℝ) (k : ℕ) (x : Rn n) : ℝ :=
  (k : ℝ) ^ n / (height x + 1 / k) ^ (2 * a)

/-- The size is positive. -/
theorem ballSize_pos (a : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : Rn n) : 0 < ballSize n a k x := by
  sorry

/-- The size varies slowly. -/
theorem ballSize_le_mul (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) {x y : Rn n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ closedBall 0 1) :
    ballSize n a k y ≤ ballSize n a k x * (1 + k * ballDist x y) ^ (2 * a) := by
  sorry

/-- The reproducing kernel of `P_k`. -/
theorem IsKernel.eq_zonalKer (hn : 1 ≤ n) (ha : 0 ≤ a) {k : ℕ} {K : Rn n → Rn n → ℝ}
    (hK : IsKernel (polySpace n k) (ballMeasure n a) K) (x y : Rn n) :
    K x y = (ballMass n a)⁻¹ * zonalKer a (zonalSum (ballParam n a) (fun _ ↦ 1) k) x y := by
  sorry

/-- The kernel is symmetric: property (2) of Theorem A. -/
theorem locKernel_comm (a : ℝ) (φ : ℝ → ℝ) (k : ℕ) (x y : Rn n) :
    locKernel a φ k x y = locKernel a φ k y x := zonalKer_comm _ _ _ _

/-- The kernel is a polynomial of degree at most `2 k` in each variable: property (1). -/
theorem locKernel_mem_polySpace (a : ℝ) (φ : ℝ → ℝ) (k : ℕ) (x : Rn n) :
    locKernel a φ k x ∈ polySpace n (2 * k) := by
  sorry

/-- The kernel is continuous. -/
theorem continuous_locKernel (a : ℝ) (φ : ℝ → ℝ) (k : ℕ) :
    Continuous fun p : Rn n × Rn n ↦ locKernel a φ k p.1 p.2 := continuous_zonalKer _ _

/-- The kernel reproduces the polynomials of degree at most `k`: property (3). -/
theorem integral_locKernel_mul (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ) {k : ℕ} (hk : 1 ≤ k)
    {p : Rn n → ℝ} (hp : p ∈ polySpace n k) (x : Rn n) :
    (ballMass n a)⁻¹ * ∫ y, locKernel a φ k x y * p y ∂ballMeasure n a = p x := by
  sorry

/-- The decay away from the diagonal: property (4), with the function `ballSize`. -/
theorem exists_abs_locKernel_le (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1, ∀ y ∈ closedBall (0 : Rn n) 1,
      |locKernel a φ k x y| ≤
        C * √(ballSize n a k x * ballSize n a k y) / (1 + k * ballDist x y) ^ γ := by
  sorry

/-- The Lipschitz estimate: property (5), with the function `ballSize`. -/
theorem exists_abs_locKernel_sub_le (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ w ∈ closedBall (0 : Rn n) 1, ∀ y ∈ closedBall (0 : Rn n) 1,
      ∀ x ∈ closedBall (0 : Rn n) 1, ballDist x y ≤ 1 / k →
        |locKernel a φ k w x - locKernel a φ k w y| ≤
          C * (k * ballDist x y) * √(ballSize n a k w * ballSize n a k y) /
            (1 + k * ballDist w y) ^ γ := by
  sorry

/-- The kernels on the diagonal: `β_k ≤ μ_a(𝔹)⁻¹ L_k^a(x, x) ≤ β_{2k}`. -/
theorem diag_le_locKernel_le_diag (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel (ballMeasure n a) K) {k : ℕ} (hk : 1 ≤ k)
    (x : Rn n) :
    K k x x ≤ (ballMass n a)⁻¹ * locKernel a φ k x x ∧
      (ballMass n a)⁻¹ * locKernel a φ k x x ≤ K (2 * k) x x := by
  sorry

/-- The norm of `L_k^a(x, ·)`, as in the proof of Theorem 7:
`β_k ≤ μ_a(𝔹)⁻² ‖L_k^a(x, ·)‖² ≤ β_{2k}`. -/
theorem diag_le_integral_locKernel_sq_le_diag (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel (ballMeasure n a) K) {k : ℕ} (hk : 1 ≤ k)
    (x : Rn n) :
    K k x x ≤ (ballMass n a)⁻¹ ^ 2 * ∫ y, locKernel a φ k x y ^ 2 ∂ballMeasure n a ∧
      (ballMass n a)⁻¹ ^ 2 * ∫ y, locKernel a φ k x y ^ 2 ∂ballMeasure n a ≤ K (2 * k) x x := by
  sorry

/-- **Proposition 4**, with the function `ballSize`. -/
theorem exists_diag_bounds_ball (hn : 1 ≤ n) (ha : 0 ≤ a) {K : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      C⁻¹ * ballSize n a k x ≤ K k x x ∧ K k x x ≤ C * ballSize n a k x := by
  sorry

/-- The kernel near the diagonal: property (6), with the function `ballSize`. -/
theorem exists_locKernel_bounds_near (hn : 1 ≤ n) (ha : 0 ≤ a) (hφ : IsCutoff φ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ closedBall (0 : Rn n) 1,
      ∀ y ∈ closedBall (0 : Rn n) 1, ballDist x y ≤ ε / k →
        C⁻¹ * ballSize n a k y ≤ locKernel a φ k x y ∧
          locKernel a φ k x y ≤ C * ballSize n a k y := by
  sorry

end PolyInterp
