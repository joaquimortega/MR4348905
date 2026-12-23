/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Kernel
public import PolyInterp.Zonal.MehlerHeine
public import PolyInterp.Hilbert.Density

/-!
# The Bergman measures of the ball

The measures `(dim P_k)⁻¹ β_k(μ_a, x) dμ_a(x)` converge to `ballEquilibrium n`, for every `a ≥ 0`.
For `a = 0` the kernel on the diagonal is explicit; the general case follows by comparison.
In the paper this is a case of the theorem of Berman, Boucksom and Witt Nyström. See
`blueprint/G_density.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ}

/-- The equilibrium measure of the ball is a probability measure. -/
theorem isProbabilityMeasure_ballEquilibrium (hn : 1 ≤ n) :
    IsProbabilityMeasure (ballEquilibrium n) := by
  sorry

/-- The kernel on the diagonal for `a = 0`. -/
theorem diag_ball_zero (hn : 1 ≤ n) (hK : IsPolyKernel (ballMeasure n 0) K) (k : ℕ) {x : Rn n}
    (hx : x ∈ closedBall 0 1) :
    K k x x = (2 * ballMass n 0)⁻¹ * ((zonalSum (ballParam n 0) (fun _ ↦ 1) k).eval 1 +
      (zonalSum (ballParam n 0) (fun _ ↦ 1) k).eval (2 * ‖x‖ ^ 2 - 1)) := by
  sorry

/-- The limit of the kernels on the diagonal, for `a = 0`. -/
theorem tendsto_diag_ball_zero (hn : 1 ≤ n) (hK : IsPolyKernel (ballMeasure n 0) K) {x : Rn n}
    (hx : x ∈ ball 0 1) :
    Tendsto (fun k ↦ K k x x / dimPoly n k) atTop (𝓝 (ballMass n 0)⁻¹) := by
  sorry

/-- Comparison of the kernels of `μ_a` and `μ_0` on the diagonal: with the factor
`(1 - |y - x|² / 4)^j`, `j ≤ η k`, the weight `(1 - |y|²)^a` acts as its value at `x`. The estimate
is uniform in the compact subsets of the open ball. -/
theorem exists_diag_le_mul_diag_zero (hn : 1 ≤ n) (ha : 0 ≤ a) {K K₀ : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n a) K) (hK₀ : IsPolyKernel (ballMeasure n 0) K₀) {r : ℝ}
    (hr : r < 1) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ closedBall (0 : Rn n) r,
      (1 - ‖x‖ ^ 2) ^ a * K k x x ≤ (1 + ε) * K₀ (k + 2 * ⌊η * k⌋₊) x x ∧
        K₀ (k - 2 * ⌊η * k⌋₊) x x ≤ (1 + ε) * ((1 - ‖x‖ ^ 2) ^ a * K k x x) := by
  sorry

/-- The limit of the kernels on the diagonal:
`β_k(μ_a, x) / dim P_k → (1 - |x|²)^{-a} / μ₀(𝔹)`. -/
theorem tendsto_diag_ball (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    {x : Rn n} (hx : x ∈ ball 0 1) :
    Tendsto (fun k ↦ K k x x / dimPoly n k) atTop
      (𝓝 ((ballMass n 0)⁻¹ * (1 - ‖x‖ ^ 2) ^ (-a))) := by
  sorry

/-- The Bergman measures of the ball converge to the equilibrium measure. -/
theorem bergmanConvergence_ball (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K) :
    BergmanConvergence (ballMeasure n a) K (ballEquilibrium n) := by
  sorry

end PolyInterp
