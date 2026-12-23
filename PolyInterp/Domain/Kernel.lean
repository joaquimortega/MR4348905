/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Domain.Metric

/-!
# Localized kernels and reproducing kernels in a convex domain

The kernels of Petrushev and Xu for Lebesgue measure (`a = 1 / 2`) in the adapted balls of a convex
domain, the peak polynomials made of one-dimensional kernels in a cube, and Theorem 3: the estimate
of the reproducing kernel on the diagonal. See `blueprint/E_domain.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)} {φ : ℝ → ℝ}

/-- The kernel `L_k^{1/2}` for the ball of centre `p` and radius `r` with Lebesgue measure. -/
def scaledKernel (φ : ℝ → ℝ) (k : ℕ) (p : Rn n) (r : ℝ) (x y : Rn n) : ℝ :=
  (r ^ n * ballMass n (1 / 2))⁻¹ * locKernel (1 / 2) φ k (r⁻¹ • (x - p)) (r⁻¹ • (y - p))

/-- The kernel reproduces the polynomials of degree at most `k`. -/
theorem setIntegral_scaledKernel_mul (hn : 1 ≤ n) (hφ : IsCutoff φ) {k : ℕ} (hk : 1 ≤ k)
    {q : Rn n → ℝ} (hq : q ∈ polySpace n k) (p : Rn n) {r : ℝ} (hr : 0 < r) (x : Rn n) :
    ∫ y in ball p r, scaledKernel φ k p r x y * q y = q x := by
  sorry

/-- The kernel of the adapted ball of `x` decays away from `x`. -/
theorem exists_abs_scaledKernel_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) (hφ : IsCutoff φ)
    {r C₀ : ℝ} (hr : 0 < r) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω, ∀ p, IsAdaptedBall Ω r C₀ x p → ∀ y ∈ ball p r,
      |scaledKernel φ k p r x y| ≤ C * domainSize Ω k x / (1 + k * modelDist Ω x y) ^ γ := by
  sorry

/-- The Lipschitz estimate of the kernel of the adapted ball of `x` near `x`. -/
theorem exists_abs_scaledKernel_sub_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hφ : IsCutoff φ) {r C₀ : ℝ} (hr : 0 < r) (γ : ℝ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω, ∀ p, IsAdaptedBall Ω r C₀ x p →
      ∀ z ∈ ball p r, modelDist Ω x z ≤ δ / k → ∀ y ∈ ball p r,
        |scaledKernel φ k p r x y - scaledKernel φ k p r z y| ≤
          C * (k * modelDist Ω x z) * domainSize Ω k x / (1 + k * modelDist Ω x y) ^ γ := by
  sorry

/-- **Peak polynomials.** The products of one-dimensional kernels in a cube that contains `Ω`, used
in the proof of the necessity in Theorem 6. -/
theorem IsSmoothConvexDomain.exists_peak (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω, ∃ q ∈ polySpace n k,
      (∀ y ∈ distBall (modelDist Ω) Ω x (ε / k), 1 ≤ q y) ∧
        ∫ y in Ω, q y ^ 2 ≤ C / domainSize Ω k x := by
  sorry

/-- **Theorem 3**, with the function `domainSize`. -/
theorem IsSmoothConvexDomain.exists_diag_bounds (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel (volume.restrict Ω) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω,
      C⁻¹ * domainSize Ω k x ≤ K k x x ∧ K k x x ≤ C * domainSize Ω k x := by
  sorry

end PolyInterp
