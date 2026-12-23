/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Hilbert.PolySpace

/-!
# Anisotropic distances and Carleson measures

The common part of the proofs of Theorems 5, 6, 7 and of Lemma B: a set `S ⊆ ℝⁿ` with a distance
`ρ`, a measure `μ` and functions `V_k` such that the ball of radius `1 / k` centred at `x` has
measure comparable to `1 / V_k(x)`, and `V_k` varies slowly. It is applied to the unit ball with the
measure `μ_a`, and to a convex domain with Lebesgue measure. See `blueprint/D_localized.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ}

/-- The set `S` with the distance `ρ` and the measure `μ`; the ball of centre `x` and radius `1 / k`
has measure comparable to `1 / V_k(x)`. -/
structure IsLocalized (S : Set (Rn n)) (ρ : Rn n → Rn n → ℝ) (μ : Measure (Rn n))
    (V : ℕ → Rn n → ℝ) : Prop where
  measurableSet : MeasurableSet S
  measurable_dist : Measurable fun p : Rn n × Rn n ↦ ρ p.1 p.2
  measurable_size : ∀ k, Measurable (V k)
  isFiniteMeasure : IsFiniteMeasure μ
  dist_self : ∀ x ∈ S, ρ x x = 0
  dist_nonneg : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ ρ x y
  dist_comm : ∀ x ∈ S, ∀ y ∈ S, ρ x y = ρ y x
  dist_triangle : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ρ x z ≤ ρ x y + ρ y z
  size_pos : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S, 0 < V k x
  exists_size_le : ∃ C q : ℝ, 0 < C ∧ 0 ≤ q ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S, ∀ y ∈ S,
    V k y ≤ C * V k x * (1 + k * ρ x y) ^ q
  exists_measure_le : ∃ C Q : ℝ, 0 < C ∧ 0 ≤ Q ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S, ∀ R : ℝ, 1 ≤ R →
    μ (distBall ρ S x (R / k)) ≤ ENNReal.ofReal (C * R ^ Q / V k x)
  exists_le_measure : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S,
    ENNReal.ofReal (c / V k x) ≤ μ (distBall ρ S x (ε / k))

variable {S : Set (Rn n)} {ρ : Rn n → Rn n → ℝ} {μ : Measure (Rn n)} {V : ℕ → Rn n → ℝ}

/-- **Lemma B**, abstract form. -/
theorem IsLocalized.exists_lintegral_le (h : IsLocalized S ρ μ V) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ≥ γ₀, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S,
      ∫⁻ y in S, ENNReal.ofReal (V k y ^ β / (1 + k * ρ x y) ^ γ) ∂μ ≤
        ENNReal.ofReal (C * V k x ^ (β - 1)) := by
  sorry

/-- The points of a finite `ε / k`-separated set in a ball of radius `R / k` are at most a constant
that depends on `ε` and `R`. -/
theorem IsLocalized.exists_card_le (h : IsLocalized S ρ μ V) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset (Rn n), (Λ : Set (Rn n)) ⊆ S →
      ((Λ : Set (Rn n)).Pairwise fun a b ↦ ε / k ≤ ρ a b) → ∀ x ∈ S,
        ((Λ : Set (Rn n)) ∩ distBall ρ S x (R / k)).ncard ≤ N := by
  sorry

/-- A bound of the measure `ν` on the balls of radius `ε / k` gives a bound on the balls of radius
`R / k`. -/
theorem IsLocalized.exists_measure_ball_le (h : IsLocalized S ρ μ V) {ε : ℝ} (hε : 0 < ε)
    (R : ℝ) :
    ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ (ν : Measure (Rn n)) (A : ℝ≥0),
      (∀ x ∈ S, ν (distBall ρ S x (ε / k)) ≤ A * ENNReal.ofReal (V k x)⁻¹) →
        ∀ x ∈ S, ν (distBall ρ S x (R / k)) ≤ C * A * ENNReal.ofReal (V k x)⁻¹ := by
  sorry

/-- **Sufficiency of the Carleson condition**, abstract form of the proof of Theorem 6: if a
function `f` is bounded by the integral of `g` against the kernel `V_k(x) (1 + k ρ(x, y))^{-γ}`, and
the measure `ν` satisfies `ν(B(x, ε / k)) ≤ A / V_k(x)`, then `∫ f dν ≤ C A ∫ g dμ`. -/
theorem IsLocalized.exists_lintegral_le_of_ball (h : IsLocalized S ρ μ V) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ≥ γ₀, ∀ ε > (0 : ℝ), ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k →
      ∀ (ν : Measure (Rn n)) (A : ℝ≥0),
        (∀ x ∈ S, ν (distBall ρ S x (ε / k)) ≤ A * ENNReal.ofReal (V k x)⁻¹) →
          ∀ f g : Rn n → ℝ≥0∞, Measurable g →
            (∀ x ∈ S, f x ≤ ∫⁻ y in S, ENNReal.ofReal (V k x / (1 + k * ρ x y) ^ γ) * g y ∂μ) →
              ∫⁻ x in S, f x ∂ν ≤ C * A * ∫⁻ y in S, g y ∂μ := by
  sorry

/-- The measures `∑ δ_a / β(a)` of separated finite sets satisfy the Carleson condition. -/
theorem IsLocalized.exists_sum_dirac_le (h : IsLocalized S ρ μ V) {ε c : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (R : ℝ) :
    ∃ A : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ (Λ : Finset (Rn n)) (β : Rn n → ℝ), (Λ : Set (Rn n)) ⊆ S →
      ((Λ : Set (Rn n)).Pairwise fun a b ↦ ε / k ≤ ρ a b) → (∀ a ∈ Λ, c * V k a ≤ β a) →
        ∀ x ∈ S, (∑ a ∈ Λ, ENNReal.ofReal (β a)⁻¹ • Measure.dirac a) (distBall ρ S x (R / k)) ≤
          A * ENNReal.ofReal (V k x)⁻¹ := by
  sorry

end PolyInterp
