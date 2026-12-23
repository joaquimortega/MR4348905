/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Fuglede.Bessel

/-!
# Orthogonal exponentials in the ball

Theorem D of the paper (Fuglede): in dimension `n > 1` there is no infinite set of exponentials
pairwise orthogonal in `L²(𝔹)`. See `blueprint/H_orthogonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ}

/-- An infinite set whose distances are zeros of `J_{n/2}` is in a line. -/
theorem collinear_of_besselStar_eq_zero (hn : 1 ≤ n) {Λ : Set (Rn n)} (hΛ : Λ.Infinite)
    (h : Λ.Pairwise fun a b ↦ besselStar (n / 2) ‖a - b‖ = 0) : Collinear ℝ Λ := by
  sorry

/-- The distances of an infinite set, if they are zeros of `J_{n/2}`, are multiples of `π`. -/
theorem sin_dist_eq_zero_of_besselStar_eq_zero (hn : 1 ≤ n) {Λ : Set (Rn n)} (hΛ : Λ.Infinite)
    (h : Λ.Pairwise fun a b ↦ besselStar (n / 2) ‖a - b‖ = 0) {a b : Rn n} (ha : a ∈ Λ)
    (hb : b ∈ Λ) : Real.sin ‖a - b‖ = 0 := by
  sorry

/-- **Theorem D** for the function `J*_{n/2}`. -/
theorem finite_of_besselStar_eq_zero (hn : 2 ≤ n) {Λ : Set (Rn n)}
    (h : Λ.Pairwise fun a b ↦ besselStar (n / 2) ‖a - b‖ = 0) : Λ.Finite := by
  sorry

end PolyInterp
