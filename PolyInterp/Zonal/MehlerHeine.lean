/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Zonal.Localized
public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic

/-!
# The partial sums and their limit

The sums `S_k = ∑_{j ≤ k} m_j R_j` are multiples of the Jacobi polynomials `P_k^{(α+1, α)}`. They
satisfy a formula of Mehler and Heine: `S_k(cos (z / k)) / S_k(1)` tends to
`J*_{α+1}(z) / J*_{α+1}(0)`. This is the one-variable part of the limit of Kroó and Lubinsky used in
the proof of Theorem 2. See `blueprint/B_zonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

open Polynomial

variable {α : ℝ}

/-- `S_k(1) > 0`. -/
theorem eval_one_zonalSum_one_pos (hα : -1 / 2 ≤ α) (k : ℕ) :
    0 < (zonalSum α (fun _ ↦ 1) k).eval 1 := by
  sorry

/-- `|S_k| ≤ S_k(1)` on `[-1, 1]`. -/
theorem abs_eval_zonalSum_one_le (hα : -1 / 2 ≤ α) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(zonalSum α (fun _ ↦ 1) k).eval t| ≤ (zonalSum α (fun _ ↦ 1) k).eval 1 := by
  sorry

/-- Away from `t = 1` the partial sums are smaller than at `1` by a factor `1 / k`. -/
theorem exists_one_sub_mul_abs_eval_zonalSum_one_le (hα : -1 / 2 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      (1 - t) * |(zonalSum α (fun _ ↦ 1) k).eval t| ≤
        C / k * (zonalSum α (fun _ ↦ 1) k).eval 1 := by
  sorry

/-- The value at `1` for the parameter `n / 2 - 1` of the sphere of `ℝⁿ⁺¹`. -/
theorem eval_one_zonalSum_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (zonalSum ((n : ℝ) / 2 - 1) (fun _ ↦ 1) k).eval 1 =
      ((k + n).choose n : ℝ) + if k = 0 then 0 else ((k - 1 + n).choose n : ℝ) := by
  sorry

/-- The Bessel function `J_ν` on the positive axis is `r^ν J*_ν(r)`. -/
theorem besselJ_eq_rpow_mul_besselStar (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    Complex.besselJ ν r = ((r ^ ν * besselStar ν r : ℝ) : ℂ) := by
  sorry

/-- The power series of `J*_ν`. -/
theorem hasSum_besselStar {ν : ℝ} (hν : 0 ≤ ν) (r : ℝ) :
    HasSum (fun j : ℕ ↦ (-1) ^ j * (r / 2) ^ (2 * j) /
      (2 ^ ν * (j.factorial * Real.Gamma (j + ν + 1)))) (besselStar ν r) := by
  sorry

/-- `J*_ν(0) > 0`. -/
theorem besselStar_zero_pos {ν : ℝ} (hν : 0 ≤ ν) : 0 < besselStar ν 0 := by
  sorry

/-- `J*_ν` is continuous. -/
theorem continuous_besselStar {ν : ℝ} (hν : 0 ≤ ν) : Continuous (besselStar ν) := by
  sorry

/-- **The formula of Mehler and Heine** for the partial sums, along any filter. -/
theorem tendsto_eval_zonalSum_one (hα : -1 / 2 ≤ α) {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) {t : ι → ℝ} {z : ℝ}
    (ht : Tendsto (fun i ↦ 2 * (κ i : ℝ) ^ 2 * (1 - t i)) l (𝓝 (z ^ 2))) :
    Tendsto (fun i ↦ (zonalSum α (fun _ ↦ 1) (κ i)).eval (t i) /
        (zonalSum α (fun _ ↦ 1) (κ i)).eval 1) l
      (𝓝 (besselStar (α + 1) z / besselStar (α + 1) 0)) := by
  sorry

end PolyInterp
