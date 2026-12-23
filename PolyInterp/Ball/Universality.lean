/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Asymptotics

/-!
# The limit of the kernels at the centre of the ball

The result of Kroó and Lubinsky used in the proof of Theorem 2: at the scale `1 / k` the kernels
`K_k(μ_a; ·, ·) / K_k(μ_a; 0, 0)` tend to `J*_{n/2}(|u - v|) / J*_{n/2}(0)`. For `a = 0` it is the
formula of Mehler and Heine; the general case follows from an inequality of Lubinsky. See
`blueprint/H_orthogonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ}

/-- **Lubinsky's inequality.** If `μ ≤ ν` then
`(K_μ(x, y) - K_ν(x, y))² ≤ K_μ(x, x) (K_μ(y, y) - K_ν(y, y))`. -/
theorem IsKernel.sq_sub_le {V : Submodule ℝ (Rn n → ℝ)} {μ ν : Measure (Rn n)} (hμν : μ ≤ ν)
    (hV : IsL2Space V ν) {K L : Rn n → Rn n → ℝ} (hK : IsKernel V μ K) (hL : IsKernel V ν L)
    (x y : Rn n) : (K x y - L x y) ^ 2 ≤ K x x * (K y y - L y y) := by
  sorry

/-- **Theorem of Kroó and Lubinsky** for the measures `μ_a`, at the centre of the ball. -/
theorem tendsto_kernel_div (hn : 1 ≤ n) (ha : 0 ≤ a) {K : ℕ → Rn n → Rn n → ℝ}
    (hK : IsPolyKernel (ballMeasure n a) K) {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) {x y : ι → Rn n} {u v : Rn n}
    (hx : Tendsto (fun i ↦ (κ i : ℝ) • x i) l (𝓝 u))
    (hy : Tendsto (fun i ↦ (κ i : ℝ) • y i) l (𝓝 v)) :
    Tendsto (fun i ↦ K (κ i) (x i) (y i) / K (κ i) 0 0) l
      (𝓝 (besselStar (n / 2) ‖u - v‖ / besselStar (n / 2) 0)) := by
  sorry

end PolyInterp
