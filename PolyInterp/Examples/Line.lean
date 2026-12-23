/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Kernel

/-!
# Orthogonal bases of reproducing kernels in dimension one

In dimension one the reproducing kernels of `P_k` at the zeros of the Gegenbauer polynomial of
degree `k + 1` are an orthogonal basis (Section 3.4 of the paper). See `blueprint/I_examples.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

open Polynomial

/-- **The example of Section 3.4**: the zeros of the Gegenbauer polynomial of degree `k + 1`. -/
theorem isOrthogonalKernelBasis_line {a : ℝ} (ha : 0 ≤ a) {K : ℕ → Rn 1 → Rn 1 → ℝ}
    (hK : IsPolyKernel (ballMeasure 1 a) K) (k : ℕ) :
    IsOrthogonalKernelBasis k (ballMeasure 1 a) (K k)
      {x | (jacobi (a - 1 / 2) (a - 1 / 2) (k + 1)).eval (x 0) = 0} := by
  sorry

end PolyInterp
