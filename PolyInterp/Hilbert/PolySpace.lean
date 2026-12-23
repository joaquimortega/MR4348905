/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Hilbert.Kernel
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# The spaces of polynomials

Elementary facts on the spaces `P_k` of polynomials on `ℝⁿ`, their dimension, and the measures for
which `P_k` is a Hilbert space with a reproducing kernel. Adapted from
`RealSampling/Algebra/PolySpace.lean` of the project MR3805019. See `blueprint/A_hilbert.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ}

/-- The value of the function defined by a polynomial. -/
theorem polyFun_apply (p : MvPolynomial (Fin n) ℝ) (x : Rn n) :
    polyFun n p x = MvPolynomial.eval (fun i ↦ x i) p := rfl

/-- The functions of `P_k` are those defined by the polynomials of degree at most `k`. -/
theorem mem_polySpace_iff {k : ℕ} {f : Rn n → ℝ} :
    f ∈ polySpace n k ↔ ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k ∧ polyFun n p = f := by
  sorry

/-- `P_k` is finite-dimensional. -/
instance finiteDimensional_polySpace (k : ℕ) : FiniteDimensional ℝ (polySpace n k) := by
  sorry

/-- The spaces `P_k` increase with `k`. -/
theorem polySpace_mono : Monotone (polySpace n) := by
  sorry

/-- The constants belong to every `P_k`. -/
theorem const_mem_polySpace (c : ℝ) (k : ℕ) : (fun _ : Rn n ↦ c) ∈ polySpace n k := by
  sorry

/-- The product of functions of `P_j` and `P_k` belongs to `P_{j+k}`. -/
theorem mul_mem_polySpace {j k : ℕ} {f g : Rn n → ℝ} (hf : f ∈ polySpace n j)
    (hg : g ∈ polySpace n k) : (fun x ↦ f x * g x) ∈ polySpace n (j + k) := by
  sorry

/-- The coordinate functions belong to `P_1`. -/
theorem coord_mem_polySpace (i : Fin n) : (fun x : Rn n ↦ x i) ∈ polySpace n 1 := by
  sorry

/-- The linear functions belong to `P_1`. -/
theorem inner_mem_polySpace (v : Rn n) : (fun x : Rn n ↦ ⟪v, x⟫) ∈ polySpace n 1 := by
  sorry

/-- The function `|x|²` belongs to `P_2`. -/
theorem norm_sq_mem_polySpace : (fun x : Rn n ↦ ‖x‖ ^ 2) ∈ polySpace n 2 := by
  sorry

/-- The composition of a function of `P_k` with an affine map belongs to `P_k`. -/
theorem comp_affine_mem_polySpace {m k : ℕ} {f : Rn n → ℝ} (hf : f ∈ polySpace n k)
    (L : Rn m →L[ℝ] Rn n) (c : Rn n) : (fun x ↦ f (L x + c)) ∈ polySpace m k := by
  sorry

/-- The composition of a polynomial in one variable of degree at most `k` with a function of `P_d`
belongs to `P_{dk}`. -/
theorem polynomial_comp_mem_polySpace {k d : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ k)
    {f : Rn n → ℝ} (hf : f ∈ polySpace n d) : (fun x ↦ q.eval (f x)) ∈ polySpace n (d * k) := by
  sorry

/-- The functions of `P_k` are smooth. -/
theorem contDiff_of_mem_polySpace {k : ℕ} {f : Rn n → ℝ} (hf : f ∈ polySpace n k) :
    ContDiff ℝ ∞ f := by
  sorry

/-- The functions of `P_k` are continuous. -/
theorem continuous_of_mem_polySpace {k : ℕ} {f : Rn n → ℝ} (hf : f ∈ polySpace n k) :
    Continuous f :=
  (contDiff_of_mem_polySpace hf).continuous

/-- The dimension of `P_k`. -/
theorem dimPoly_eq (n k : ℕ) : dimPoly n k = (k + n).choose n := by
  sorry

/-- The dimension of `P_k` is positive. -/
theorem dimPoly_pos (n k : ℕ) : 0 < dimPoly n k := by
  sorry

/-- The dimension of `P_k` is comparable to `kⁿ`. -/
theorem exists_dimPoly_bounds (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      C⁻¹ * (k : ℝ) ^ n ≤ dimPoly n k ∧ (dimPoly n k : ℝ) ≤ C * (k : ℝ) ^ n := by
  sorry

/-- The increments of the dimension are smaller by a factor `n / (j + 1)`. -/
theorem dimPoly_succ_sub (n j : ℕ) :
    (dimPoly n (j + 1) : ℝ) - dimPoly n j ≤ n * (dimPoly n (j + 1) / (j + 1)) := by
  sorry

/-- The quotient of two consecutive dimensions tends to one; more generally
`dim P_{j k} / dim P_k → c ^ n` when `j k / k → c`. -/
theorem tendsto_dimPoly_div {j : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hj : Tendsto (fun k ↦ (j k : ℝ) / k) atTop (𝓝 c)) :
    Tendsto (fun k ↦ (dimPoly n (j k) : ℝ) / dimPoly n k) atTop (𝓝 (c ^ n)) := by
  sorry

/-- The measures of the paper: finite, with compact support, and not supported in the zero set of a
polynomial. -/
structure IsAdmissible (μ : Measure (Rn n)) : Prop where
  isFiniteMeasure : IsFiniteMeasure μ
  exists_isCompact : ∃ S : Set (Rn n), IsCompact S ∧ μ Sᶜ = 0
  eq_zero : ∀ p : MvPolynomial (Fin n) ℝ, polyFun n p =ᵐ[μ] 0 → polyFun n p = 0

/-- For an admissible measure the spaces `P_k` are subspaces of `L²(μ)`. -/
theorem IsAdmissible.isL2Space {μ : Measure (Rn n)} (hμ : IsAdmissible μ) (k : ℕ) :
    IsL2Space (polySpace n k) μ := by
  sorry

/-- A continuous function is integrable for an admissible measure. -/
theorem IsAdmissible.integrable {μ : Measure (Rn n)} (hμ : IsAdmissible μ) {f : Rn n → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  sorry

/-- A measure with compact support which is not zero on a nonempty open set, and dominates
Lebesgue measure there up to null sets, is admissible. -/
theorem isAdmissible_of_absolutelyContinuous {μ : Measure (Rn n)} [IsFiniteMeasure μ]
    {S U : Set (Rn n)} (hS : IsCompact S) (hS0 : μ Sᶜ = 0) (hU : IsOpen U) (hU0 : U.Nonempty)
    (h : volume.restrict U ≪ μ) : IsAdmissible μ := by
  sorry

/-- The reproducing kernels of the spaces `P_k` exist and are unique: the hypothesis `IsPolyKernel`
of the theorems fixes the notation. -/
theorem IsAdmissible.exists_isPolyKernel {μ : Measure (Rn n)} (hμ : IsAdmissible μ) :
    ∃! K : ℕ → Rn n → Rn n → ℝ, IsPolyKernel μ K := by
  sorry

/-- The values of the kernels on the diagonal are positive. -/
theorem IsPolyKernel.diag_pos {μ : Measure (Rn n)} (hμ : IsAdmissible μ)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel μ K) (k : ℕ) (x : Rn n) : 0 < K k x x := by
  sorry

/-- The values of the kernels on the diagonal increase with the degree. -/
theorem IsPolyKernel.diag_mono {μ : Measure (Rn n)} (hμ : IsAdmissible μ)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel μ K) (x : Rn n) : Monotone fun k ↦ K k x x := by
  sorry

end PolyInterp
