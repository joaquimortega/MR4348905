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
`RealSampling/Algebra/PolySpace.lean` and `dimPoly_univ` of `RealSampling/Convex/Domain.lean` in the
project MR3805019. See `blueprint/A_hilbert.md`.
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
  simp [polySpace, Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]

/-- `P_k` is finite-dimensional. -/
instance finiteDimensional_polySpace (k : ℕ) : FiniteDimensional ℝ (polySpace n k) := by
  unfold polySpace
  infer_instance

/-- The spaces `P_k` increase with `k`. -/
theorem polySpace_mono : Monotone (polySpace n) := by
  intro j k hjk f hf
  obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
  exact mem_polySpace_iff.2 ⟨p, hp.trans hjk, rfl⟩

/-- The constants belong to every `P_k`. -/
theorem const_mem_polySpace (c : ℝ) (k : ℕ) : (fun _ : Rn n ↦ c) ∈ polySpace n k := by
  refine mem_polySpace_iff.2 ⟨MvPolynomial.C c, by simp, ?_⟩
  ext x; simp [polyFun_apply]

/-- The product of functions of `P_j` and `P_k` belongs to `P_{j+k}`. -/
theorem mul_mem_polySpace {j k : ℕ} {f g : Rn n → ℝ} (hf : f ∈ polySpace n j)
    (hg : g ∈ polySpace n k) : (fun x ↦ f x * g x) ∈ polySpace n (j + k) := by
  obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
  obtain ⟨q, hq, rfl⟩ := mem_polySpace_iff.1 hg
  refine mem_polySpace_iff.2
    ⟨p * q, (MvPolynomial.totalDegree_mul p q).trans (add_le_add hp hq), ?_⟩
  ext x; simp [polyFun_apply]

/-- A product of polynomials of degree at most `d`. -/
theorem prod_mem_polySpace {ι : Type*} (s : Finset ι) (f : ι → Rn n → ℝ) (d : ℕ)
    (h : ∀ i ∈ s, f i ∈ polySpace n d) :
    (fun y ↦ ∏ i ∈ s, f i y) ∈ polySpace n (s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_mem_polySpace (n := n) 1 0
  | insert a s ha ih =>
    have := mul_mem_polySpace (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    rwa [add_mul, one_mul, add_comm]

/-- The coordinate functions belong to `P_1`. -/
theorem coord_mem_polySpace (i : Fin n) : (fun x : Rn n ↦ x i) ∈ polySpace n 1 := by
  refine mem_polySpace_iff.2 ⟨MvPolynomial.X i, (MvPolynomial.totalDegree_X i).le, ?_⟩
  ext x; simp [polyFun_apply]

/-- The linear functions belong to `P_1`. -/
theorem inner_mem_polySpace (v : Rn n) : (fun x : Rn n ↦ ⟪v, x⟫) ∈ polySpace n 1 := by
  have h : (fun x : Rn n ↦ ⟪v, x⟫) = ∑ i, v i • fun x : Rn n ↦ x i := by
    funext x
    simp [PiLp.inner_apply, mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (coord_mem_polySpace i)

/-- The function `|x|²` belongs to `P_2`. -/
theorem norm_sq_mem_polySpace : (fun x : Rn n ↦ ‖x‖ ^ 2) ∈ polySpace n 2 := by
  have h : (fun x : Rn n ↦ ‖x‖ ^ 2) = ∑ i, fun x : Rn n ↦ x i * x i := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [sq, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ ↦
    mul_mem_polySpace (coord_mem_polySpace i) (coord_mem_polySpace i)

/-- The composition of a function of `P_k` with an affine map belongs to `P_k`. -/
theorem comp_affine_mem_polySpace {m k : ℕ} {f : Rn n → ℝ} (hf : f ∈ polySpace n k)
    (L : Rn m →L[ℝ] Rn n) (c : Rn n) : (fun x ↦ f (L x + c)) ∈ polySpace m k := by
  obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
  let q : Fin n → MvPolynomial (Fin m) ℝ := fun i ↦ MvPolynomial.C (c i) +
    ∑ j, MvPolynomial.C (L (EuclideanSpace.single j 1) i) * MvPolynomial.X j
  have hq : ∀ i, (q i).totalDegree ≤ 1 := fun i ↦ by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have heval : ∀ (x : Rn m) (i : Fin n),
      MvPolynomial.eval (fun j ↦ x j) (q i) = (L x + c) i := fun x i ↦ by
    have hx : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x).symm
    conv_rhs => rw [hx]
    simp [q, map_sum, mul_comm, add_comm]
  have hcomp : ∀ (x : Rn m) (r : MvPolynomial (Fin n) ℝ),
      MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.aeval q r) =
        MvPolynomial.eval (fun i ↦ (L x + c) i) r := fun x r ↦ by
    induction r using MvPolynomial.induction_on with
    | C a => simp
    | add r s hr hs => simp only [map_add, hr, hs]
    | mul_X r i hr => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hr, heval]
  refine mem_polySpace_iff.2 ⟨MvPolynomial.aeval q p, ?_, funext fun x ↦ hcomp x p⟩
  refine (MvPolynomial.totalDegree_aeval_le p fun i _ ↦ hq i).trans ?_
  rwa [mul_one]

/-- The composition of a polynomial in one variable of degree at most `k` with a function of `P_d`
belongs to `P_{dk}`. -/
theorem polynomial_comp_mem_polySpace {k d : ℕ} {q : Polynomial ℝ} (hq : q.natDegree ≤ k)
    {f : Rn n → ℝ} (hf : f ∈ polySpace n d) : (fun x ↦ q.eval (f x)) ∈ polySpace n (d * k) := by
  have hpow : ∀ i : ℕ, (fun x ↦ f x ^ i) ∈ polySpace n (d * i) := by
    intro i
    induction i with
    | zero => simpa using const_mem_polySpace (n := n) 1 0
    | succ i ih =>
      simp only [pow_succ, Nat.mul_succ]
      exact mul_mem_polySpace ih hf
  have h : (fun x ↦ q.eval (f x)) =
      ∑ i ∈ Finset.range (k + 1), q.coeff i • fun x ↦ f x ^ i := by
    funext x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
    simp
  rw [h]
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
  exact polySpace_mono (Nat.mul_le_mul_left d (Finset.mem_range_succ_iff.1 hi)) (hpow i)

/-- The functions of `P_k` are smooth. -/
theorem contDiff_of_mem_polySpace {k : ℕ} {f : Rn n → ℝ} (hf : f ∈ polySpace n k) :
    ContDiff ℝ ∞ f := by
  obtain ⟨p, -, rfl⟩ := mem_polySpace_iff.1 hf
  clear hf
  change ContDiff ℝ ∞ fun x : Rn n ↦ MvPolynomial.eval (fun i ↦ x i) p
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_piLp_apply 2)

/-- The functions of `P_k` are continuous. -/
theorem continuous_of_mem_polySpace {k : ℕ} {f : Rn n → ℝ} (hf : f ∈ polySpace n k) :
    Continuous f :=
  (contDiff_of_mem_polySpace hf).continuous

/-- The dimension of `P_k`. -/
theorem dimPoly_eq (n k : ℕ) : dimPoly n k = (k + n).choose n := by
  have hinj : Function.Injective (polyFun n) := by
    intro p q h
    refine MvPolynomial.funext fun y ↦ ?_
    simpa [polyFun_apply] using congrFun h (WithLp.toLp 2 y)
  refine (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm.trans ?_
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]

/-- The dimension of `P_k` is positive. -/
theorem dimPoly_pos (n k : ℕ) : 0 < dimPoly n k := by
  rw [dimPoly_eq]
  exact Nat.choose_pos (Nat.le_add_left _ _)

/-- The dimension of `P_k` is comparable to `kⁿ`. -/
theorem exists_dimPoly_bounds (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      C⁻¹ * (k : ℝ) ^ n ≤ dimPoly n k ∧ (dimPoly n k : ℝ) ≤ C * (k : ℝ) ^ n := by
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.2 n.factorial_pos
  refine ⟨n.factorial + 2 ^ n, by positivity, fun k hk ↦ ?_⟩
  rw [dimPoly_eq]
  constructor
  · have h : (k : ℝ) ^ n ≤ n.factorial * ((k + n).choose n : ℝ) := by
      have h := Nat.pow_le_choose (α := ℝ) n (k + n)
      rw [show k + n + 1 - n = k + 1 by omega, div_le_iff₀' hf] at h
      refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n) h
      exact_mod_cast Nat.le_succ k
    rw [inv_mul_le_iff₀ (by positivity)]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact le_add_of_nonneg_right (by positivity)
  · have h : ((k + n).choose n : ℝ) ≤ ((k : ℝ) + 1) ^ n := by
      exact_mod_cast Nat.choose_add_le_add_one_pow k n
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : ((k + n).choose n : ℝ) ≤ 2 ^ n * (k : ℝ) ^ n := by
      rw [← mul_pow]
      exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith) n)
    exact h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hf.le) (by positivity))

/-- The increments of the dimension are smaller by a factor `n / (j + 1)`. -/
theorem dimPoly_succ_sub (n j : ℕ) :
    (dimPoly n (j + 1) : ℝ) - dimPoly n j ≤ n * (dimPoly n (j + 1) / (j + 1)) := by
  rw [dimPoly_eq, dimPoly_eq, show j + 1 + n = j + n + 1 by omega]
  have h := Nat.choose_mul_succ_eq (j + n) n
  rw [show j + n + 1 - n = j + 1 by omega] at h
  have hle : (j + n).choose n ≤ (j + n + 1).choose n := Nat.choose_le_succ _ _
  have h' : ((j + n).choose n : ℝ) * (j + n + 1) = (j + n + 1).choose n * (j + 1) := by
    exact_mod_cast h
  have hle' : ((j + n).choose n : ℝ) ≤ (j + n + 1).choose n := by exact_mod_cast hle
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg (α := ℝ) n)]

/-- The quotient of two consecutive dimensions tends to one; more generally
`dim P_{j k} / dim P_k → c ^ n` when `j k / k → c`. -/
theorem tendsto_dimPoly_div {j : ℕ → ℕ} {c : ℝ}
    (hj : Tendsto (fun k ↦ (j k : ℝ) / k) atTop (𝓝 c)) :
    Tendsto (fun k ↦ (dimPoly n (j k) : ℝ) / dimPoly n k) atTop (𝓝 (c ^ n)) := by
  have hprod : ∀ m : ℕ, (n.factorial : ℝ) * dimPoly n m =
      ∏ i ∈ Finset.range n, ((m : ℝ) + 1 + i) := fun m ↦ by
    have h := Nat.ascFactorial_eq_factorial_mul_choose m n
    rw [Nat.ascFactorial_eq_prod_range] at h
    rw [dimPoly_eq]
    exact_mod_cast h.symm
  have hfac : ∀ i : ℕ, Tendsto (fun k : ℕ ↦ ((j k : ℝ) + 1 + i) / ((k : ℝ) + 1 + i))
      atTop (𝓝 c) := fun i ↦ by
    have h0 := tendsto_const_div_atTop_nhds_zero_nat (1 + (i : ℝ))
    have h := (hj.add h0).div (h0.const_add 1) (by norm_num)
    rw [add_zero, add_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [Pi.div_apply]
    field_simp
    ring
  have h := tendsto_finsetProd (Finset.range n) fun i _ ↦ hfac i
  rw [Finset.prod_const, Finset.card_range] at h
  refine h.congr fun k ↦ ?_
  rw [Finset.prod_div_distrib, ← hprod, ← hprod,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- The measures of the paper: finite, with compact support, and not supported in the zero set of a
polynomial. -/
structure IsAdmissible (μ : Measure (Rn n)) : Prop where
  isFiniteMeasure : IsFiniteMeasure μ
  exists_isCompact : ∃ S : Set (Rn n), IsCompact S ∧ μ Sᶜ = 0
  eq_zero : ∀ p : MvPolynomial (Fin n) ℝ, polyFun n p =ᵐ[μ] 0 → polyFun n p = 0

/-- For an admissible measure the spaces `P_k` are subspaces of `L²(μ)`. -/
theorem IsAdmissible.isL2Space {μ : Measure (Rn n)} (hμ : IsAdmissible μ) (k : ℕ) :
    IsL2Space (polySpace n k) μ := by
  have := hμ.isFiniteMeasure
  obtain ⟨S, hS, hS0⟩ := hμ.exists_isCompact
  refine ⟨inferInstance, fun f hf ↦
    memLp_of_continuous_of_compl hS hS0 (continuous_of_mem_polySpace hf) 2, fun f hf h ↦ ?_⟩
  obtain ⟨p, -, rfl⟩ := mem_polySpace_iff.1 hf
  exact hμ.eq_zero p h

/-- A continuous function is integrable for an admissible measure. -/
theorem IsAdmissible.integrable {μ : Measure (Rn n)} (hμ : IsAdmissible μ) {f : Rn n → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  have := hμ.isFiniteMeasure
  obtain ⟨S, hS, hS0⟩ := hμ.exists_isCompact
  exact integrable_of_continuous_of_compl hS hS0 hf

/-- The points of an admissible measure are bounded: `|x| ≤ R` almost everywhere. -/
theorem IsAdmissible.exists_ae_norm_le {μ : Measure (Rn n)} (hμ : IsAdmissible μ) :
    ∃ R : ℝ, ∀ᵐ x ∂μ, ‖x‖ ≤ R := by
  obtain ⟨S, hS, hS0⟩ := hμ.exists_isCompact
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn (f := fun x : Rn n ↦ x) continuousOn_id
  refine ⟨R, ?_⟩
  filter_upwards [mem_ae_iff.2 hS0] with x hx
  exact hR x hx

/-- A measure with compact support which is not zero on a nonempty open set, and dominates
Lebesgue measure there up to null sets, is admissible. -/
theorem isAdmissible_of_absolutelyContinuous {μ : Measure (Rn n)} [IsFiniteMeasure μ]
    {S U : Set (Rn n)} (hS : IsCompact S) (hS0 : μ Sᶜ = 0) (hU : IsOpen U) (hU0 : U.Nonempty)
    (h : volume.restrict U ≪ μ) : IsAdmissible μ := by
  refine ⟨inferInstance, ⟨S, hS, hS0⟩, fun p hp ↦ ?_⟩
  have hc : Continuous (polyFun n p) := continuous_of_mem_polySpace
    (mem_polySpace_iff.2 ⟨p, le_rfl, rfl⟩)
  have hEq : EqOn (polyFun n p) 0 U :=
    Measure.eqOn_open_of_ae_eq (h.ae_le hp) hU hc.continuousOn continuousOn_const
  have hV : IsOpen ((WithLp.toLp 2 : (Fin n → ℝ) → Rn n) ⁻¹' U) :=
    hU.preimage (PiLp.continuous_toLp 2 _)
  obtain ⟨x, hx⟩ := hU0
  obtain ⟨u, hu, husub⟩ := isOpen_pi_iff'.1 hV (WithLp.ofLp x) (by simpa using hx)
  have hp0 : p = 0 := by
    refine MvPolynomial.funext_set u (fun i ↦ infinite_of_mem_nhds (WithLp.ofLp x i)
      ((hu i).1.mem_nhds (hu i).2)) fun y hy ↦ ?_
    simpa [polyFun_apply] using hEq (husub hy)
  rw [hp0, map_zero]

/-- The reproducing kernels of the spaces `P_k` exist and are unique: the hypothesis `IsPolyKernel`
of the theorems fixes the notation. -/
theorem IsAdmissible.exists_isPolyKernel {μ : Measure (Rn n)} (hμ : IsAdmissible μ) :
    ∃! K : ℕ → Rn n → Rn n → ℝ, IsPolyKernel μ K := by
  choose K hK using fun k ↦ exists_isKernel (hμ.isL2Space k)
  exact ⟨K, hK, fun K' hK' ↦ funext fun k ↦ (hK' k).unique (hμ.isL2Space k) (hK k)⟩

/-- The values of the kernels on the diagonal are positive. -/
theorem IsPolyKernel.diag_pos {μ : Measure (Rn n)} (hμ : IsAdmissible μ)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel μ K) (k : ℕ) (x : Rn n) : 0 < K k x x := by
  exact (hK k).diag_pos (hμ.isL2Space k) (const_mem_polySpace 1 k) (x := x) one_ne_zero

/-- The values of the kernels on the diagonal increase with the degree. -/
theorem IsPolyKernel.diag_mono {μ : Measure (Rn n)} (hμ : IsAdmissible μ)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel μ K) (x : Rn n) : Monotone fun k ↦ K k x x := by
  intro j k hjk
  have h := (hK j).diag_le_mul (hμ.isL2Space k) (hK k) (polySpace_mono hjk) zero_le_one
    (fun f _ ↦ (one_mul _).ge) x
  rwa [one_mul] at h

end PolyInterp
