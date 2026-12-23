/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Kernel
import PolyInterp.Ball.Average
import TauCeti.Analysis.SpecialFunctions.Jacobi.Zeros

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

/-- The integral with respect to `μ_a` in dimension one is the integral with respect to the Jacobi
measure with parameters `a - 1 / 2`. -/
private lemma integral_ballMeasure_line (a : ℝ) (g : ℝ → ℝ) :
    ∫ x : Rn 1, g (x 0) ∂ballMeasure 1 a = ∫ t, g t ∂jacobiMeasure (a - 1 / 2) (a - 1 / 2) := by
  set e : Rn 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hex : ∀ x : Rn 1, e x = x 0 := fun x ↦ rfl
  have hnorm : ∀ x : Rn 1, ‖x‖ ^ 2 = (x 0) ^ 2 := fun x ↦ by
    simp [EuclideanSpace.norm_sq_eq]
  have hball : closedBall (0 : Rn 1) 1 = e ⁻¹' Icc (-1) 1 := by
    ext x
    rw [mem_closedBall_zero_iff, mem_preimage, hex, mem_Icc, ← abs_le,
      ← sq_le_one_iff_abs_le_one, ← hnorm, sq_le_one_iff₀ (norm_nonneg x)]
  have h1 : ∫ x : Rn 1, g (x 0) ∂ballMeasure 1 a =
      ∫ t in Icc (-1 : ℝ) 1, (1 - t ^ 2) ^ (a - 1 / 2) * g t := by
    rw [integral_ballMeasure, hball]
    simp only [hnorm, ← hex]
    exact he.setIntegral_preimage_emb e.measurableEmbedding
      (fun t ↦ (1 - t ^ 2) ^ (a - 1 / 2) * g t) _
  rw [h1, integral_Icc_eq_integral_Ioo, jacobiMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h2 : 0 ≤ 1 - t := by linarith [ht.2]
  have h3 : 0 ≤ 1 + t := by linarith [ht.1]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg h2 _) (Real.rpow_nonneg h3 _)),
    ← Real.mul_rpow h2 h3]
  congr 2
  ring

/-- In one variable a polynomial of `P_k` is a polynomial in the coordinate of degree at most
`k`. -/
private lemma exists_eq_eval_of_mem_polySpace_one {k : ℕ} {f : Rn 1 → ℝ}
    (hf : f ∈ polySpace 1 k) : ∃ q : ℝ[X], q.natDegree ≤ k ∧ ∀ x : Rn 1, f x = q.eval (x 0) := by
  obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
  refine ⟨MvPolynomial.aeval (fun _ : Fin 1 ↦ (X : ℝ[X])) p, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
    rw [Fin.prod_univ_one, Polynomial.algebraMap_eq]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (le_trans ?_ hp))
    have h := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at h
  · rw [polyFun_apply, ← coe_evalRingHom, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
    have h1 : (evalRingHom (x 0)).comp (algebraMap ℝ ℝ[X]) = RingHom.id ℝ := by
      ext c
      simp
    have h2 : (evalRingHom (x 0) ∘ fun _ : Fin 1 ↦ (X : ℝ[X])) = fun i ↦ x i := by
      funext i
      simp [Subsingleton.elim i 0]
    rw [h1, h2, MvPolynomial.eval₂_id]

/-- A root `r` of the Jacobi polynomial `P` of degree `k + 1` gives a reproducing formula: the
quotient `P / (X - r)` reproduces the value at `r`, up to its integral, which is not zero. -/
private lemma integral_divByMonic_jacobi {α : ℝ} (hα : -1 < α) {k : ℕ} {r : ℝ}
    (hr : (jacobi α α (k + 1)).IsRoot r) {Q : ℝ[X]} (hQ : Q.natDegree ≤ k) :
    ∫ t, Q.eval t * (jacobi α α (k + 1) /ₘ (X - C r)).eval t ∂jacobiMeasure α α =
      Q.eval r * ∫ t, (jacobi α α (k + 1) /ₘ (X - C r)).eval t ∂jacobiMeasure α α := by
  have := isFiniteMeasure_jacobiMeasure hα hα
  set P := jacobi α α (k + 1)
  set q := P /ₘ (X - C r)
  have hq : (X - C r) * q = P := mul_divByMonic_eq_iff_isRoot.2 hr
  set g := (Q - C (Q.eval r)) /ₘ (X - C r) with hg
  have hQg : (X - C r) * g = Q - C (Q.eval r) :=
    mul_divByMonic_eq_iff_isRoot.2 (by simp)
  have hgdeg : g.degree < (k + 1 : ℕ) := by
    refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 ?_)
    rw [hg, natDegree_divByMonic _ (monic_X_sub_C r), natDegree_sub_C, natDegree_X_sub_C]
    omega
  have h0 := integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt hα hα hgdeg
  have hint : ∀ s : ℝ[X], Integrable (fun t ↦ s.eval t) (jacobiMeasure α α) := fun s ↦
    integrable_eval_jacobiMeasure hα hα s
  have e : ∀ t, Q.eval t * q.eval t = g.eval t * P.eval t + Q.eval r * q.eval t := fun t ↦ by
    have h1 := congrArg (fun s : ℝ[X] ↦ s.eval t) hq
    have h2 := congrArg (fun s : ℝ[X] ↦ s.eval t) hQg
    simp only [eval_mul, eval_sub, eval_X, eval_C] at h1 h2
    linear_combination (-q.eval t) * h2 + g.eval t * h1
  have hi : Integrable (fun t ↦ g.eval t * P.eval t) (jacobiMeasure α α) := by
    simpa only [eval_mul] using hint (g * P)
  rw [integral_congr_ae (Eventually.of_forall e), integral_add hi ((hint q).const_mul _), h0,
    integral_const_mul, zero_add]

/-- The reproducing kernel of `P_k` at a point `x` whose coordinate is a zero `r` of the Jacobi
polynomial `P` of degree `k + 1` is `P / (X - r)`, divided by its integral. -/
private lemma kernel_eq_of_isRoot {a : ℝ} (ha : 0 ≤ a) {k : ℕ} {K : Rn 1 → Rn 1 → ℝ}
    (hK : IsKernel (polySpace 1 k) (ballMeasure 1 a) K) {x : Rn 1}
    (hx : (jacobi (a - 1 / 2) (a - 1 / 2) (k + 1)).IsRoot (x 0))
    (hq : (fun y : Rn 1 ↦
      (jacobi (a - 1 / 2) (a - 1 / 2) (k + 1) /ₘ (X - C (x 0))).eval (y 0)) ∈ polySpace 1 k)
    (hI : ∫ t, (jacobi (a - 1 / 2) (a - 1 / 2) (k + 1) /ₘ (X - C (x 0))).eval t
      ∂jacobiMeasure (a - 1 / 2) (a - 1 / 2) ≠ 0) (y : Rn 1) :
    K x y = (jacobi (a - 1 / 2) (a - 1 / 2) (k + 1) /ₘ (X - C (x 0))).eval (y 0) /
      ∫ t, (jacobi (a - 1 / 2) (a - 1 / 2) (k + 1) /ₘ (X - C (x 0))).eval t
        ∂jacobiMeasure (a - 1 / 2) (a - 1 / 2) := by
  have hα : -1 < a - 1 / 2 := by linarith
  have hV := (isAdmissible_ballMeasure (n := 1) le_rfl ha).isL2Space k
  set q : ℝ[X] := jacobi (a - 1 / 2) (a - 1 / 2) (k + 1) /ₘ (X - C (x 0))
  set I : ℝ := ∫ t, q.eval t ∂jacobiMeasure (a - 1 / 2) (a - 1 / 2) with hIdef
  set h : Rn 1 → ℝ := fun y ↦ K x y - q.eval (y 0) / I with hh
  have hqm : (fun y : Rn 1 ↦ q.eval (y 0) / I) ∈ polySpace 1 k := by
    convert Submodule.smul_mem (polySpace 1 k) I⁻¹ hq using 1
    funext y
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hhm : h ∈ polySpace 1 k := Submodule.sub_mem _ (hK.mem x) hqm
  have horth : ∀ f ∈ polySpace 1 k, ∫ y, h y * f y ∂ballMeasure 1 a = 0 := by
    intro f hf
    obtain ⟨Q, hQ, hfQ⟩ := exists_eq_eval_of_mem_polySpace_one hf
    have h1 : ∫ y, q.eval (y 0) / I * f y ∂ballMeasure 1 a = f x := by
      simp only [hfQ, div_mul_eq_mul_div]
      rw [integral_div, integral_ballMeasure_line a fun t ↦ q.eval t * Q.eval t]
      simp only [mul_comm (q.eval _)]
      rw [integral_divByMonic_jacobi hα hx hQ, ← hIdef, mul_div_cancel_right₀ _ hI]
    simp only [hh, sub_mul]
    rw [integral_sub (hV.integrable_mul (hK.mem x) hf) (hV.integrable_mul hqm hf),
      hK.reproducing f hf x, h1, sub_self]
  have h0 : h = 0 := by
    by_contra hne
    have h1 := hV.integral_sq_pos hhm hne
    simp only [sq] at h1
    exact h1.ne' (horth h hhm)
  exact sub_eq_zero.1 (congrFun h0 y)

/-- **The example of Section 3.4**: the zeros of the Gegenbauer polynomial of degree `k + 1`. -/
theorem isOrthogonalKernelBasis_line {a : ℝ} (ha : 0 ≤ a) {K : ℕ → Rn 1 → Rn 1 → ℝ}
    (hK : IsPolyKernel (ballMeasure 1 a) K) (k : ℕ) :
    IsOrthogonalKernelBasis k (ballMeasure 1 a) (K k)
      {x | (jacobi (a - 1 / 2) (a - 1 / 2) (k + 1)).eval (x 0) = 0} := by
  set α := a - 1 / 2 with hαdef
  have hα : -1 < α := by linarith
  have hμ := isAdmissible_ballMeasure (n := 1) le_rfl ha
  have hV := hμ.isL2Space k
  set P := jacobi α α (k + 1) with hP
  obtain ⟨hnodup, hcard, -⟩ := roots_jacobi hα hα (k + 1)
  rw [← hP] at hnodup hcard
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hcard
  -- the kernel at a zero
  set q : ℝ → ℝ[X] := fun r ↦ P /ₘ (X - C r) with hq
  set I : ℝ → ℝ := fun r ↦ ∫ t, (q r).eval t ∂jacobiMeasure α α
  have hqdeg : ∀ r, (q r).natDegree ≤ k := fun r ↦ by
    have h1 : P.natDegree ≤ k + 1 := natDegree_jacobi_le _ _ _
    simp only [hq]
    rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]
    omega
  have hmem : ∀ s : ℝ[X], s.natDegree ≤ k → (fun x : Rn 1 ↦ s.eval (x 0)) ∈ polySpace 1 k :=
    fun s hs ↦ by
      simpa only [one_mul] using polynomial_comp_mem_polySpace hs (coord_mem_polySpace (n := 1) 0)
  have hpt : ∀ t : ℝ, ∃ x : Rn 1, x 0 = t := fun t ↦
    ⟨EuclideanSpace.single 0 t, by simp⟩
  have hqsq : ∀ r, P.IsRoot r → 0 < (q r).eval r * I r ∧
      0 < ∫ x : Rn 1, (q r).eval (x 0) ^ 2 ∂ballMeasure 1 a := by
    intro r hr
    have hne : (fun x : Rn 1 ↦ (q r).eval (x 0)) ≠ 0 := fun h ↦ by
      have h0 : q r = 0 := Polynomial.funext fun t ↦ by
        obtain ⟨x, rfl⟩ := hpt t
        simpa using congrFun h x
      have h1 : (X - C r) * q r = P := mul_divByMonic_eq_iff_isRoot.2 hr
      rw [h0, mul_zero] at h1
      exact hP0 h1.symm
    have h2 := hV.integral_sq_pos (hmem _ (hqdeg r)) hne
    refine ⟨?_, h2⟩
    rw [integral_ballMeasure_line a fun t ↦ (q r).eval t ^ 2] at h2
    simp only [sq] at h2
    rwa [integral_divByMonic_jacobi hα hr (hqdeg r)] at h2
  have hker : ∀ x : Rn 1, P.IsRoot (x 0) → ∀ y, K k x y = (q (x 0)).eval (y 0) / I (x 0) :=
    fun x hx ↦ kernel_eq_of_isRoot ha (hK k) hx (hmem _ (hqdeg (x 0)))
      (right_ne_zero_of_mul (hqsq _ hx).1.ne')
  have horth : ({x : Rn 1 | P.eval (x 0) = 0}).Pairwise fun b c ↦
      ∫ x, K k b x * K k c x ∂ballMeasure 1 a = 0 := by
    intro b hb c hc hbc
    rw [(hK k).reproducing _ ((hK k).mem c) b, hker c hc]
    have h1 : (X - C (c 0)) * q (c 0) = P := mul_divByMonic_eq_iff_isRoot.2 hc
    have h2 := congrArg (fun s : ℝ[X] ↦ s.eval (b 0)) h1
    have hne : b 0 - c 0 ≠ 0 := sub_ne_zero.2 fun h ↦ hbc <| by
      ext i
      rwa [Subsingleton.elim i 0]
    simp only [eval_mul, eval_sub, eval_X, eval_C] at h2
    rw [show P.eval (b 0) = 0 from hb, mul_eq_zero] at h2
    rw [h2.resolve_left hne, zero_div]
  refine ⟨horth, ?_⟩
  -- the kernels at the `k + 1` zeros are independent
  have hle : Submodule.span ℝ (K k '' {x : Rn 1 | P.eval (x 0) = 0}) ≤ polySpace 1 k :=
    Submodule.span_le.2 (image_subset_iff.2 fun x _ ↦ (hK k).mem x)
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have hz : ∀ r : P.roots.toFinset, ∃ x : Rn 1, x 0 = r ∧ P.IsRoot (x 0) := fun r ↦ by
    obtain ⟨x, hx⟩ := hpt r
    exact ⟨x, hx, hx ▸ isRoot_of_mem_roots (Multiset.mem_toFinset.1 r.property)⟩
  choose z hz0 hzroot using hz
  set v : P.roots.toFinset → Rn 1 → ℝ := fun r ↦ K k (z r) with hv
  have hdiag : ∀ r, v r (z r) ≠ 0 := fun r ↦ by
    simp only [hv]
    rw [hker _ (hzroot r)]
    have h := (hqsq _ (hzroot r)).1.ne'
    exact div_ne_zero (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_iff'.2 fun t c hc r hr ↦ ?_
    have h := congrFun hc (z r)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single_of_mem r hr fun s _ hsr ↦ ?_] at h
    · exact (mul_eq_zero.1 h).resolve_right (hdiag r)
    have hne : z s ≠ z r := fun h' ↦ hsr <| Subtype.ext <| by
      rw [← hz0 s, ← hz0 r, h']
    have h1 : ∫ x, K k (z s) x * K k (z r) x ∂ballMeasure 1 a = 0 :=
      horth (hzroot s) (hzroot r) hne
    rw [(hK k).reproducing _ ((hK k).mem (z r)) (z s)] at h1
    simp only [hv]
    rw [(hK k).symm hV, h1, mul_zero]
  have hsub : Submodule.span ℝ (range v) ≤
      Submodule.span ℝ (K k '' {x : Rn 1 | P.eval (x 0) = 0}) :=
    Submodule.span_mono (range_subset_iff.2 fun r ↦ mem_image_of_mem _ (hzroot r))
  have : FiniteDimensional ℝ (Submodule.span ℝ (K k '' {x : Rn 1 | P.eval (x 0) = 0})) :=
    Submodule.finiteDimensional_of_le hle
  refine le_trans ?_ (Submodule.finrank_mono hsub)
  rw [finrank_span_eq_card hli, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcard]
  change dimPoly 1 k ≤ k + 1
  rw [dimPoly_eq, Nat.choose_one_right]

end PolyInterp
