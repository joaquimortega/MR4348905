/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.ConvexBody
public import Pluripotential.Equilibrium
public import PolyInterp.Domain.Kernel
import PolyInterp.Domain.Geometry

/-!
# The theorem of Berman, Boucksom and Witt Nyström for convex domains

The general theorem of `Pluripotential.Equilibrium` applied to Lebesgue measure on a smooth bounded
convex domain of `ℝⁿ`, in terms of the definitions of the paper.

The envelope of the weight `0` is twice the extremal function of Siciak, so the equilibrium measure
of the paper satisfies `Pluripotential.IsMongeAmpereLimit`. The image of Lebesgue measure in `ℂⁿ`
is admissible and has the Bernstein–Markov property, as one sees on the real and imaginary parts of
the complex polynomials, and its Bergman function is the reproducing kernel of the paper on the
diagonal.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace PolyInterp

variable {n : ℕ}

/-- The envelope of the weight `0` is twice the extremal function of Siciak. -/
theorem polyEnvelope_eq_two_mul_siciak {L : Set (Rn n)} (hi : (interior L).Nonempty) (z : Cn n) :
    Pluripotential.polyEnvelope (toCn '' L) (fun _ ↦ 0) z = 2 * siciak L z := by
  have hgr : Pluripotential.HasGrowthBound (toCn '' L) (fun _ ↦ 0) :=
    Pluripotential.hasGrowthBound_of_interior hi
  obtain ⟨x₀, hx₀⟩ := hi.mono interior_subset
  have hbb : BddBelow ((fun _ : Cn n ↦ (0 : ℝ)) '' (toCn '' L)) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  set V := Pluripotential.polyEnvelope (toCn '' L) (fun _ ↦ 0) z with hV
  have hV0 : 0 ≤ V := Pluripotential.le_polyEnvelope hgr (fun _ _ ↦ le_rfl) z
  -- the elements of the set of `siciak` are at most `V / 2`
  have key : ∀ t ∈ {t | ∃ p : MvPolynomial (Fin n) ℂ, 1 ≤ p.totalDegree ∧
      (∀ x ∈ L, ‖MvPolynomial.eval (fun i ↦ toCn x i) p‖ ≤ 1) ∧
      t = Real.posLog ‖MvPolynomial.eval (fun i ↦ z i) p‖ / p.totalDegree}, t ≤ V / 2 := by
    rintro t ⟨p, hd, hp, rfl⟩
    have hc : Pluripotential.IsCompetitor (toCn '' L) (fun _ ↦ 0) p.totalDegree p := by
      refine ⟨hd, le_rfl, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [mul_zero, Real.exp_zero]
      exact pow_le_one₀ (norm_nonneg _) (hp x hx)
    have h1 := hc.sq_norm_le_exp hgr z
    have hd' : (0 : ℝ) < p.totalDegree := by exact_mod_cast hd
    rw [div_le_iff₀ hd', Real.posLog]
    refine max_le (by positivity) ?_
    rcases (norm_nonneg (MvPolynomial.eval (fun i ↦ z i) p)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact mul_nonneg (by linarith) hd'.le
    · have h2 := Real.log_le_log (pow_pos h0 2) h1
      rw [Real.log_exp, Real.log_pow] at h2
      rw [← hV] at h2
      push_cast at h2
      linarith
  have hS : siciak L z ≤ V / 2 := Real.sSup_le key (by positivity)
  have hS0 : 0 ≤ siciak L z := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨p, -, -, rfl⟩
    exact div_nonneg Real.posLog_nonneg (Nat.cast_nonneg _)
  refine le_antisymm (Pluripotential.polyEnvelope_le hbb fun m p hp ↦ ?_) (by linarith)
  rcases Nat.eq_zero_or_pos p.totalDegree with h0 | h0
  · have hpc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0
    have h1 := hp.sq_norm_le _ (mem_image_of_mem _ hx₀)
    rw [mul_zero, Real.exp_zero] at h1
    have h2 : ‖Pluripotential.polyEval p z‖ ^ 2 ≤ 1 := by
      rw [Pluripotential.polyEval, hpc, MvPolynomial.eval_C] at h1 ⊢; exact h1
    exact h2.trans (Real.one_le_exp (mul_nonneg m.cast_nonneg (by linarith)))
  · have h1 : Real.posLog ‖MvPolynomial.eval (fun i ↦ z i) p‖ / p.totalDegree ≤ siciak L z := by
      refine le_csSup ⟨V / 2, key⟩ ⟨p, h0, fun x hx ↦ ?_, rfl⟩
      have h1 := hp.sq_norm_le _ (mem_image_of_mem _ hx)
      rw [mul_zero, Real.exp_zero] at h1
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    have hd' : (0 : ℝ) < p.totalDegree := by exact_mod_cast h0
    rw [div_le_iff₀ hd'] at h1
    have hdm : (p.totalDegree : ℝ) ≤ m := by exact_mod_cast hp.totalDegree_le
    rcases (norm_nonneg (Pluripotential.polyEval p z)).eq_or_lt with h2 | h2
    · rw [← h2]; simpa using (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp (pow_pos h2 2), Real.log_pow]
      have h3 : Real.log ‖Pluripotential.polyEval p z‖ ≤ siciak L z * p.totalDegree :=
        (le_max_right _ _).trans h1
      push_cast
      nlinarith

/-- The polynomial whose coefficients are the images by `f` of those of `p`. Copied from
`MR3805019/RealSampling/Extremal/Proposition7.lean`. -/
private noncomputable def coeffPart (f : ℂ →+ ℝ) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (f (p.coeff d))

/-- The coefficients of `coeffPart f p` are the images of those of `p`. -/
private lemma coeff_coeffPart (f : ℂ →+ ℝ) (p : MvPolynomial (Fin n) ℂ) (d : Fin n →₀ ℕ) :
    (coeffPart f p).coeff d = f (p.coeff d) := by
  classical
  rw [coeffPart, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

/-- Applying `f` to the coefficients does not increase the degree. -/
private lemma totalDegree_coeffPart_le (f : ℂ →+ ℝ) (p : MvPolynomial (Fin n) ℂ) :
    (coeffPart f p).totalDegree ≤ p.totalDegree := by
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hd)

/-- A complex polynomial is its real part plus `i` times its imaginary part, coefficientwise. -/
private lemma eq_map_coeffPart (p : MvPolynomial (Fin n) ℂ) :
    p = MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.reAddGroupHom p) +
      MvPolynomial.C Complex.I *
        MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.imAddGroupHom p) := by
  ext d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, coeff_coeffPart, Complex.coe_algebraMap]
  rw [mul_comm]
  exact (Complex.re_add_im _).symm

/-- A real polynomial, seen as a complex one, at a real point. -/
private lemma polyEval_map_toCn (q : MvPolynomial (Fin n) ℝ) (x : Rn n) :
    Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) q) (toCn x) =
      (polyFun n q x : ℂ) := by
  rw [polyFun_apply]
  exact (MvPolynomial.map_eval (algebraMap ℝ ℂ) (fun i ↦ x i) q).symm

/-- At a real point, `|p|²` is the sum of the squares of the real and imaginary parts of `p`. -/
private lemma sq_norm_polyEval_toCn (p : MvPolynomial (Fin n) ℂ) (x : Rn n) :
    ‖Pluripotential.polyEval p (toCn x)‖ ^ 2 =
      polyFun n (coeffPart Complex.reAddGroupHom p) x ^ 2 +
        polyFun n (coeffPart Complex.imAddGroupHom p) x ^ 2 := by
  have h : Pluripotential.polyEval p (toCn x) =
      (polyFun n (coeffPart Complex.reAddGroupHom p) x : ℂ) +
        (polyFun n (coeffPart Complex.imAddGroupHom p) x : ℂ) * Complex.I := by
    rw [← polyEval_map_toCn, ← polyEval_map_toCn]
    conv_lhs => rw [eq_map_coeffPart p]
    simp only [Pluripotential.polyEval, map_add, map_mul, MvPolynomial.eval_C]
    rw [mul_comm Complex.I]
  rw [h, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The inclusion of `ℝⁿ` in `ℂⁿ` is measurable. -/
private lemma measurable_toCn : Measurable (toCn : Rn n → Cn n) :=
  Pluripotential.continuous_toCn.measurable

/-- The real and imaginary parts of a polynomial of degree at most `k` are in `polySpace n k`. -/
private lemma mem_polySpace_coeffPart {k : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ k)
    (f : ℂ →+ ℝ) : polyFun n (coeffPart f p) ∈ polySpace n k :=
  mem_polySpace_iff.2 ⟨_, (totalDegree_coeffPart_le f p).trans hp, rfl⟩

/-- `|p|²` is continuous on `ℂⁿ`. -/
private lemma continuous_sq_norm (p : MvPolynomial (Fin n) ℂ) :
    Continuous fun z : Cn n ↦ ‖Pluripotential.polyEval p z‖ ^ 2 :=
  (Pluripotential.continuous_polyEval p).norm.pow 2

/-- The density of the weight `0` is `|p|²`. -/
private lemma sq_norm_mul_exp_zero (p : MvPolynomial (Fin n) ℂ) (k : ℕ) (z : Cn n) :
    ‖Pluripotential.polyEval p z‖ ^ 2 * Real.exp (-(k * (0 : ℝ))) =
      ‖Pluripotential.polyEval p z‖ ^ 2 := by simp

/-- The integral of `|p|²` for the image of `μ` in `ℂⁿ`. -/
private lemma integral_sq_norm_map {μ : Measure (Rn n)} (hμ : IsAdmissible μ)
    (p : MvPolynomial (Fin n) ℂ) :
    ∫ z, ‖Pluripotential.polyEval p z‖ ^ 2 ∂μ.map toCn =
      (∫ x, polyFun n (coeffPart Complex.reAddGroupHom p) x ^ 2 ∂μ) +
        ∫ x, polyFun n (coeffPart Complex.imAddGroupHom p) x ^ 2 ∂μ := by
  have hL := hμ.isL2Space p.totalDegree
  rw [integral_map measurable_toCn.aemeasurable
    (continuous_sq_norm p).aestronglyMeasurable]
  simp only [sq_norm_polyEval_toCn]
  exact integral_add (hL.memLp _ (mem_polySpace_coeffPart le_rfl _)).integrable_sq
    (hL.memLp _ (mem_polySpace_coeffPart le_rfl _)).integrable_sq

/-- The image in `ℂⁿ` of an admissible measure is admissible for the weight `0`. -/
private lemma isAdmissible_map {μ : Measure (Rn n)} (hμ : IsAdmissible μ) (k : ℕ) :
    Pluripotential.IsAdmissible (μ.map toCn) (fun _ ↦ 0) k := by
  refine ⟨fun p _ ↦ ?_, fun p hp h0 ↦ ?_⟩
  · simp only [sq_norm_mul_exp_zero]
    have hL := hμ.isL2Space p.totalDegree
    rw [integrable_map_measure
      (continuous_sq_norm p).aestronglyMeasurable
      measurable_toCn.aemeasurable]
    refine ((hL.memLp _ (mem_polySpace_coeffPart le_rfl
      Complex.reAddGroupHom)).integrable_sq.add (hL.memLp _ (mem_polySpace_coeffPart le_rfl
      Complex.imAddGroupHom)).integrable_sq).congr (Eventually.of_forall fun x ↦ ?_)
    exact (sq_norm_polyEval_toCn p x).symm
  · simp only [sq_norm_mul_exp_zero]
    rw [integral_sq_norm_map hμ]
    have hL := hμ.isL2Space k
    have hinj : ∀ q : MvPolynomial (Fin n) ℝ, polyFun n q = 0 → q = 0 := fun q hq ↦
      MvPolynomial.funext fun y ↦ by
        simpa [polyFun_apply] using congrFun hq (WithLp.toLp 2 y)
    have hpos : ∀ f : ℂ →+ ℝ, coeffPart f p ≠ 0 →
        0 < ∫ x, polyFun n (coeffPart f p) x ^ 2 ∂μ := fun f hf ↦
      hL.integral_sq_pos (mem_polySpace_coeffPart hp f) fun h ↦ hf (hinj _ h)
    have h0' : coeffPart Complex.reAddGroupHom p ≠ 0 ∨ coeffPart Complex.imAddGroupHom p ≠ 0 := by
      by_contra! h
      refine h0 ?_
      rw [eq_map_coeffPart p, h.1, h.2]
      simp
    rcases h0' with h | h
    · exact add_pos_of_pos_of_nonneg (hpos _ h) (integral_nonneg fun _ ↦ sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) (hpos _ h)

/-- The reproducing kernel on the diagonal is the Bergman function of the image of the measure in
`ℂⁿ`. -/
theorem IsPolyKernel.diag_eq_bergmanFun {Ω : Set (Rn n)} (hΩ : IsSmoothConvexDomain Ω)
    {K : ℕ → Rn n → Rn n → ℝ} (hK : IsPolyKernel (volume.restrict Ω) K) {k : ℕ}
    {e : Pluripotential.Idx n k → MvPolynomial (Fin n) ℂ}
    (he : Pluripotential.IsPolyONB ((volume.restrict Ω).map toCn) (fun _ ↦ 0) k e) (x : Rn n) :
    K k x x = Pluripotential.bergmanFun (fun _ ↦ 0) k e (toCn x) := by
  have hμ := hΩ.isAdmissible
  have hL := hμ.isL2Space k
  have hadm := isAdmissible_map hμ k
  refine le_antisymm ?_ (he.bergmanFun_le hadm ((hK k).diag_nonneg x) fun p hp ↦ ?_)
  · obtain ⟨q, hq, hqK⟩ := mem_polySpace_iff.1 ((hK k).mem x)
    have hdeg : (MvPolynomial.map (algebraMap ℝ ℂ) q).totalDegree ≤ k :=
      (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hq
    have h := he.sq_norm_le hadm hdeg (toCn x)
    simp only [sq_norm_mul_exp_zero] at h
    have hint : ∫ z, ‖Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) q) z‖ ^ 2
        ∂(volume.restrict Ω).map toCn = K k x x := by
      rw [integral_map measurable_toCn.aemeasurable
        (continuous_sq_norm _).aestronglyMeasurable,
        (hK k).diag_eq x]
      simp only [polyEval_map_toCn, hqK, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hint, polyEval_map_toCn, hqK, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    rcases ((hK k).diag_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0]
      exact Pluripotential.bergmanFun_nonneg _ _ _ _
    · rw [sq] at h
      exact le_of_mul_le_mul_right h h0
  · simp only [sq_norm_mul_exp_zero]
    rw [integral_sq_norm_map hμ, sq_norm_polyEval_toCn, mul_add]
    exact add_le_add ((hK k).sq_le hL (mem_polySpace_coeffPart hp _) x)
      ((hK k).sq_le hL (mem_polySpace_coeffPart hp _) x)

/-- The equilibrium measure is, up to a constant, the limit of the Monge–Ampère measures of the
sequences that decrease to the envelope of the weight `0`. -/
private lemma exists_isMongeAmpereLimit {L : Set (Rn n)} (hi : (interior L).Nonempty)
    (hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0))
    {μeq : Measure (Rn n)} (h : IsEquilibriumMeasure L μeq) :
    ∃ c, Pluripotential.IsMongeAmpereLimit
      (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0) c (μeq.map toCn) := by
  obtain ⟨c, -, H⟩ := h.isMongeAmpere
  have hs : siciak L = fun z ↦ (1 / 2) *
      Pluripotential.polyEnvelope (toCn '' L) (fun _ ↦ 0) z := by
    funext z; rw [polyEnvelope_eq_two_mul_siciak hi]; ring
  have hsc : Continuous (siciak L) := by rw [hs]; fun_prop
  refine ⟨c * (1 / 2) ^ n, fun u hu hanti hlim f hf hfc ↦ ?_⟩
  have hhess : ∀ j (z : Cn n), complexHessian (fun z ↦ (1 / 2) * u j z) z =
      ((1 / 2 : ℝ) : ℂ) • Pluripotential.complexHessian (u j) z := fun j z ↦
    Pluripotential.complexHessian_const_mul (1 / 2)
  have h1 := H univ (fun j z ↦ (1 / 2) * u j z) isOpen_univ
    (fun j ↦ ⟨(contDiff_const.mul (hu j).contDiff).contDiffOn, fun z _ ↦ by
      rw [hhess]
      exact ((hu j).posSemidef z).smul (by rw [Complex.zero_le_real]; norm_num)⟩)
    (fun z _ i j hij ↦ mul_le_mul_of_nonneg_left (hanti z hij) (by norm_num))
    (fun z _ ↦ by
      have h3 : pluriGreen L z = siciak L z := (hsc.tendsto z).limsup_eq
      rw [h3, hs]
      exact (hlim z).const_mul _) f hf hfc (subset_univ _)
  rw [integral_map measurable_toCn.aemeasurable hf.aestronglyMeasurable]
  refine h1.congr fun j ↦ ?_
  rw [mul_assoc]
  refine congrArg (c * ·) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  beta_reduce
  rw [hhess, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  ring

/-- A function of `C_c(ℝⁿ)` is the restriction of a function of `C_c(ℂⁿ)`. -/
private lemma exists_extension_toCn {f : Rn n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ F : Cn n → ℝ, Continuous F ∧ HasCompactSupport F ∧ ∀ x, F (toCn x) = f x := by
  refine ⟨fun z ↦ f (Pluripotential.reCn z) * max 0 (1 - ‖Pluripotential.imCn z‖), by fun_prop, ?_,
    fun x ↦ ?_⟩
  · refine HasCompactSupport.intro ((hfc.isCompact.prod (isCompact_closedBall (0 : Rn n) 1)).image
      (f := fun q : Rn n × Rn n ↦ toCn q.1 + Complex.I • toCn q.2)
      ((Pluripotential.continuous_toCn.comp continuous_fst).add
        ((Pluripotential.continuous_toCn.comp continuous_snd).const_smul Complex.I))) fun z hz ↦ ?_
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    refine hz ⟨(Pluripotential.reCn z, Pluripotential.imCn z), ⟨subset_tsupport _ h1, ?_⟩,
      Pluripotential.toCn_reCn_add_I_smul z⟩
    rw [mem_closedBall_zero_iff]
    by_contra h3
    exact h2 (max_eq_left (by linarith [not_le.1 h3]))
  · have h1 : Pluripotential.reCn (toCn x) = x := Pluripotential.reCn_toCn x
    have h2 : Pluripotential.imCn (toCn x) = 0 := Pluripotential.imCn_toCn x
    simp [h1, h2]

/-- The Bernstein–Markov property of the paper gives that of the image of the measure in `ℂⁿ`. -/
private lemma hasBernsteinMarkov_map {Ω : Set (Rn n)} (hΩ : IsSmoothConvexDomain Ω)
    (hBM : ∃ C N : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ x ∈ Ω,
      p x ^ 2 ≤ C * (k : ℝ) ^ N * ∫ y in Ω, p y ^ 2) :
    Pluripotential.HasBernsteinMarkov ((volume.restrict Ω).map toCn) (toCn '' closure Ω)
      (fun _ ↦ 0) := by
  obtain ⟨C, N, h⟩ := hBM
  intro ε hε
  set m := ⌈N⌉₊ with hm
  refine ⟨max C 0 * (m.factorial / ε ^ m), fun k hk p hp ↦ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simp only [sq_norm_mul_exp_zero]
  rw [integral_sq_norm_map hΩ.isAdmissible]
  set I := (∫ x in Ω, polyFun n (coeffPart Complex.reAddGroupHom p) x ^ 2) +
    ∫ x in Ω, polyFun n (coeffPart Complex.imAddGroupHom p) x ^ 2 with hI
  have hI0 : 0 ≤ I := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have h1 : ∀ y ∈ Ω, ‖Pluripotential.polyEval p (toCn y)‖ ^ 2 ≤ C * (k : ℝ) ^ N * I := by
    intro y hy
    rw [sq_norm_polyEval_toCn, hI, mul_add]
    exact add_le_add (h k hk _ (mem_polySpace_coeffPart hp _) y hy)
      (h k hk _ (mem_polySpace_coeffPart hp _) y hy)
  have h2 : ‖Pluripotential.polyEval p (toCn x)‖ ^ 2 ≤ C * (k : ℝ) ^ N * I :=
    le_on_closure h1 (((Pluripotential.continuous_polyEval p).comp
      Pluripotential.continuous_toCn).norm.pow 2).continuousOn continuousOn_const hx
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 : (k : ℝ) ^ N ≤ m.factorial / ε ^ m * Real.exp (ε * k) := by
    have h4 : (k : ℝ) ^ N ≤ (k : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (hm ▸ Nat.le_ceil N)
    have h5 := Real.pow_div_factorial_le_exp (ε * k) (by positivity) m
    rw [div_le_iff₀ (by positivity), mul_pow] at h5
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (k : ℝ) ^ N * ε ^ m ≤ ε ^ m * (k : ℝ) ^ m := by
          rw [mul_comm]; gcongr
      _ ≤ m.factorial * Real.exp (ε * k) := by rwa [mul_comm (m.factorial : ℝ)]
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hI0)
  rw [mul_assoc (max C 0)]
  exact mul_le_mul (le_max_left _ _) h3 (by positivity) (le_max_right _ _)

/-- **Theorem of Berman, Boucksom and Witt Nyström** for Lebesgue measure on a smooth bounded convex
domain. -/
theorem IsSmoothConvexDomain.bermanBoucksomWittNystrom {Ω : Set (Rn n)}
    (hΩ : IsSmoothConvexDomain Ω) : BermanBoucksomWittNystrom Ω := by
  rintro K μeq hBM hK hμeq f hf hfc
  have hi : (interior (closure Ω)).Nonempty :=
    hΩ.nonempty.mono (interior_maximal subset_closure hΩ.isOpen)
  have hto : Continuous (toCn : Rn n → Cn n) := Pluripotential.continuous_toCn
  have hLc : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hV : Continuous (Pluripotential.polyEnvelope (toCn '' closure Ω) fun _ ↦ 0) :=
    Pluripotential.continuous_polyEnvelope_convex hΩ.convex.closure hi
  obtain ⟨c, hMA⟩ := exists_isMongeAmpereLimit hi hV hμeq
  have := hμeq.isProbabilityMeasure
  have : IsProbabilityMeasure (μeq.map toCn) :=
    (Measure.isProbabilityMeasure_map_iff hto.measurable.aemeasurable).2 this
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne
  choose e he using fun k ↦ (isAdmissible_map hΩ.isAdmissible k).exists_isPolyONB
  obtain ⟨F, hF, hFc, hFf⟩ := exists_extension_toCn hf hfc
  have h0 : (volume.restrict Ω).map toCn (toCn '' closure Ω)ᶜ = 0 := by
    rw [Measure.map_apply hto.measurable (hLc.image hto).measurableSet.compl,
      Measure.restrict_apply (hto.measurable (hLc.image hto).measurableSet.compl)]
    refine measure_mono_null (t := ∅) (fun x hx ↦ ?_) measure_empty
    exact hx.1 (mem_image_of_mem _ (subset_closure hx.2))
  have hr : MeasurableSet (range (toCn : Rn n → Cn n)) := by
    have h1 : range (toCn : Rn n → Cn n) = {z | toCn (Pluripotential.reCn z) = z} := by
      refine Subset.antisymm ?_ fun z hz ↦ ⟨_, hz⟩
      rintro _ ⟨x, rfl⟩
      exact congrArg toCn (Pluripotential.reCn_toCn x)
    rw [h1]
    exact (isClosed_eq (hto.comp Pluripotential.reCn.continuous) continuous_id).measurableSet
  have hμr : (μeq.map toCn) (range toCn)ᶜ = 0 := by
    rw [Measure.map_apply hto.measurable hr.compl]; simp
  have h := Pluripotential.tendsto_bergman (hLc.image hto) (image_subset_range _ _) h0
    continuous_const (Pluripotential.hasGrowthBound_of_interior hi) hV
    (hasBernsteinMarkov_map hΩ hBM) (fun k _ ↦ he k) hμr hMA hF hFc
  rw [integral_map hto.measurable.aemeasurable hF.aestronglyMeasurable] at h
  simp only [hFf] at h
  refine h.congr fun k ↦ ?_
  have hB : Continuous (Pluripotential.bergmanFun (fun _ ↦ 0) k (e k)) :=
    Pluripotential.continuous_bergmanFun continuous_const k (e k)
  have hm := integral_map (μ := volume.restrict Ω) hto.measurable.aemeasurable
    (f := fun z ↦ F z * Pluripotential.bergmanFun (fun _ ↦ 0) k (e k) z)
    (hF.mul hB).aestronglyMeasurable
  rw [hm, Pluripotential.card_idx, dimPoly_eq, add_comm n k]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  beta_reduce
  rw [hFf, hK.diag_eq_bergmanFun hΩ (he k)]

end PolyInterp
