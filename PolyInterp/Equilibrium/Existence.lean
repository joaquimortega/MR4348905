/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Existence
public import PolyInterp.Density.Ball
public import PolyInterp.Equilibrium.Convergence

/-!
# Existence of the equilibrium measure

Every smooth bounded convex domain of `ℝⁿ` has exactly one equilibrium measure in the sense of the
paper, and that of the unit ball is `ballEquilibrium n`.

Existence comes from `Pluripotential.exists_mongeAmpereMeasure`: the envelope of the weight `0` is
twice the extremal function of Siciak, so the measure which that theorem gives for the image of
the set in `ℂⁿ`, carried back to `ℝⁿ`, is the equilibrium measure, with the constant
`2ⁿ n! / πⁿ` (`exists_isEquilibriumMeasure`). For a domain the measure with the Bernstein–Markov
property is Lebesgue measure. Uniqueness follows from the theorem of Berman, Boucksom and Witt
Nyström, since the Bergman measures converge to every equilibrium measure.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace PolyInterp

variable {n : ℕ}

/-- The Bernstein–Markov inequality on a smooth bounded convex domain, in every dimension. -/
private lemma IsSmoothConvexDomain.exists_sq_le_of_any_dim {Ω : Set (Rn n)}
    (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C N : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ x ∈ Ω,
      p x ^ 2 ≤ C * (k : ℝ) ^ N * ∫ y in Ω, p y ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨(volume.real Ω)⁻¹, 0, fun k _ p _ x _ ↦ ?_⟩
    have h : ∀ y, p y = p x := fun y ↦ congrArg p (Subsingleton.elim y x)
    have hv : 0 < volume.real Ω := ENNReal.toReal_pos
      (hΩ.isOpen.measure_pos volume hΩ.nonempty).ne' hΩ.isBounded.measure_lt_top.ne
    simp only [h, setIntegral_const, smul_eq_mul, Real.rpow_zero, mul_one]
    rw [inv_mul_cancel_left₀ hv.ne']
  · exact hΩ.exists_sq_le hn

/-- A compact set with interior points, a continuous extremal function of Siciak and an admissible
measure with the Bernstein–Markov property has an equilibrium measure. -/
theorem exists_isEquilibriumMeasure {L : Set (Rn n)} (hL : IsCompact L)
    (hi : (interior L).Nonempty) (hc : Continuous (siciak L)) {μ : Measure (Rn n)}
    (hμ : IsAdmissible μ) (hμL : μ Lᶜ = 0)
    (hBM : Pluripotential.HasBernsteinMarkov (μ.map toCn) (toCn '' L) fun _ ↦ 0) :
    ∃ μeq, IsEquilibriumMeasure L μeq := by
  have hto : Continuous (toCn : Rn n → Cn n) := by unfold toCn; fun_prop
  have hVeq : (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0) = fun z ↦ 2 * siciak L z :=
    funext (polyEnvelope_eq_two_mul_siciak hi)
  have hV : Continuous (Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0) := by
    rw [hVeq]; fun_prop
  have := hμ.isFiniteMeasure
  have h0 : (μ.map toCn) (toCn '' L)ᶜ = 0 := by
    rw [Measure.map_apply hto.measurable (hL.image hto).measurableSet.compl]
    exact measure_mono_null (t := Lᶜ) (fun x hx h ↦ hx (mem_image_of_mem _ h)) hμL
  obtain ⟨m, hm1, hm2, hm⟩ := Pluripotential.exists_mongeAmpereMeasure (hL.image hto)
    (image_subset_range _ _) h0 continuous_const (Pluripotential.hasGrowthBound_of_interior hi)
    hV hBM fun k _ ↦ isAdmissible_map hμ k
  have hre : Measurable (Pluripotential.reCn : Cn n → Rn n) :=
    Pluripotential.reCn.continuous.measurable
  refine ⟨m.map Pluripotential.reCn,
    (Measure.isProbabilityMeasure_map_iff hre.aemeasurable).2 hm1,
    2 ^ n * (n.factorial / Real.pi ^ n), by positivity, fun W u hW hu hanti hlim f hf hfc hfW ↦ ?_⟩
  have hhess : ∀ j (z : Cn n), Pluripotential.complexHessian (fun z ↦ 2 * u j z) z =
      ((2 : ℝ) : ℂ) • complexHessian (u j) z := fun j z ↦
    Pluripotential.complexHessian_const_mul 2
  have h1 := hm W (fun j z ↦ 2 * u j z) hW
    (fun j ↦ ⟨contDiffOn_const.mul (hu j).1, fun z hz ↦ by
      rw [hhess]
      exact ((hu j).2 z hz).smul (by rw [Complex.zero_le_real]; norm_num)⟩)
    (fun z hz i j hij ↦ mul_le_mul_of_nonneg_left (hanti z hz hij) (by norm_num))
    (fun z hz ↦ by
      have h3 : pluriGreen L z = siciak L z := (hc.tendsto z).limsup_eq
      rw [polyEnvelope_eq_two_mul_siciak hi z, ← h3]
      exact (hlim z hz).const_mul _) f hf hfc hfW
  have h2 : ∫ x, f (toCn x) ∂m.map Pluripotential.reCn = ∫ z, f z ∂m := by
    rw [integral_map (f := fun x ↦ f (toCn x)) hre.aemeasurable
      (hf.comp hto).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 hm2] with z hz
    obtain ⟨x, rfl⟩ := hz
    exact congrArg f (congrArg toCn (Pluripotential.reCn_toCn x))
  rw [h2]
  refine h1.congr fun j ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  beta_reduce
  rw [Pluripotential.maDensity, hhess, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  ring

/-- A smooth bounded convex domain has an equilibrium measure. -/
theorem IsSmoothConvexDomain.exists_isEquilibriumMeasure {Ω : Set (Rn n)}
    (hΩ : IsSmoothConvexDomain Ω) : ∃ μeq, IsEquilibriumMeasure (closure Ω) μeq := by
  have hi : (interior (closure Ω)).Nonempty :=
    hΩ.nonempty.mono (interior_maximal subset_closure hΩ.isOpen)
  have hs : siciak (closure Ω) = fun z ↦ (1 / 2) *
      Pluripotential.polyEnvelope (toCn '' closure Ω) (fun _ ↦ 0) z := by
    funext z; rw [polyEnvelope_eq_two_mul_siciak hi]; ring
  have hV : Continuous (Pluripotential.polyEnvelope (toCn '' closure Ω) fun _ ↦ 0) :=
    Pluripotential.continuous_polyEnvelope_convex hΩ.convex.closure hi
  refine PolyInterp.exists_isEquilibriumMeasure hΩ.isBounded.isCompact_closure hi
    (by rw [hs]; fun_prop) hΩ.isAdmissible ?_ (hasBernsteinMarkov_map hΩ hΩ.exists_sq_le_of_any_dim)
  rw [Measure.restrict_apply isClosed_closure.measurableSet.compl]
  exact measure_mono_null (t := ∅) (fun x hx ↦ hx.1 (subset_closure hx.2)) measure_empty

/-- The equilibrium measure of a smooth bounded convex domain is unique. -/
theorem IsSmoothConvexDomain.isEquilibriumMeasure_unique {Ω : Set (Rn n)}
    (hΩ : IsSmoothConvexDomain Ω) {μ₁ μ₂ : Measure (Rn n)}
    (h₁ : IsEquilibriumMeasure (closure Ω) μ₁) (h₂ : IsEquilibriumMeasure (closure Ω) μ₂) :
    μ₁ = μ₂ := by
  have := h₁.isProbabilityMeasure
  have := h₂.isProbabilityMeasure
  obtain ⟨K, hK, -⟩ := hΩ.isAdmissible.exists_isPolyKernel
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ tendsto_nhds_unique
    (hΩ.bermanBoucksomWittNystrom K μ₁ hΩ.exists_sq_le_of_any_dim hK h₁ f f.continuous
      f.hasCompactSupport)
    (hΩ.bermanBoucksomWittNystrom K μ₂ hΩ.exists_sq_le_of_any_dim hK h₂ f f.continuous
      f.hasCompactSupport)

/-- `ballEquilibrium n` is the equilibrium measure of the closed unit ball. -/
theorem isEquilibriumMeasure_ballEquilibrium (hn : 1 ≤ n) :
    IsEquilibriumMeasure (closedBall (0 : Rn n) 1) (ballEquilibrium n) := by
  obtain ⟨μeq, h⟩ := (isSmoothConvexDomain_ball n).exists_isEquilibriumMeasure
  rw [closure_ball _ one_ne_zero] at h
  exact eq_ballEquilibrium hn h ▸ h

end PolyInterp
