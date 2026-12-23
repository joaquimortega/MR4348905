/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Hilbert.Density
public import PolyInterp.Domain.Carleson

/-!
# The density of interpolating sequences in a convex domain

Theorem 1 of the paper. The equilibrium measure enters only through the limit of the Bergman
measures `(dim P_k)⁻¹ β_k dV`; the statement for the equilibrium measure uses the theorem of
Berman, Boucksom and Witt Nyström as a hypothesis. See `blueprint/G_density.md`.

The lemma `measure_le_of_lintegral_le` is copied from the file `RealSampling/Convex/Domain.lean`
of the project MR3805019 of the same author.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)} {K : ℕ → Rn n → Rn n → ℝ}

private theorem continuous_bdDist (Ω : Set (Rn n)) : Continuous (bdDist Ω) :=
  continuous_infDist_pt _

private theorem measurable_inv_sqrt_bdDist (Ω : Set (Rn n)) :
    Measurable fun x ↦ (√(bdDist Ω x))⁻¹ :=
  (continuous_bdDist Ω).sqrt.measurable.inv

/-- `kⁿ (√d(x, ∂Ω) + 1 / k)⁻¹` tends to `d(x, ∂Ω)^{-1/2}` after division by `kⁿ`. -/
private theorem tendsto_inv_sqrt_add (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) {x : Rn n}
    (hx : x ∈ Ω) :
    Tendsto (fun k : ℕ ↦ (√(bdDist Ω x) + 1 / k)⁻¹) atTop (𝓝 (√(bdDist Ω x))⁻¹) := by
  have h : 0 < √(bdDist Ω x) := Real.sqrt_pos.2 (hΩ.bdDist_pos hn hx)
  have h' := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (√(bdDist Ω x))
  rw [add_zero] at h'
  exact h'.inv₀ h.ne'

/-- The function `d(x, ∂Ω)^{-1/2}` is integrable in `Ω`. -/
theorem IsSmoothConvexDomain.integrableOn_inv_sqrt_bdDist (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) : IntegrableOn (fun x ↦ (√(bdDist Ω x))⁻¹) Ω := by
  have hμ := hΩ.isAdmissible
  have := hμ.isFiniteMeasure
  obtain ⟨K, hK, -⟩ := hμ.exists_isPolyKernel
  obtain ⟨C, hC, hCb⟩ := hΩ.exists_diag_bounds hn hK
  obtain ⟨D, _, hDb⟩ := exists_dimPoly_bounds n
  set F : ℕ → Rn n → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (√(bdDist Ω x) + 1 / k)⁻¹
  have hFm : ∀ k, Measurable (F k) := fun k ↦
    ((continuous_bdDist Ω).sqrt.measurable.add_const _).inv.ennreal_ofReal
  have hbound : ∀ k : ℕ, 1 ≤ k → ∫⁻ x in Ω, F k x ≤ ENNReal.ofReal (C * D) := by
    intro k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have hint : Integrable (fun x ↦ C / (k : ℝ) ^ n * K k x x) (volume.restrict Ω) :=
      ((hK k).integrable_diag (hμ.isL2Space k)).const_mul _
    have h : ∀ᵐ x ∂volume.restrict Ω, F k x ≤ ENNReal.ofReal (C / (k : ℝ) ^ n * K k x x) := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      refine ENNReal.ofReal_le_ofReal ?_
      have h := (inv_mul_le_iff₀ hC).1 (hCb k hk x hx).1
      rw [domainSize, div_le_iff₀ (by positivity)] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      exact h.trans_eq (by ring)
    refine (lintegral_mono_ae h).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦
      mul_nonneg (by positivity) ((hK k).diag_nonneg x)), integral_const_mul,
      (hK k).integral_diag (hμ.isL2Space k)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hDb k hk).2 hC.le
  have hlim : ∀ᵐ x ∂volume.restrict Ω,
      ENNReal.ofReal (√(bdDist Ω x))⁻¹ = liminf (fun k ↦ F k x) atTop := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
    exact (ENNReal.tendsto_ofReal (tendsto_inv_sqrt_add hn hΩ hx)).liminf_eq.symm
  refine ⟨(measurable_inv_sqrt_bdDist Ω).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ inv_nonneg.2 (Real.sqrt_nonneg _)),
    lintegral_congr_ae hlim]
  refine lt_of_le_of_lt ((lintegral_liminf_le hFm).trans ?_)
    (ENNReal.ofReal_lt_top (r := C * D))
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk using hbound k hk

/-- The Bernstein–Markov property of Lebesgue measure on a convex domain. -/
theorem IsSmoothConvexDomain.exists_sq_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C N : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ x ∈ Ω,
      p x ^ 2 ≤ C * (k : ℝ) ^ N * ∫ y in Ω, p y ^ 2 := by
  have hμ := hΩ.isAdmissible
  obtain ⟨K, hK, -⟩ := hμ.exists_isPolyKernel
  obtain ⟨C, hC, hCb⟩ := hΩ.exists_diag_bounds hn hK
  refine ⟨C, (n + 1 : ℕ), fun k hk p hp x hx ↦ ?_⟩
  have : (0 : ℝ) < k := by exact_mod_cast hk
  refine ((hK k).sq_le (hμ.isL2Space k) hp x).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun y ↦ sq_nonneg _))
  refine (hCb k hk x hx).2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [Real.rpow_natCast, domainSize, pow_succ]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : (0 : ℝ) < 1 / k)
    (le_add_of_nonneg_left (Real.sqrt_nonneg _))).trans_eq ?_
  rw [one_div, div_inv_eq_mul]

/-- Finite measures that compare on the nonnegative continuous functions with compact support
compare on all sets. -/
private theorem measure_le_of_lintegral_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (D : ℝ≥0)
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ D * ∫⁻ x, ENNReal.ofReal (f x) ∂ν) :
    μ ≤ D • ν := by
  have hopen : ∀ U : Set X, IsOpen U → μ U ≤ D * ν U := by
    intro U hU
    rw [hU.measure_eq_iSup_isCompact]
    refine iSup₂_le fun C hCU ↦ iSup_le fun hC ↦ ?_
    obtain ⟨f, h1, h0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hC
      hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hCU)
    have hμ : μ C ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
      rw [← lintegral_indicator_one hC.measurableSet]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx, h1 hx]
        simp
      · rw [indicator_of_notMem hx]
        exact zero_le
    have hν : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ν U := by
      rw [← lintegral_indicator_one hU.measurableSet]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_one.2 (hf01 x).2
      · rw [h0 hx]
        simp
    exact hμ.trans ((h f f.continuous hfc fun x ↦ (hf01 x).1).trans (by gcongr))
  refine Measure.le_iff.2 fun A _ ↦ ?_
  have : IsFiniteMeasure (D • ν) := inferInstance
  rw [A.measure_eq_iInf_isOpen (D • ν)]
  refine le_iInf₂ fun U hAU ↦ le_iInf fun hU ↦ (measure_mono hAU).trans ?_
  exact hopen U hU

/-- The same, for integrals. -/
private theorem measure_le_of_integral_le {μ ν : Measure (Rn n)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (D : ℝ≥0)
    (h : ∀ f : Rn n → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫ x, f x ∂μ ≤ D * ∫ x, f x ∂ν) : μ ≤ D • ν := by
  refine measure_le_of_lintegral_le D fun f hf hfs hf0 ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfs)
      (ae_of_all _ hf0),
    ← ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfs)
      (ae_of_all _ hf0), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul D.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h f hf hfs hf0)

/-- The two inequalities between a limit of the Bergman measures and `d(x, ∂Ω)^{-1/2} dV`, for a
nonnegative function with compact support. -/
private theorem exists_integral_limit_bounds (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)}
    (hlim : BergmanConvergence (volume.restrict Ω) K μeq) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ f : Rn n → ℝ, Continuous f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) →
        ∫ x, f x ∂μeq ≤ c₁ * ∫ x in Ω, (√(bdDist Ω x))⁻¹ * f x ∧
          c₂ * ∫ x in Ω, (√(bdDist Ω x))⁻¹ * f x ≤ ∫ x, f x ∂μeq := by
  have hμ := hΩ.isAdmissible
  have := hμ.isFiniteMeasure
  obtain ⟨C, hC, hCb⟩ := hΩ.exists_diag_bounds hn hK
  obtain ⟨D, hD, hDb⟩ := exists_dimPoly_bounds n
  refine ⟨C * D, (C * D)⁻¹, by positivity, by positivity, fun f hf hfs hf0 ↦ ?_⟩
  obtain ⟨B, hB⟩ := hfs.exists_bound_of_continuous hf
  have hW : Integrable (fun x ↦ (√(bdDist Ω x))⁻¹ * f x) (volume.restrict Ω) :=
    (hΩ.integrableOn_inv_sqrt_bdDist hn).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hB)
  have hfK : ∀ k, Integrable (fun x ↦ f x * K k x x) (volume.restrict Ω) := fun k ↦
    ((hK k).integrable_diag (hμ.isL2Space k)).bdd_mul hf.aestronglyMeasurable (ae_of_all _ hB)
  -- the pointwise estimates of the Bergman functions
  have hpt : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω,
      (dimPoly n k : ℝ)⁻¹ * (f x * K k x x) ≤ C * D * ((√(bdDist Ω x))⁻¹ * f x) ∧
        (C * D)⁻¹ * ((√(bdDist Ω x) + 1 / k)⁻¹ * f x) ≤
          (dimPoly n k : ℝ)⁻¹ * (f x * K k x x) := by
    intro k hk x hx
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
    have hdim : (0 : ℝ) < dimPoly n k := by exact_mod_cast dimPoly_pos n k
    have hs : 0 < √(bdDist Ω x) := Real.sqrt_pos.2 (hΩ.bdDist_pos hn hx)
    have h1 : (dimPoly n k : ℝ)⁻¹ ≤ D * ((k : ℝ) ^ n)⁻¹ := by
      have h := inv_anti₀ (by positivity) (hDb k hk).1
      rwa [mul_inv, inv_inv] at h
    have h2 : D⁻¹ * ((k : ℝ) ^ n)⁻¹ ≤ (dimPoly n k : ℝ)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ hdim (hDb k hk).2
    have h3 : K k x x ≤ C * ((k : ℝ) ^ n * (√(bdDist Ω x))⁻¹) := by
      refine (hCb k hk x hx).2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [domainSize, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hs (le_add_of_nonneg_right (by positivity)))
        hkn.le
    have h4 : C⁻¹ * ((k : ℝ) ^ n * (√(bdDist Ω x) + 1 / k)⁻¹) ≤ K k x x := by
      rw [← div_eq_mul_inv]
      exact (hCb k hk x hx).1
    have hKx : 0 ≤ K k x x := (hK k).diag_nonneg x
    constructor
    · refine (mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 (hf0 x))
        (mul_nonneg (hf0 x) hKx) (by positivity)).trans_eq ?_
      field_simp
    · refine le_trans (le_of_eq ?_) (mul_le_mul h2 (mul_le_mul_of_nonneg_left h4 (hf0 x))
        (mul_nonneg (hf0 x) (by positivity)) (by positivity))
      field_simp
  have hmem := ae_restrict_mem (μ := volume) hΩ.isOpen.measurableSet
  constructor
  · refine le_of_tendsto (hlim f hf hfs) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae ((hfK k).const_mul _) (hW.const_mul _) ?_
    filter_upwards [hmem] with x hx using (hpt k hk x hx).1
  · have htend : Tendsto (fun k : ℕ ↦ ∫ x in Ω, (C * D)⁻¹ * ((√(bdDist Ω x) + 1 / k)⁻¹ * f x))
        atTop (𝓝 (∫ x in Ω, (C * D)⁻¹ * ((√(bdDist Ω x))⁻¹ * f x))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ (C * D)⁻¹ * ((√(bdDist Ω x))⁻¹ * f x)) (Eventually.of_forall fun k ↦ ?_) ?_
        (hW.const_mul _) ?_
      · exact ((((continuous_bdDist Ω).sqrt.measurable.add_const _).inv.mul
          hf.measurable).const_mul _).aestronglyMeasurable
      · refine Eventually.of_forall fun k ↦ ?_
        filter_upwards [hmem] with x hx
        have hs : 0 < √(bdDist Ω x) := Real.sqrt_pos.2 (hΩ.bdDist_pos hn hx)
        have h0 : 0 ≤ (√(bdDist Ω x) + 1 / (k : ℝ))⁻¹ := by positivity
        have h1 := hf0 x
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg h0 h1))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (inv_anti₀ hs (le_add_of_nonneg_right (by positivity))) h1) (by positivity)
      · filter_upwards [hmem] with x hx
        exact ((tendsto_inv_sqrt_add hn hΩ hx).mul_const _).const_mul _
    rw [← integral_const_mul]
    refine le_of_tendsto_of_tendsto htend (hlim f hf hfs) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((hfK k).const_mul _) ?_
    · refine ae_of_all _ fun x ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity) (hf0 x))
    · filter_upwards [hmem] with x hx using (hpt k hk x hx).2

/-- A limit of the Bergman measures of `Ω` is comparable to `d(x, ∂Ω)^{-1/2} dV` (Section 2.1 of
the paper, for the equilibrium measure). -/
theorem IsSmoothConvexDomain.exists_limit_bounds (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {μeq : Measure (Rn n)} [IsFiniteMeasure μeq]
    (hlim : BergmanConvergence (volume.restrict Ω) K μeq) :
    ∃ C : ℝ≥0, 0 < C ∧
      (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (√(bdDist Ω x))⁻¹) ≤ C • μeq ∧
      μeq ≤ C • (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (√(bdDist Ω x))⁻¹ := by
  set ν := (volume.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (√(bdDist Ω x))⁻¹ with hν
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity_ofReal (hΩ.integrableOn_inv_sqrt_bdDist hn).2
  have hint : ∀ f : Rn n → ℝ, ∫ x, f x ∂ν = ∫ x in Ω, (√(bdDist Ω x))⁻¹ * f x := by
    intro f
    rw [hν, integral_withDensity_eq_integral_toReal_smul
      (measurable_inv_sqrt_bdDist Ω).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (inv_nonneg.2 (Real.sqrt_nonneg (bdDist Ω x))),
      smul_eq_mul]
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_integral_limit_bounds hn hΩ hK hlim
  set D : ℝ≥0 := (max c₁ c₂⁻¹).toNNReal
  have hDc : (D : ℝ) = max c₁ c₂⁻¹ :=
    Real.coe_toNNReal _ (le_max_of_le_left hc₁.le)
  refine ⟨D, Real.toNNReal_pos.2 (lt_max_of_lt_left hc₁), ?_, ?_⟩
  · refine measure_le_of_integral_le D fun f hf hfs hf0 ↦ ?_
    have h2 := (h f hf hfs hf0).2
    rw [← hint, ← le_inv_mul_iff₀ hc₂] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (hDc ▸ le_max_right _ _)
      (integral_nonneg hf0))
  · refine measure_le_of_integral_le D fun f hf hfs hf0 ↦ ?_
    have h1 := (h f hf hfs hf0).1
    rw [← hint] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hDc ▸ le_max_left _ _) (integral_nonneg hf0))

/-- **Theorem 1** for the limit `μeq` of the Bergman measures, whatever it is. -/
theorem IsInterpolating.limsupLE_convex (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel (volume.restrict Ω) K) {Λ : ℕ → Finset (Rn n)}
    (hΛΩ : ∀ k, (Λ k : Set (Rn n)) ⊆ Ω) (hΛ : IsInterpolating (volume.restrict Ω) K Λ)
    {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence (volume.restrict Ω) K μeq) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) μeq := by
  have hρ : IsAnisotropicDist Ω (modelDist Ω) := by
    refine ⟨1, one_pos, fun x _ y _ ↦ ?_⟩
    rw [inv_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hsep := hΛ.isRieszFischer.exists_separated hn hΩ hρ hK hΛΩ
  exact hΛ.limsupLE_of_bessel hΩ.isAdmissible hK (hΩ.exists_sum_le_succ hn hK hΛΩ hsep) hlim

end PolyInterp
