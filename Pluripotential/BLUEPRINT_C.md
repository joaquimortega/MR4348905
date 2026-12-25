# Blueprint C: existence of the equilibrium measure

Goal: `PolyInterp.IsSmoothConvexDomain.exists_isEquilibriumMeasure`: ∃ μeq, IsEquilibriumMeasure (closure Ω) μeq, for every smooth bounded convex Ω, n ≥ 0. General form: `Pluripotential.exists_mongeAmpereMeasure`, for K ⊂ ℝⁿ compact with continuous envelope and a measure with the Bernstein-Markov property.
Proof on paper checked in `reviews/existence_check.md` (the numbers 9.x, P1-P7 are from there). All the statements below elaborate (`scratch/refC/T.lean`). **Status: implemented** in `Pluripotential/Localization.lean`, `Pluripotential/Existence.lean` and `PolyInterp/Equilibrium/Existence.lean`; the statements were checked in `reviews/statements_C.md` and the final text in `reviews/final_C.md`. The rest of this document is as it was before the implementation.

**Estimate: about 700 lines, between 600 and 1000.** Cheap: everything hard (integration by parts, mass, weak continuity, Bergman comparison) is already proved.

## Idea
v_i smooth psh, v_i → V uniformly on E, |v_i-ℓ| ≤ C.
1. The measures D_{v_i}dV are tight probabilities (mass ≤ 1 and ≥ 1-η in a ball B_R, R independent of i). Prokhorov: a subsequence converges weakly to a probability m. Replace v_i by the subsequence and forget the rest. (C8, C9)
2. m is carried by ℝⁿ: the comparison with the Bergman measures of μ for the function h₀ = |y|² near B̄(0,r), h₀ = 0 on K. (C10, C11)
3. If u_j and v_j are smooth psh on W and converge locally uniformly on W to the same continuous V, then ∫f D_{u_j}-∫f D_{v_j} → 0 for f ∈ C_c(W). Gluing on balls and partition of unity. (C1-C7)
4. u_j decreasing to V on W: Dini, then 3 with the v_i of 1. (C12)
5. μeq = image of m by z ↦ Re z. c = 2ⁿn!/πⁿ. (C14)
The limit functional, Riesz-Markov, β_k^μ → m and the support of m in K are not needed.

## Files and dependencies
```
Hessian (C1, C2) ─ Mass ─ Pluripotential/Localization.lean (C3-C7) ─┐
Equilibrium (some lemmas made public) ──────────────────────────────┴ Pluripotential/Existence.lean (C8-C12)
PolyInterp/Equilibrium/Convergence (some lemmas made public), PolyInterp/Density/Ball ─ PolyInterp/Equilibrium/Existence.lean (C13-C17)
```
Independent pieces for helpers: {C1-C4}, {C5-C7, with C4 as a statement}, {C8, C9}, {C10-C12}, {C13-C17}.

Changes in the present files, no statement changes:
- Hessian: `IsSmoothPsh.regularizedMax` becomes a corollary of C1.
- Equilibrium: remove `private` from `reCn`, `imCn`, `reCn_toCn`, `imCn_toCn`, `norm_toCn`, `norm_imCn_le`, `isSmoothPsh_comp_reCn_add` (docstrings needed).
- Convergence: remove `private` from `continuous_toCn`, `isAdmissible_map`, `hasBernsteinMarkov_map`.
- After C: the docstrings of `IsEquilibriumMeasure` in Defs.lean ("The existence … is not proved here") and the README.

## Pluripotential/Localization.lean

**C1** (in Hessian.lean, +15 lines)
```lean
theorem posSemidef_complexHessian_regularizedMax {v w : Cn n → ℝ} {z : Cn n}
    (hv : ContDiffAt ℝ 2 v z) (hw : ContDiffAt ℝ 2 w z)
    (hvp : (complexHessian v z).PosSemidef) (hwp : (complexHessian w z).PosSemidef)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ s, 0 ≤ deriv θ s) (h1 : ∀ s, deriv θ s ≤ 1)
    (h2 : ∀ s, 0 ≤ deriv (deriv θ) s) :
    (complexHessian (fun z ↦ v z + θ (w z - v z)) z).PosSemidef
```
The present proof of `regularizedMax` from its second line on; it uses only `ContDiffAt` at z (`posSemidef_complexHessian_iff`, `TauCeti.fderiv_fderiv_add` and `TauCeti.fderiv_fderiv_scalar_comp_apply` ask for no more).

**C2** (Hessian.lean, 15 lines)
```lean
theorem IsSmoothPsh.comp_sub {u : Cn n → ℝ} (hu : IsSmoothPsh u) (a : Cn n) :
    IsSmoothPsh fun z ↦ u (z - a)
```
`fderiv_comp_sub` twice: fderiv (u(·-a)) = (fderiv u)(·-a) as functions, so complexHessian (u(·-a)) z = complexHessian u (z-a).

**C3** (12 lines)
```lean
theorem logWeight_sub_le (z a : Cn n) :
    logWeight (z - a) ≤ logWeight z + Real.log (2 + 2 * ‖a‖ ^ 2)

/-- `u` is smooth and plurisubharmonic on the open set `W`. -/
@[expose] def IsSmoothPshOn (u : Cn n → ℝ) (W : Set (Cn n)) : Prop :=
  ContDiffOn ℝ ∞ u W ∧ ∀ z ∈ W, (complexHessian u z).PosSemidef
```
1+|z-a|² ≤ 1+2|z|²+2|a|² ≤ (1+|z|²)(2+2|a|²). The definition is the condition of `IsEquilibriumMeasure.isMongeAmpere`, letter by letter (the two `complexHessian` are the same by `rfl`).

**C4. Gluing on a ball** (100 lines)
```lean
theorem exists_isSmoothPsh_eqOn_closedBall {W : Set (Cn n)} (hW : IsOpen W) {a : Cn n} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hb : closedBall a R ⊆ W) (M : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w : Cn n → ℝ, IsSmoothPshOn w W → (∀ z ∈ closedBall a R, |w z| ≤ M) →
      ∃ g : Cn n → ℝ, IsSmoothPsh g ∧ HasLogGrowth L g ∧ (∀ z ∈ closedBall a r, g z = w z) ∧
        (∀ z ∈ closedBall a R, w z ≤ g z) ∧ ∀ z ∉ closedBall a R, M ≤ g z
```
L before w: this order is what makes the constant of C5 uniform.
M₁ = |M|, γ = log(1+R²)-log(1+r²) > 0, L = (2M₁+3)/γ, A = L log(1+r²)+M₁+1, λ(z) = Lℓ(z-a)-A; θ from `exists_smooth_convex_pos_part`.
g = λ+θ(w-λ) if |z-a| < R, g = λ otherwise.
- |z-a| ≤ r: λ ≤ -M₁-1 ≤ w-1, so θ(w-λ) = w-λ and g = w.
- |z-a| ≥ R: λ ≥ Lγ-M₁-1 = M₁+2. So g = λ ≥ M outside, and λ ≥ w+2 on the sphere.
- Near z with |z-a| < R: W is a neighbourhood of z, w is `ContDiffAt ℝ ∞` there; C1 with v = λ (psh by `isSmoothPsh_logWeight`, C2, `combo`, `add_const`).
- Near z with |z-a| = R: w-λ is continuous at z ∈ W and < -1 there, so θ(w-λ) = 0 in a neighbourhood and g = λ in it. Near z with |z-a| > R: g = λ. (Same scheme as `exists_glue`; `complexHessian_congr`.)
- |z-a| ≤ R: θ(s) ≥ s gives g ≥ w; on the sphere λ ≥ w.
- Growth: outside the ball C3; on the ball g is continuous, so bounded, and ℓ ≥ 0 (as at the end of `exists_isSmoothPsh_extension`).

**C5. Weak continuity for f ∈ C_c** (55 lines)
```lean
theorem exists_forall_abs_integral_maDensity_sub_le {f : Cn n → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ u v : Cn n → ℝ, IsSmoothPsh u → HasLogGrowth L u → IsSmoothPsh v →
      HasLogGrowth L v → (∀ z ∈ tsupport f, |u z - v z| ≤ δ) →
        |(∫ z, f z * maDensity u z) - ∫ z, f z * maDensity v z| ≤ ε
```
η = ε/(4(Lⁿ+1)). `Continuous.exists_contDiff_approx ⊤`: g smooth, |g-f| < η, support g ⊂ support f; so tsupport g ⊂ tsupport f, compact. C ≥ 0 of `exists_abs_integral_maDensity_sub_le` for g and L. δ = ε/(2(C+1)).
|∫f D_u-∫g D_u| ≤ η∫D_u ≤ ηLⁿ ≤ ε/4 (`maDensity_nonneg`, `IsSmoothPsh.integral_maDensity_le`), the same for v, and |∫g(D_u-D_v)| ≤ Cδ ≤ ε/2. All the integrands are continuous with compact support (`continuous_maDensity`).

**C6. On a ball** (75 lines)
```lean
theorem tendsto_integral_maDensity_sub_of_ball {W : Set (Cn n)} (hW : IsOpen W) {a : Cn n}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hb : closedBall a R ⊆ W) {V : Cn n → ℝ}
    (hV : ContinuousOn V W) {u v : ℕ → Cn n → ℝ} (hu : ∀ j, IsSmoothPshOn (u j) W)
    (hv : ∀ j, IsSmoothPshOn (v j) W) (huV : TendstoLocallyUniformlyOn u V atTop W)
    (hvV : TendstoLocallyUniformlyOn v V atTop W) {f : Cn n → ℝ} (hf : Continuous f)
    (hfs : tsupport f ⊆ ball a r) :
    (∀ᶠ j in atTop, Integrable (fun z ↦ f z * maDensity (u j) z) ∧
      Integrable fun z ↦ f z * maDensity (v j) z) ∧
    Tendsto (fun j ↦ (∫ z, f z * maDensity (u j) z) - ∫ z, f z * maDensity (v j) z) atTop
      (𝓝 0)
```
B̄ = B̄(a,R) is compact in W: uniform convergence on it (`TendstoLocallyUniformlyOn.mono`, `tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact`). M₀ = sup_{B̄}|V|, M = M₀+1, L from C4 for (a, r, R, M). supp f is closed in a ball, so compact.
Given ε, δ from C5 for f, L. For j large |u_j-V|, |v_j-V| ≤ min(1, δ/2) on B̄, so |u_j|, |v_j| ≤ M there; C4 gives û_j, v̂_j. On supp f |û_j-v̂_j| = |u_j-v_j| ≤ δ, so |∫f D_{û_j}-∫f D_{v̂_j}| ≤ ε.
f D_{û_j} = f D_{u_j} as functions on E: in the open ball û_j = u_j near z (`complexHessian_congr`), outside f = 0. This also gives the integrability.

**C7. On an open set** (60 lines)
```lean
theorem tendsto_integral_maDensity_sub {W : Set (Cn n)} (hW : IsOpen W) {V : Cn n → ℝ}
    (hV : ContinuousOn V W) {u v : ℕ → Cn n → ℝ} (hu : ∀ j, IsSmoothPshOn (u j) W)
    (hv : ∀ j, IsSmoothPshOn (v j) W) (huV : TendstoLocallyUniformlyOn u V atTop W)
    (hvV : TendstoLocallyUniformlyOn v V atTop W) {f : Cn n → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfW : tsupport f ⊆ W) :
    Tendsto (fun j ↦ (∫ z, f z * maDensity (u j) z) - ∫ z, f z * maDensity (v j) z) atTop
      (𝓝 0)
```
For a ∈ supp f, R_a > 0 with B̄(a,R_a) ⊂ W, r_a = R_a/2. Finite subcover, indexed by `Fin N`; ψ_l from `exists_continuous_sum_one_of_isOpen_isCompact`. f = Σψ_l f (on supp f the sum is 1, outside both sides are 0), tsupport (ψ_l f) ⊂ tsupport ψ_l ⊂ B(a_l,r_l). C6 for each l; for j large the integrals split (`integral_finsetSum`), then `tendsto_finsetSum`. The same construction, index by index, is in Tau Ceti, `Geometry/MeasureTheory/Varifold/Convergence.lean`, proof of `varifoldTendsto_iff_forall_comap` (copy the pattern, do not import). supp f = ∅ is the case N = 0.

## Pluripotential/Existence.lean

**C8** (20 lines)
```lean
theorem IsSmoothPsh.integral_maDensity_eq_one {u : Cn n → ℝ} (hu : IsSmoothPsh u) {C : ℝ}
    (hC : ∀ z, |u z - logWeight z| ≤ C) : ∫ z, maDensity u z = 1
```
≤ 1: `integral_maDensity_le` with L = 1. ≥ 1-η for all η > 0: `exists_le_setIntegral_maDensity` and `setIntegral_le_integral`.

**C9. Prokhorov** (80 lines)
```lean
theorem exists_subseq_tendsto_integral_maDensity {u : ℕ → Cn n → ℝ} (hu : ∀ i, IsSmoothPsh (u i))
    {C : ℝ} (hC : ∀ i z, |u i z - logWeight z| ≤ C) :
    ∃ (m : Measure (Cn n)) (s : ℕ → ℕ), IsProbabilityMeasure m ∧ StrictMono s ∧
      ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun i ↦ ∫ z, f z * maDensity (u (s i)) z) atTop (𝓝 (∫ z, f z ∂m))
```
P_i = volume.withDensity (ENNReal.ofReal ∘ maDensity (u i)); P_i(E) = ofReal 1 by C8 and `ofReal_integral_eq_lintegral_ofReal`.
Tight (`isTightMeasureSet_iff_exists_isCompact_measure_compl_le`): for ε ∈ (0,∞], η > 0 real with ofReal η ≤ ε, R of `exists_le_setIntegral_maDensity C hη`; with the compact set B̄(0,R): P_i(B̄ᶜ) ≤ P_i(B(0,R)ᶜ) = 1-P_i(B(0,R)) ≤ ofReal η.
`isCompact_closure_of_isTightMeasureSet` for the range of P, `IsCompact.tendsto_subseq` (the instance `FirstCountableTopology (ProbabilityMeasure (Cn n))` is found), `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto` with `BoundedContinuousFunction.ofNormedAddCommGroup f`. Last, ∫f dP_i = ∫D_{u_i} f (`integral_withDensity_eq_integral_toReal_smul`, `ENNReal.toReal_ofReal`).

**C10. A function that is zero only on ℝⁿ** (35 lines)
```lean
theorem exists_isSmoothPsh_eq_zero (r : ℝ) :
    ∃ (h : Cn n → ℝ) (B : ℝ), IsSmoothPsh h ∧ 0 ≤ B ∧ HasLogGrowth B h ∧ (∀ z, 0 ≤ h z) ∧
      (∀ x : Rn n, ‖x‖ ≤ r → h (toCn x) = 0) ∧
      ∀ z, ‖z‖ ≤ r → h z = 0 → z ∈ range (toCn : Rn n → Cn n)
```
w(z) = |Im z|², psh by `isSmoothPsh_comp_reCn_add` with g = 0, Λ = 1. ρ = max r 1. C4 with W = E, a = 0, radii ρ < ρ+1, M = (ρ+1)². h = w ≥ 0 on B̄(0,ρ), h ≥ w ≥ 0 on B̄(0,ρ+1), h ≥ M ≥ 0 outside. h z = 0, |z| ≤ r: Im z = 0, z = toCn (Re z).
Do not take `exists_isSmoothPsh_extension` with g = 0: it does not say that h ≠ 0 outside ℝⁿ.

**C11. m is carried by ℝⁿ** (70 lines). With `variable {K : Set (Cn n)} {φ : Cn n → ℝ}`:
```lean
theorem measure_compl_range_toCn_eq_zero {μ : Measure (Cn n)} [IsFiniteMeasure μ]
    (hK : IsCompact K) (hKr : K ⊆ range toCn) (hμ : μ Kᶜ = 0) (hφ : Continuous φ)
    (hgr : HasGrowthBound K φ) (hV : Continuous (polyEnvelope K φ))
    (hBM : HasBernsteinMarkov μ K φ) {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ}
    (he : ∀ k, 1 ≤ k → IsPolyONB μ φ k (e k)) {u : ℕ → Cn n → ℝ} (hu : ∀ i, IsSmoothPsh (u i))
    (hug : ∀ i, HasLogGrowth 1 (u i))
    (hlim : TendstoLocallyUniformly u (polyEnvelope K φ) atTop) {m : Measure (Cn n)}
    [IsFiniteMeasure m]
    (hm : ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ z, f z * maDensity (u i) z) atTop (𝓝 (∫ z, f z ∂m))) :
    m (range toCn)ᶜ = 0
```
K ⊂ B̄(0,r_K). For N ∈ ℕ: r = max r_K (N+1), h from C10, χ a `ContDiffBump` equal to 1 on B̄(0,r). h = 0 on K, μ(Kᶜ) = 0, so ∫h B_k dμ = 0 for all k. `exists_forall_le_integral_bergman` with this h, χ, M = 0 and δ > 0, k = k₀: ∫χ(h+0)D_{u_i} ≤ δ for i ≥ i₀. Limit in i (hm for f = χh): ∫χh dm ≤ δ. δ → 0, χh ≥ 0 continuous with compact support: χh = 0 m-a.e. (`integral_eq_zero_iff_of_nonneg`). So m-a.e. |z| ≤ N ⇒ z ∈ range toCn; `ae_all_iff` over N.

**C12. Main theorem on ℂⁿ** (50 lines)
```lean
theorem exists_mongeAmpereMeasure {μ : Measure (Cn n)} [IsFiniteMeasure μ] (hK : IsCompact K)
    (hKr : K ⊆ range toCn) (hμ : μ Kᶜ = 0) (hφ : Continuous φ) (hgr : HasGrowthBound K φ)
    (hV : Continuous (polyEnvelope K φ)) (hBM : HasBernsteinMarkov μ K φ)
    (hadm : ∀ k, 1 ≤ k → IsAdmissible μ φ k) :
    ∃ m : Measure (Cn n), IsProbabilityMeasure m ∧ m (range toCn)ᶜ = 0 ∧
      ∀ (W : Set (Cn n)) (u : ℕ → Cn n → ℝ), IsOpen W → (∀ j, IsSmoothPshOn (u j) W) →
        (∀ z ∈ W, Antitone fun j ↦ u j z) →
        (∀ z ∈ W, Tendsto (fun j ↦ u j z) atTop (𝓝 (polyEnvelope K φ z))) →
        ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ W →
          Tendsto (fun j ↦ ∫ z, f z * maDensity (u j) z) atTop (𝓝 (∫ z, f z ∂m))
```
The first 15 lines of `tendsto_bergman` give v_i, v_i → V uniformly, |v_i-ℓ| ≤ C. C9: m and s; w_i = v_{s(i)}. e_k from `IsAdmissible.exists_isPolyONB`. C11 for w_i.
Given W, u_j, f: Dini (`Antitone.tendstoLocallyUniformlyOn_of_forall_tendsto`, with `ContDiffOn.continuousOn`) gives u_j → V locally uniformly on W; C7 for u_j and w_j; add ∫f D_{w_j} → ∫f dm.

## PolyInterp/Equilibrium/Existence.lean

**C13** (15 lines, private). `IsSmoothConvexDomain.exists_sq_le` without `1 ≤ n`. For n = 0 every p is constant, so ∫_Ω p² = p(x)²·volume.real Ω, volume.real Ω > 0 (Ω open, not empty, bounded): C = (volume.real Ω)⁻¹, N = 0.

**C14** (70 lines)
```lean
theorem exists_isEquilibriumMeasure {L : Set (Rn n)} (hL : IsCompact L)
    (hi : (interior L).Nonempty) (hc : Continuous (siciak L)) {μ : Measure (Rn n)}
    (hμ : IsAdmissible μ) (hμL : μ Lᶜ = 0)
    (hBM : Pluripotential.HasBernsteinMarkov (μ.map toCn) (toCn '' L) fun _ ↦ 0) :
    ∃ μeq, IsEquilibriumMeasure L μeq
```
V = `polyEnvelope (toCn '' L) 0` = 2·siciak L (`polyEnvelope_eq_two_mul_siciak hi`), continuous. C12 with `hasGrowthBound_of_interior hi`, `isAdmissible_map hμ`: m. μeq = m.map reCn, a probability measure (`Measure.isProbabilityMeasure_map_iff`). c = 2ⁿn!/πⁿ > 0.
For u_j as in the definition: 2u_j is `IsSmoothPshOn` W (`complexHessian_const_mul`, no hypothesis), antitone, with limit 2·pluriGreen L z = V z (`Tendsto.limsup_eq`). maDensity (2u_j) = 2ⁿ(n!/πⁿ)(det H(u_j)).re, everywhere on E (`Matrix.det_smul`). C12, then ∫f(toCn x)dμeq = ∫f(toCn(reCn z))dm (`integral_map`) = ∫f dm, because toCn(reCn z) = z m-a.e.
The calculations are those of `exists_isMongeAmpereLimit` in Convergence.lean, in the opposite direction.

**C15** (25 lines)
```lean
theorem IsSmoothConvexDomain.exists_isEquilibriumMeasure {Ω : Set (Rn n)}
    (hΩ : IsSmoothConvexDomain Ω) : ∃ μeq, IsEquilibriumMeasure (closure Ω) μeq
```
C14 with μ = volume.restrict Ω: `hΩ.isAdmissible`, `continuous_polyEnvelope_convex hΩ.convex.closure`, `hasBernsteinMarkov_map hΩ` with C13; interior (closure Ω) ⊃ Ω.

**C16** (15 lines, optional)
```lean
theorem IsSmoothConvexDomain.isEquilibriumMeasure_unique (hn : 1 ≤ n) {Ω : Set (Rn n)}
    (hΩ : IsSmoothConvexDomain Ω) {μ₁ μ₂ : Measure (Rn n)}
    (h₁ : IsEquilibriumMeasure (closure Ω) μ₁) (h₂ : IsEquilibriumMeasure (closure Ω) μ₂) :
    μ₁ = μ₂
```
Both are limits of the same Bergman measures (`bermanBoucksomWittNystrom`); `tendsto_nhds_unique`, `Measure.ext_of_integral_eq_on_compactlySupported`, as in `eq_ballEquilibrium`. With C13 `hn` can go.

**C17** (5 lines, optional)
```lean
theorem isEquilibriumMeasure_ballEquilibrium (hn : 1 ≤ n) :
    IsEquilibriumMeasure (closedBall (0 : Rn n) 1) (ballEquilibrium n)
```
C15 for the ball (`isSmoothConvexDomain_ball`, `closure_ball`) and `eq_ballEquilibrium`. This is the statement that the paper quotes in Section 2.1.

## What is not covered
A general compact L with interior points and continuous siciak L: C14 has the measure μ with the Bernstein-Markov property as a hypothesis. To remove it, 200-300 lines more (two proofs on paper in `reviews/existence_check.md`, 9.7). Not recommended now.
L with siciak L not continuous: out of reach of this method.

## Points of doubt for the implementers
- Parentheses: `(∫ z, a z) - b`. After every change of a statement run `check_binders.py`.
- C4: L must come before w in the statement.
- C6: f·maDensity (u_j) is integrable for every j, but this proof gives it only for j large, because the bound |u_j| ≤ M is only eventual. "Eventually" is enough for C7.
- `ContDiffOn` to `ContDiffAt`: `h.contDiffAt (hW.mem_nhds hz)`.
