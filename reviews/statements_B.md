# Statements of Envelope, Smoothing, Bergman, Comparison, ConvexBody, Equilibrium, Convergence

Referee ref-B, 25 Dec 2026. Text of the branch at commit 337ec5a. Mass and Gram are used as given. The proof of variant A' is in `optionA_check.md`.
"Hand" = I derived it on paper from the statements before it. "Lean" = the implication compiles in `scratch/refB/`, with the earlier statements as `sorry`. The statements and definitions with formulas (22, not those of Convergence) were also printed by Lean with all parentheses (`T6.lean`).

**Result: one statement is FALSE as Lean reads it (`exists_forall_le_integral_bergman`), and one is true but says nothing (`eventually_le_integral_bergman`). Same cause: `∫ z, a z - M - δ` is `∫ z, (a z - M - δ)`. With parentheses both are right.** The others are true.

| Statement | Verdict | How, remarks |
|---|---|---|
| `norm_eval_le_of_norm_le_circle` | true | Lean, complete proof (`T2`) |
| `sq_norm_polyEval_le` | true | hand; m = 0, n = 0 included |
| `HasGrowthBound`, `sq_norm_le_exp`, `polyEnvelope_le`, `polyEnvelope_le_of_mem`, `le_polyEnvelope`, `hasLogGrowth` | true | hand. The set in `sSup` is not empty by `BddBelow` (constants), bounded by the growth hypothesis; S = ∅ contradicts `HasGrowthBound` |
| `sq_norm_le_mul_exp_polyEnvelope` | true | hand; M = 0 needs the growth bound |
| `isSubmean_polyEnvelope`, `uniformContinuous_polyEnvelope`, `exists_logWeight_sub_le_polyEnvelope` | true | hand |
| `IsSubmean.exists_antitone` | true | hand (start at i = 1); see correction 6 on the kernel |
| `IsGoodWeight.isAdmissible`, `exists_sq_norm_le` | true with remark | hand; `hε` follows from `hk` |
| `exists_majorant` | true | hand. The bound comes from `bergmanFun_le`, so it is the same for every e; G ≥ 0 follows |
| `integral_exp_neg_hermitian` | true | hand, and numerically for n = 1, 2 with H not real; see "Points of doubt" |
| `eventually_bergmanFun_le` | true | hand; numerically for \|z\|² (n = 1, 2, 3) and \|z\|²+Re(az²) |
| `eventually_le_integral_bergman` | **true but empty for n ≥ 1** | correction 1. With parentheses: Lean, from the statements before it, without `hfc` (`T3`, `test_eventually`) |
| `HasBernsteinMarkov` | good definition | |
| `exists_forall_le_integral_bergman` | **FALSE for n ≥ 1** | Lean (`T4`, `comparison_false`). With parentheses: true, hand (`optionA_check.md`, (3)) |
| `norm_eval_le_exp`, `norm_eval_zero_le` | true | hand; extremal polynomials give ratio 1 |
| `hasGrowthBound_of_interior` | true | hand; one use of `norm_eval_le_exp` is enough |
| `continuous_polyEnvelope_convex` | true with remark | `hL` not needed |
| `IsMongeAmpereLimit` | good definition | |
| `exists_isSmoothPsh_extension` | true | hand, see below |
| `tendsto_bergman` | true, nothing missing | hand, from the corrected Comparison |
| `polyEnvelope_eq_two_mul_siciak` | true with remark | Lean, without `hn` (`T`, `test_siciak`) |
| `IsPolyKernel.diag_eq_bergmanFun` | true | hand, see below |
| `bermanBoucksomWittNystrom` | true | Lean from `tendsto_bergman` (`T`, `test_final`), three elementary facts left as `sorry` (correction 5) |

# Corrections, in order of importance

**1. Parentheses in `Bergman.lean` and `Comparison.lean`.** For n ≥ 1 the constant is not integrable on ℂⁿ, so the left side is the junk value 0 (`integral_sub_const_eq_zero` in `T4`, complete proof). Comparison then says 0 ≤ N⁻¹∫h B_k dμ, false for h = -1, M = 1, χ = 0, δ = 1, where the right side is -1. New text:
```lean
      (∫ z, f z * maDensity φ z) - F * (L ^ n - 1) - δ ≤
        (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, f z * bergmanFun φ k e z := by
```
```lean
      (∫ z, χ z * (h z + M) * maDensity (u i) z) - M - δ ≤
        (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, h z * bergmanFun φ k (e k) z ∂μ := by
```
`python3 …/toolkit-releases/v0.4.0/consumer/check_binders.py Pluripotential PolyInterp` flags these two and no other; run it after every change of a statement.

**2. Hypotheses to drop** (true without them; the linter will report them): `hn` in `polyEnvelope_eq_two_mul_siciak` (with it, the final theorem needs a case n = 0); `hL : IsCompact L` in `continuous_polyEnvelope_convex` (δ depends only on ρ and τ); `hfc` in `eventually_le_integral_bergman`; `hε` in `isAdmissible` and `exists_sq_norm_le`. `hne` in Comparison and Equilibrium follows from `hgr` and may remain unused.
```lean
theorem polyEnvelope_eq_two_mul_siciak {L : Set (Rn n)} (hi : (interior L).Nonempty) (z : Cn n) :
    Pluripotential.polyEnvelope (toCn '' L) (fun _ ↦ 0) z = 2 * siciak L z := by
theorem continuous_polyEnvelope_convex (hc : Convex ℝ L) (hi : (interior L).Nonempty) :
    Continuous (polyEnvelope (toCn '' L) fun _ ↦ 0) := by
theorem IsGoodWeight.isAdmissible (hφ : IsGoodWeight φ ε L) {k : ℕ} (hk : (n + 1 : ℝ) ≤ k * ε) :
    IsAdmissible volume φ k := by
```
**3. Missing lemmas**, proved in `T3.lean` (the first two from the statements of Gram):
```lean
theorem IsPolyONB.bergmanFun_eq {ν : Measure (Cn n)} {φ : Cn n → ℝ} {k : ℕ}
    (h : IsAdmissible ν φ k) {e e' : Idx n k → MvPolynomial (Fin n) ℂ} (he : IsPolyONB ν φ k e)
    (he' : IsPolyONB ν φ k e') : bergmanFun φ k e = bergmanFun φ k e'
theorem IsAdmissible.of_isCompact {μ : Measure (Cn n)} [IsFiniteMeasure μ] {K : Set (Cn n)}
    (hK : IsCompact K) (hμ : μ Kᶜ = 0) {φ ψ : Cn n → ℝ} (hψ : Continuous ψ) {k : ℕ}
    (h : IsAdmissible μ φ k) : IsAdmissible μ ψ k
theorem HasLogGrowth.mono {L L' : ℝ} {u : Cn n → ℝ} (h : HasLogGrowth L u) (hL : L ≤ L') :
    HasLogGrowth L' u
```
`eventually_le_integral_mul` in the same file is the measure theory of `eventually_le_integral_bergman`, complete.

**4. Blueprint.** The general theorem is for K ⊂ ℝⁿ, not K ⊂ ℂⁿ (line 4). In `exists_isSmoothPsh_extension`, supp g ⊂ B(0,r₀) is not needed; take r ≥ 1.

**5. Blueprint, Convergence**: three steps are missing. (a) `IsAdmissible ((volume.restrict Ω).map toCn) (fun _ ↦ 0) k`, for the basis and for `diag_eq_bergmanFun`; a complex polynomial that is 0 on an open set of ℝⁿ is 0 (`MvPolynomial.funext_set`). (b) f ∈ C_c(ℝⁿ) extends to F(z) = f(Re z)·max(0, 1-‖Im z‖). (c) `HasBernsteinMarkov`: |p|² = a²+b², a, b ∈ `polySpace n k`; C kᴺ ≤ C'e^{εk}; closure by continuity. The sentence on n = 0 can go.

**6. Blueprint, Smoothing**: `ContDiffBump` cannot be used. It is defined by an arbitrary choice (`someContDiffBumpBase`), and only f(-x) = f(x) is known, not the invariance under z ↦ e^{iθ}z that P ≤ P∗ρ needs. Use `Real.smoothTransition` of ‖z‖², as in `exists_isCutoff` of MR3805019.

# Points of doubt
- **e inside `∀ᶠ k`.** Right, and usable. The bounds are uniform in e because they come from `bergmanFun_le`. For dominated convergence choose one basis for each admissible k and use `bergmanFun_eq`. Done in `test_eventually`.
- **`integral_exp_neg_hermitian`.** Σ wᵢw̄ⱼHᵢⱼ is the convention of `complexHessian` (`sum_mul_complexHessian`): H = (∂ᵢ∂̄ⱼu) gives ½D²u(w,w) = Σ wᵢw̄ⱼHᵢⱼ + Re Σ ∂ᵢ∂ⱼu wᵢwⱼ, checked with random forms. It is star w ⬝ᵥ Hᵀ *ᵥ w, and det Hᵀ = det H. Volume: `WithLp.ofLp : Cn n → (Fin n → ℂ)` preserves volume (`T5.lean`, complete proof), so there is no factor. n = 0: 1 = 1.
- **`exists_isSmoothPsh_extension`.** r < 0: the condition is empty, apply it with max r 1. n = 0: `sphere 0 R` is empty for R > 0, `exists_glue` applies, all is constant. M ≥ 0 is automatic. h ≥ -M outside B_R needs v ≥ M there: choose B and A so.
- **`tendsto_bergman`.** c ≠ 0 is derivable: `ne_zero_of_isMongeAmpereLimit` (`T2`, complete proof) from one sequence, which `exists_antitone` gives. With a = c_n/c, a∫χ₀dμeq ≥ 1-η > 0 gives a > 0, then a ≥ 1. Admissibility of (μ,φ): `of_isPolyONB`. Nothing is missing.
- **`diag_eq_bergmanFun`.** ≥: `bergmanFun_le` with M = K k x x, from `IsKernel.sq_le` for the real and imaginary parts. ≤: `sq_norm_le` for the polynomial K k x ·, whose square has integral K k x x (`IsKernel.diag_eq`). Every x ∈ ℝⁿ.
- **`IsEquilibriumMeasure` → `IsMongeAmpereLimit`.** Compiles (`test_monge`) with W = univ, uᵢ/2, constant c·(1/2)ⁿ, measure `μeq.map toCn`. `pluriGreen = siciak` by `Tendsto.limsup_eq`. The two copies of `toCn` and of `complexHessian` are equal by `rfl`; `hKr`, `hμr` hold (range toCn is closed).
- **A1-A7 of `optionA_check.md` in the Lean text**: A1, A2, A3, A4, A5, A6 satisfied (A4 through `HasLogGrowth.mono`). A7: the form ∃ k₀ i₀ is there, the statement needs correction 1.

# Names seen in the sources
- AnalysisToolkit v0.3.0, `CirclePolynomials.Basic`: `AnalysisToolkit.norm_eval_le_of_forall_circle`, `norm_eval_le_mul_pow_of_forall_circle`.
- Tau Ceti: `AnalyticOnNhd.log_norm_le_circleAverage_log_norm` (`Analysis.Complex.JensenFormula`), for `isSubmean_polyEnvelope`; `MvPolynomial.volume_setOfPred_eval_eq_zero`; `TauCeti.volume_preserving_complexToRealEuclidean`. `TauCeti.integral_cexp_neg_star_dotProduct_mulVec` (`Analysis.SpecialFunctions.Gaussian.Accretive.Basic`) is the Gaussian integral on `ι → ℂ`: A = Hᵀ, a = 0, `Matrix.PosDef.isStrictlyAccretive`, then `T5`. Its module has no `.olean` in the store (`scripts/build_tauceti_module`). The same for `MvPolynomial.eval_aeval_C_add_C_mul_X` (`RingTheory.MvPolynomial.LineRestriction`), restriction to a line.
- Mathlib: `MvPolynomial.aeval_natDegree_le`, `InnerProductSpace.volume_ball_of_dim_even` (asks `Nontrivial`: n ≥ 1).
- MR3805019, to copy: `exists_isCutoff`, `integral_comp_smul_of_norm_eq_one`, `mul_integral_le_of_levi_nonneg` (`Extremal/Hormander/Levi`); `IsLelong.exists_smoothing` (`Extremal/LeviForm`), nearly the proof of `exists_antitone`; `exists_jouk` (`Extremal/LowerBound`, private), ζ = (w+w⁻¹)/2.

# Not checked
- Derivations compiled in Lean: only those marked "Lean". Not compiled: the corrected Comparison, `tendsto_bergman`, `exists_isSmoothPsh_extension`, `diag_eq_bergmanFun`, `continuous_polyEnvelope_convex` without `hL`, `isAdmissible` without `hε`, and the three `sorry` of `test_final`.
- `comparison_false` shows that the hypotheses give `False`; that they can be satisfied (K = [-1,1], μ = dx, φ = 0) is by hand.
- Hessian, Piola (ref-A); (6) of A' (existence). The first scaffold (`infConv`, `exists_regularization`) is no longer in the branch and is not reported.
