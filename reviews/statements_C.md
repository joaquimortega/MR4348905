# Statements of BLUEPRINT_C (C1-C17): report of the independent referee

Referee: helper refC2 of w1 (Opus 5.6), 25 Dec 2026. Not the author of BLUEPRINT_C.md, of existence_check.md or of the Lean files.
Read at commit 7903e56. The branch moved while I worked (c177586, f325ca5); the final Lean run is with the build of f325ca5, with uncommitted edits of others in the tree.

**Verdict: the 17 statements are true and the proofs are complete. No false statement, no gap.**
This is not only a reading. I wrote out the proofs in Lean along the blueprint: `scratch/refC2/T4.lean`, about 610 lines with the statements, elaborates without `sorry`, and
`exists_isEquilibriumMeasure`, `IsSmoothConvexDomain.exists_isEquilibriumMeasure`, `isEquilibriumMeasure_unique`, `isEquilibriumMeasure_ballEquilibrium`, `exists_mongeAmpereMeasure` depend only on `propext, Classical.choice, Quot.sound`.
It is a draft, not a finished module: see "How to use the draft".

The statements in T4 are compared by script with the text of the blueprint (up to white space). Equal, except: `IsSmoothPshOn` has no `@[expose]` and no docstring; C11, C12 have K, φ as binders in place of `variable`; C16 has no `hn`; C13 has no Lean text in the blueprint.

| | Statement | Verdict | Remarks |
|---|---|---|---|
| C1 | `posSemidef_complexHessian_regularizedMax` | true, proved | |
| C2 | `IsSmoothPsh.comp_sub` | true, proved | |
| C3 | `logWeight_sub_le`, `IsSmoothPshOn` | true, proved | the definition is the condition of `IsEquilibriumMeasure` by `Iff.rfl` (tested) |
| C4 | `exists_isSmoothPsh_eqOn_closedBall` | true, proved | M < 0: no w satisfies the hypothesis, L exists all the same |
| C5 | `exists_forall_abs_integral_maDensity_sub_le` | true, proved | |
| C6 | `tendsto_integral_maDensity_sub_of_ball` | true, proved | `hV` is redundant (it follows from `hu`, `huV`); harmless |
| C7 | `tendsto_integral_maDensity_sub` | true, proved | same remark; f = 0 and W = ∅ are the case N = 0 |
| C8 | `IsSmoothPsh.integral_maDensity_eq_one` | true, proved | n = 0 included |
| C9 | `exists_subseq_tendsto_integral_maDensity` | true, proved | |
| C10 | `exists_isSmoothPsh_eq_zero` | true, proved | r ≤ 0 included; two traps below |
| C11 | `measure_compl_range_toCn_eq_zero` | true, proved | K = ∅ is excluded by `HasGrowthBound` |
| C12 | `exists_mongeAmpereMeasure` | true, proved | |
| C13 | no Lean text in the blueprint | true, proved | text below |
| C14 | `exists_isEquilibriumMeasure` | true, proved | |
| C15 | `IsSmoothConvexDomain.exists_isEquilibriumMeasure` | true, proved | n = 0 included |
| C16 | `IsSmoothConvexDomain.isEquilibriumMeasure_unique` | true, proved without `hn` | drop `hn` |
| C17 | `isEquilibriumMeasure_ballEquilibrium` | true, proved | |

# Corrections, in order of importance

None is about the truth of a statement.

**1. List of declarations to make public** ("Changes in the present files"). It is out of date since f325ca5: `reCn`, `imCn`, `reCn_toCn`, `imCn_toCn`, `continuous_toCn` are already public. Still private and needed:
- Equilibrium.lean: `norm_toCn`, `norm_imCn_le`, `isSmoothPsh_comp_reCn_add` (for C10, C11);
- Convergence.lean: `isAdmissible_map`, `hasBernsteinMarkov_map` (for C14, C15). `PolyInterp.continuous_toCn` no longer exists there.
No other declaration of the project has these names (grep), so there is no clash of the kind that happened in ConvexBody.

**2. C10: "Im z = 0, z = toCn (Re z)" has no lemma in the blueprint.** `reCn` and `imCn` are not `@[expose]`, so another module cannot unfold them. Use `toCn_reCn_add_I_smul`, public since f325ca5:
```lean
    have h1 : imCn z = 0 := by simpa using hz0
    have h2 : toCn (0 : Rn n) = 0 := by ext i; simp [toCn]
    exact ⟨reCn z, by simpa [h1, h2] using toCn_reCn_add_I_smul z⟩
```
Second trap: for g = 0 the bound of the second derivative is the goal `‖0‖ ≤ 1`, and neither `simp` nor `norm_zero` closes it; `ContinuousLinearMap.opNorm_zero.le.trans zero_le_one` does.

**3. C16: drop `hn`.** New text:
```lean
theorem IsSmoothConvexDomain.isEquilibriumMeasure_unique {Ω : Set (Rn n)}
    (hΩ : IsSmoothConvexDomain Ω) {μ₁ μ₂ : Measure (Rn n)}
    (h₁ : IsEquilibriumMeasure (closure Ω) μ₁) (h₂ : IsEquilibriumMeasure (closure Ω) μ₂) :
    μ₁ = μ₂
```

**4. C13: the text that was missing.**
```lean
private theorem IsSmoothConvexDomain.exists_sq_le' {Ω : Set (Rn n)} (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C N : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ x ∈ Ω,
      p x ^ 2 ≤ C * (k : ℝ) ^ N * ∫ y in Ω, p y ^ 2
```

**5. Optional, on paper only.** Uniqueness holds for every compact L with interior points and `Continuous (siciak L)`, without the Bernstein-Markov property and without the theorem of BBWN: with W = univ and u_i = v_i/2 (`IsSubmean.exists_antitone`), c₂∫f∘toCn dμ₁ = c₁∫f∘toCn dμ₂ for all f ∈ C_c(ℂⁿ); so c₂μ₁ = c₁μ₂, and the masses give c₁ = c₂. Not written in Lean.

# The proofs, with constants

**C4.** M₁ = |M|, γ = log(1+R²)-log(1+r²) > 0 since 0 < r < R, L = (2M₁+3)/γ, A = L log(1+r²)+M₁+1, λ = Lℓ(z-a)-A. L and A depend on r, R, M only.
|z-a| ≤ r: λ ≤ -M₁-1, so w-λ ≥ 1 and g = λ+(w-λ) = w. |z-a| ≥ R: λ ≥ Lγ-M₁-1 = M₁+2, so w-λ ≤ -2 on the sphere.
Smooth and psh: |z-a| < R by C1 with w `ContDiffAt` on the open W; near the sphere w-λ < -1 on a neighbourhood (w is continuous at the points of the sphere because they are in W), so g = λ; outside g = λ.
g ≥ w in the open ball by θ(s) ≥ s, on the sphere by λ ≥ M₁+2; outside g = λ ≥ M. Growth: constant max(sup over the ball of |g|, L log(2+2|a|²)-A).

**C5.** η = ε/(4(Lⁿ+1)), δ = ε/(2(C+1)): ε/4 + ε/4 + Cδ ≤ ε. For n = 0 or L = 0 nothing changes (Lⁿ+1 > 0).

**C6.** M = sup_{B̄(a,R)}|V|+1, L from C4 before ε. For j large |u_j-V| < min(1, δ/2) on B̄(a,R). f D_{u_j} = f D_{û_j} at every point: in supp f ⊂ B(a,r) by equality of germs, elsewhere f = 0. So the junk of u_j outside W does not enter, and the integrability is that of a continuous function with compact support.

**C7.** `elim_finite_subcover`, `Finset.equivFin`, ψ_m of `exists_continuous_sum_one_of_isOpen_isCompact`; tsupport(ψ_m f) ⊂ tsupport ψ_m ⊂ B(a_m, R_m/2). For j large all the pieces are integrable (`eventually_all` on `Fin N`), the integrals split, `tendsto_finsetSum`.

**C9.** P_i(A) = ofReal ∫_A D_{u_i}; P_i(B̄(0,R)ᶜ) ≤ P_i(B(0,R)ᶜ) = ofReal(1-∫_{B(0,R)}D_{u_i}) ≤ ofReal η. This form avoids the subtraction in ℝ≥0∞. Compactness is in `ProbabilityMeasure`, so the limit has mass 1. `FirstCountableTopology (ProbabilityMeasure (Cn n))` is found for a variable n (tested).

**C10, C11.** ρ = max r 1, M = (ρ+1)². In C11 r = max r_K (N+1) > 0; `exists_forall_le_integral_bergman` with M = 0 gives ∫χh D_{u_i} ≤ δ for i ≥ i₀, because ∫h B_k dμ = 0 (h = 0 on K, μ(Kᶜ) = 0). All its hypotheses are available, and none is about an equilibrium measure: no circularity.

**C14.** `polyEnvelope = 2 * siciak`, so the functions 2u_j are used in C12. maDensity(2u) = (n!/πⁿ)2ⁿ det H(u) everywhere, also at the junk points. c = 2ⁿn!/πⁿ > 0 is chosen before W, u, f, as the definition asks. `pluriGreen L z = siciak L z` by continuity.

# Names quoted
All exist with the hypotheses that are available: they are used in T4, which elaborates. `Measure.isProbabilityMeasure_map` does not exist; the blueprint has the right name, `isProbabilityMeasure_map_iff`.

# Numerical test
`scratch/refC2/square.py`, n = 2, L = [-1,1]² (compact, interior points, continuous siciak), W = ℂ², u = (1/p) log(e^{p g_ε(z₁)}+e^{p g_ε(z₂)}), smooth, psh, decreasing to siciak L. c∫f det H(u) with c = 2ⁿn!/πⁿ = 8/π²; the limit should be the product of two arcsine laws.

| p, ε | f = 1 | x₁² | x₁²x₂² | x₁⁴ | y₁² |
|---|---|---|---|---|---|
| 5, 0.1 | 1.0000 | 0.5736 | 0.4168 | 0.6588 | 0.0756 |
| 10, 0.05 | 1.0000 | 0.5244 | 0.3045 | 0.4573 | 0.0248 |
| 20, 0.02 | 1.0000 | 0.5059 | 0.2624 | 0.3919 | 0.0060 |
| 40, 0.01 | 1.0000 | 0.5020 | 0.2541 | 0.3802 | 0.0020 |
| expected | 1 | 0.5 | 0.25 | 0.375 | 0 |

(f is cut off at |x₁|, |y₁| < 4, and the same for z₂.) This confirms c, the factor 1/2 between siciak and polyEnvelope, and that the limit is carried by ℝⁿ.

# How to use the draft
`scratch/refC2/T4.lean` is an ordinary file, not a `module`. To do when it is split into Localization.lean, Existence.lean and PolyInterp/Equilibrium/Existence.lean:
- C1 and C2 go to Hessian.lean, and `regularizedMax` becomes a corollary of C1 (not tested);
- replace the two `open private` by the changes of point 1; add `@[expose]`, docstrings, imports;
- C10: keep only the second alternative of `first`; lines longer than 100 characters, one unused `hM₁`, one `.2` on a subtype (warnings in T4.out).

# Not checked
- The draft as `module` files, and the linters on them. The proofs are as I wrote them, without a quality pass.
- The remarks of the blueprint under "What is not covered" (a general compact L; the two proofs of 9.7 for the Bernstein-Markov property).
- The proofs in the existing files: I read the statements; `#print axioms` covers them (no `sorry`).
- C17 for n = 0: true on paper (both sides are the Dirac mass), not in Lean, because `eq_ballEquilibrium` has `1 ≤ n`.
