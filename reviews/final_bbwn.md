# Final review of the theorem of Berman, Boucksom and Witt Nyström (case A)

Referee: helper refF of w1 (Opus 5.6), 25 Dec 2026. I wrote none of the files, proofs or texts under review.
Read at commit a108321, whose Lean files are those of 717b820, with the uncommitted README.md, NOTEBOOK.md, formalization.yaml and blueprint/. I ran no Lean.

**Verdict: the hypothesis is really discharged. No serious finding.** The mathematics and the statements need no change. Findings 1-3 should be corrected before the merge: a Lean header that is now false, a docstring that hides hypotheses, and a README that does not say where the theorem is narrower than the original.

| Point | Verdict |
|---|---|
| 1. Old hypothesis discharged, nothing put in its place | yes. The comparator accepted the 40 theorems (log of 16:54, later than all the Lean files) with only `propext`, `Quot.sound`, `Classical.choice` |
| 2. Statement of `tendsto_bergman` | right and not empty. The docstring omits hypotheses (finding 2) |
| 3. Honesty of the texts | good: "existence not proved" is said in all of them. One false leftover (1), one missing comparison with the Acta theorem (3), minor wording (4, 5) |
| 4. BLUEPRINT.md, QUALITY_PASS.md | the proof is the right one, but some constants and tools are out of date (6). One claim of QUALITY_PASS is wrong (7) |
| 5. Comparison.lean, Equilibrium.lean | read in full, they are the argument on paper. No step depends on a junk value |
| 6. Challenge file | self-contained and readable. Better docstrings would help (2) |

## What was checked

**1. Discharge.**
- `git diff 3233e34 -- PolyInterp` touches four files. In `Defs.lean` only the docstring of `BermanBoucksomWittNystrom` changed; the definition is the same, letter by letter.
- `scripts/check_statements.py 3233e34 --lib PolyInterp` reports three changed public statements: `theorem1`, `theoremC`, `eq_ballEquilibrium`. In each the only change is that `hBBN` is gone. Nothing was added.
- The new theorem has one hypothesis, `IsSmoothConvexDomain Ω`, and no `1 ≤ n`. `theorem1`, `theoremC` and `eq_ballEquilibrium` use it with `exists_sq_le`, which was already proved.
- Text search in both libraries: no `sorry`, `axiom`, `native_decide`, `implemented_by`, `opaque`, `set_option`, `run_cmd`, macro, notation or local instance. The only `instance` is `finiteDimensional_polySpace`, already there in 3233e34. `open scoped` in the new files: only Mathlib scopes. `Matrix.Norms.Operator` (Piola.lean:154) is inside a section with private lemmas.

**2. Statement.** The parentheses are right in all the integrals. `(Real.exp …: ℂ)` is the cast of the real exponential. `IsPolyONB` asks for N_k orthonormal polynomials in a space of dimension N_k (`card_idx`), so it is a basis. `polyEnvelope` is an `sSup` in ℝ; the junk value for an infinite envelope is excluded by `HasGrowthBound`.
The hypotheses can be satisfied. For K = toCn '' closure Ω and φ = 0, `bermanBoucksomWittNystrom` proves all of them except that μeq exists: compactness, K ⊂ ℝⁿ, μ(Kᶜ) = 0, `HasGrowthBound`, continuity, Bernstein-Markov, the bases. A measure μeq exists by Bedford and Taylor. The draft `scratch/refC2/T4.lean` claims a Lean proof of it: no `sorry` in the text, and standard axioms in `T4.out`. I read its statements, not its proofs.

**5. Proofs.** S1-S4 are right, with the signs and constants of the header: ε(2+κ)/t. The order of the choices is right: Cw, κ, κ', H, F before t; ε = t²; then φ', i₀, k₀. In Equilibrium, c ≠ 0 and a = n!/(πⁿc) ≥ 1 are derived, not assumed, and a ≥ 1 is used only where the integral is ≥ 0. Division by 0, `log 0`, empty `sSup` and non-integrable functions are treated explicitly. The only empty `sSup` is `siciak` for n = 0, where the value 0 is the right one.
I also read in full Defs, Envelope, Smoothing, Gram from line 295, most of ConvexBody, Mass and Bergman, and Convergence: no gap found.

## Findings

**1. (minor, but false: correct before the merge) `PolyInterp/Density/Convex.lean:14-16`** still calls the theorem a hypothesis. New text:
> Theorem 1 of the paper. The equilibrium measure enters only through the limit of the Bergman measures `(dim P_k)⁻¹ β_k dV`, which is a hypothesis here; `theorem1` obtains it from `IsSmoothConvexDomain.bermanBoucksomWittNystrom`. See `blueprint/G_density.md`.

This is the only leftover of this kind that I found in *.md, *.yaml, *.lean and blueprint/, apart from the old reports in `reviews/`.

**2. (minor) Docstrings of `Pluripotential/Equilibrium.lean`**, copied in `PolyInterpChallenge.lean:714-724`. That of `tendsto_bergman` (line 475) does not mention the weight, `HasGrowthBound`, or that "the equilibrium measure" is any measure with a property. A reader of the challenge file sees only this. New text:
> **Theorem of Berman, Boucksom and Witt Nyström** for a finite measure `μ` on a compact set `K ⊆ ℝⁿ ⊆ ℂⁿ` and a continuous weight `φ`. Hypotheses: the envelope of `φ` on `K` is finite, with logarithmic growth (`HasGrowthBound`), and continuous; `(μ, φ)` has the Bernstein–Markov property; `μeq` is a probability measure on `ℝⁿ` which is a multiple of the Monge–Ampère measure of the envelope (`IsMongeAmpereLimit`; that there is one is not proved here). Then the Bergman measures `N_k⁻¹ B_k μ`, where `N_k = #(Idx n k)` is the dimension of the polynomials of degree at most `k`, converge weakly to `μeq`.

For `HasGrowthBound` add: "Without it the supremum in `polyEnvelope` can be infinite, and then its value in Lean is `0`." For `HasBernsteinMarkov` add: "the constant grows more slowly than every exponential `e^{εk}`." Generate the challenge file again and repeat the comparator run after this change.

**3. (minor) README.md:39-41, relation with the Acta theorem.** The README says "big line bundles on compact complex manifolds", but not that the Lean theorem has more hypotheses. Theorem B of the paper (read in arXiv:0907.2820v1) is for every non-pluripolar compact set K and every continuous weight on K, without continuity of the envelope. New text for the bracket in line 39:
> their Theorem B is for a big line bundle on a compact complex manifold, any compact set `K` that is not pluripolar and any continuous weight on `K`

and at the end of line 41:
> This is less general than Theorem B: the line bundle is `O(1)` on `ℙⁿ` (polynomials), `K` is in `ℝⁿ`, and the extremal function is assumed to be finite and continuous. For the convex domains, with weight `0`, both properties are proved.

In line 42, and in NOTEBOOK.md:33, "not the one of the Acta paper" is right, but the common part should be said:
> It has in common with it the logarithm of the Gram determinant (Donaldson's functional `L_k`), its concavity, and the fact that its derivative is the Bergman measure.

**4. (minor) "There is no hypothesis from the literature" (README.md:14; the same in `Main.lean:19` and `formalization.yaml:65`).** This is true for theorems. But `theorem1`, `theoremC` and `eq_ballEquilibrium` are about a measure whose existence is a theorem of the literature. The yaml says it in the next sentence; the README only 29 lines below. New text for the README:
> No theorem of the literature is a hypothesis. The equilibrium measure in Theorems 1 and C is any measure with its defining property; that it exists (Bedford and Taylor) is not proved, see below.

Docstrings of `theorem1` (Main.lean:357) and `theoremC` (383), add: "`μeq` is any measure with the defining property of the equilibrium measure (`IsEquilibriumMeasure`); its existence is not proved."

**5. (minor) `PolyInterp/Density/Ball.lean:48`.** New text: "If the closed unit ball has an equilibrium measure (`IsEquilibriumMeasure`, Section 2.1 of the paper), it is `ballEquilibrium n`."

**6. (minor) `Pluripotential/BLUEPRINT.md` is out of date in these places.** The structure and the names of the public theorems are right.

| Line | Text | In Lean |
|---|---|---|
| 80 | S3 with 2ε | ε: φ' ≥ V+εℓ, so only the Bernstein-Markov factor remains |
| 82 (twice) | ε(3+κ)/t | ε(2+κ)/t |
| 81 | integrable because h has log growth, k large | \|h\| ≤ (kt)⁻¹e^{kth} + \|M\| (`integrable_mul_weighted`), for every k ≥ 1 for which both weights are admissible |
| 27 | Taylor expansion with o(r²) | two derivatives under the integral, then the second derivative test |
| 33-34, 38 | the version with permutations; `sum_det_updateRow_eq_trace_adjugate_mul` | only the short argument; `Matrix.fderiv_det_apply_adjugate` |
| 48 | b = sup‖H(f)‖; `trace_adj_mul_nonneg` | b = sup of the sum of the norms of the entries; `re_trace_adjugate_mul_nonneg` |
| 53 | `isSubmean` | `isSubmean_polyEnvelope` |
| Gram | Gram-Schmidt or G^{-1/2}; `ConvexOn.map_integral_le` | G = B*B, basis B⁻¹; Jensen proved from e^x ≥ 1+x (`exp_integral_mul_le`) |
| 71 | unitary diagonalization and Fubini | `TauCeti.integral_cexp_neg_star_dotProduct_mulVec` |
| 88 | `norm_eval_le_exp` twice | once |
| 92 | Λ ≥ ½ sup‖D²g‖ | Λ ≥ sup‖D²g‖; radii ρ = max r 1 and R = ρ+2 |
| 97 | "Compiled by referee B except three facts" | all proved: `isAdmissible_map`, `exists_extension_toCn`, `hasBernsteinMarkov_map` |
| 7-8, 22-23 | "route of w3", waves, riskiest | history of the work: remove, or move to the end |

The smoothing kernel (section Smoothing, line 58) is right: `Real.smoothTransition (r² - ‖ζ‖²)`, normalized. The file is linked in the README as the description of the proof, so correct at least lines 80-82.
`Pluripotential/BLUEPRINT_C.md:4` says "No Lean proof exists", and `reviews/statements_C.md` says that there is a draft without `sorry`. Put one status line in BLUEPRINT_C.md: "Not in the library; a draft was checked, see `reviews/statements_C.md`."

**7. (minor) `blueprint/QUALITY_PASS.md`.** Checked in the code: no proof over 100 lines (`long_proofs.py`, both libraries); every declaration of the new files has a docstring; the five library replacements are there (Piola:51-207, Hessian:295, Bergman:487, Envelope:69); the lemmas called unique are in the files named.
- Line 27, "No other public statement changed", is wrong. Against the tag `bbwn-reviewed-1` two statements were corrected (missing parentheses in `eventually_le_integral_bergman` and `exists_forall_le_integral_bergman`; as written the first was empty and the second false) and `IsSubmean.exists_antitone` was made stronger (`u i ≤ P + 1`). New text: "Also corrected after the review: parentheses in two statements, and `IsSubmean.exists_antitone` gives in addition `u i ≤ P + 1`. Nothing has changed since `bbwn-reviewed-2`."
- Line 8: now 40 theorems. Line 6: the 741 declarations are those of the first version.
- README.md:72, "one false statement was found": add "and one that said nothing".

**8. (minor) Small remains in the code.** No effect on correctness.
- `Equilibrium.lean:511`: `hN` proves again `cast_card_idx_pos` (Gram).
- `Bergman.lean:359`: the second conclusion of `exists_majorant` (`logWeight * G` integrable) is never used; without it `hG₁l`, `hG₂l` go away.

**9. (minor) `blueprint/README.md`, table**: there is no row for `Pluripotential/` and `Equilibrium/Convergence`. Add: `Pluripotential/BLUEPRINT.md` | `Pluripotential/*`, `Equilibrium/Convergence` | convergence to the equilibrium measure (Section 2.1) | A, E. Add it also to "Uses" of G. README.md:47: add that the definitions of the general theorem are in `Pluripotential/Defs.lean`, `HasGrowthBound` in Envelope, `HasBernsteinMarkov` in Comparison and `IsMongeAmpereLimit` in Equilibrium.

## Challenge file
Lines 556-765 contain every definition that the two new statements need, and import only Mathlib. `toCn` and `complexHessian` appear twice (PolyInterp, Pluripotential) with the same text. The `run_cmd` blocks are explained in the header. A reader has to trust that the property `IsMongeAmpereLimit` characterizes the Monge-Ampère measure; finding 2 says it in the docstring.

## Placeholders
@FINALREF@: "A last independent agent read the final state (`final_bbwn.md`): no serious finding." Add "its corrections are made" only when they are. @LINT@: I have no data.

## Not checked
- No Lean run of mine: that everything compiles and the axioms rest on `comparator/last_run.log`. The claims on warnings and `#lint` are not checked.
- Read only in part: Hessian (lines 270-529 and the statements), Piola (up to line 300 and the statements), Gram before line 295 (statements), the proof of `norm_eval_joukowski_le`.
- The proofs of `scratch/refC2/T4.lean`; that the defining property determines the measure for general K; the paper versions of the statements outside this theorem (`rv4_final.md`).
- The published version of the Acta paper: I read the introduction of arXiv v1. Working times in formalization.yaml.
