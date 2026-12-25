# Final review of goal C: existence and uniqueness of the equilibrium measure (commit 2f0724b)

Referee: independent of the authors of the proof and of the Lean text. The earlier reviews (`existence_check.md`, `statements_C.md`) and `BLUEPRINT_C.md` were not opened; I only saw status lines about them (for example "correct") in searches of `STATE.md` and in the diff.

## Verdict

**The claim is correct.** At 2f0724b it is proved, with no literature hypothesis and only the axioms `propext`, `Classical.choice`, `Quot.sound`, that every smooth bounded convex domain of `ℝⁿ` (all `n`, also `n = 0`) has exactly one equilibrium measure in the sense of `IsEquilibriumMeasure`, and that for `n ≥ 1` it is `ballEquilibrium n` for the closed unit ball. For these sets the definition is the right one. No serious finding.

## Serious findings

None.

## Minor findings

1. **`IsEquilibriumMeasure` degenerates for some pluripolar sets; the docstring says "the compact set `L`" without restriction.** (Argument on paper, not checked in Lean.) Take `L = [-1,1] × {0} ⊂ ℝ²`. For `z₂ ≠ 0` the polynomials `M z₂` make the set in `siciak` unbounded, so `siciak L z = 0` (junk value of `sSup`). For `z₂ = 0` it is the Green function `g(z₁)` of `[-1,1]`. So `pluriGreen L` is `g(z₁)` on the line `z₂ = 0` and `0` elsewhere. If `W` is open and meets that line, it has a point of it with `g > 0`; smooth psh `u_j` that decrease to `pluriGreen L` on `W` would give, by the mean value inequality on small balls and dominated convergence, `g ≤ 0` there. So there is no such sequence and the condition for `W` is empty. If `W` does not meet the line, `u_j` decreases to `0`, the densities tend to `0`, and the condition says only `μ(W ∩ ℝ²) = 0`. Therefore **every** probability measure on `ℝ × {0}` satisfies `IsEquilibriumMeasure L`, and uniqueness is false. This touches no theorem: all of them have `L = closure Ω`, or `(interior L).Nonempty`. For compact `L` that is not pluripolar the definition is correct (see below). Proposal: in the docstring, "of the compact set `L ⊆ ℝⁿ ⊆ ℂⁿ`, not pluripolar (for example with interior points)", and one sentence that for pluripolar `L` it has no meaning.
2. **Superfluous hypotheses (harmless).**
   - `isEquilibriumMeasure_ballEquilibrium (hn : 1 ≤ n)`: true also for `n = 0` (`RefG.ball_zero`, checked in Lean).
   - `exists_isEquilibriumMeasure`: `hμ : IsAdmissible μ` can be `IsFiniteMeasure μ`. The support is given by `hL`, `hμL`; and `∫p² = 0` gives `p = 0` on `L` by `hBM`, hence `p = 0` by `hi`.
   - `exists_mongeAmpereMeasure`: `hadm` follows from the other hypotheses in the same way (`p = 0` on `K`, `p ≠ 0` contradicts `hgr`).
   - If `hμ` is weakened in this way, `hi` must stay: a finite `L` with the counting measure satisfies all the other hypotheses (`siciak L = 0` by the junk value, so continuous) and has no equilibrium measure (`n ≥ 1`). In the present statement finite sets are already excluded by `hμ`; I did not decide whether `hi` could be dropped there.
   - The Bernstein–Markov measure is needed by the method (measure carried by `ℝⁿ`), not by the result.
3. **There is no statement of the form `∃! μeq, IsEquilibriumMeasure (closure Ω) μeq`.** The two theorems give it in one line (`RefG.claim`). It would be the most readable form of the claim. Optional.
4. **`exists_mongeAmpereMeasure` says that `m` is carried by `ℝⁿ`, not by `K`.** The docstrings say the same, so nothing is wrong; do not write "a measure on `K`" in the texts.
5. **Texts that say more than has been done yet**, in the uncommitted versions that I saw during the review: README and formalization.yaml say that `lake comparator` accepts 43 theorems, but `comparator/last_run.log` was still the run with 40. Run it before the commit. `#lint` "759 declarations of `PolyInterp` and 279 of `Pluripotential`" is the count before this commit; to be counted again.

## Sentences that are wrong now (text at 2f0724b)

| File | Text | What must be said |
|---|---|---|
| README, "What is proved" | "any measure with its defining property; that it exists (Bedford and Taylor) is not proved, see below" | exactly one exists for the convex domains |
| README, section on BBWN | "**Not proved**: that the equilibrium measure exists (Bedford and Taylor). The theorems are about any measure with the defining property" | proved for the convex domains; the general theorem of Bedford and Taylor is not |
| README, same item | "`eq_ballEquilibrium` says that it is the equilibrium measure if there is one" | delete "if there is one"; cite `isEquilibriumMeasure_ballEquilibrium` |
| README, table | no row for the three theorems | add it |
| README, Checks | "The 40 main theorems", "accepts the 40 theorems", numbers of `#lint` | new numbers, after the run |
| NOTEBOOK, "The equilibrium measure" | "That the equilibrium measure exists (Bedford and Taylor) is not proved: it is defined by a property, and the theorems are about any measure with it"; "that it is the equilibrium measure, if there is one, is `eq_ballEquilibrium`" | as above |
| formalization.yaml, scope | "that a measure with this property exists (Bedford and Taylor) is not proved"; 38 and 11 files; "40 main theorems" | 39 files (18249 lines) and 13 files (5942 lines); 43 after the run |
| formalization.yaml, notes | "any measure with the defining property IsEquilibriumMeasure, whose existence is not proved" | proved to exist and to be unique |
| `PolyInterp/Defs.lean`, `IsEquilibriumMeasure` | "The existence of the equilibrium measure (Bedford and Taylor) is not proved here." | proved for the convex domains; see also finding 1 |
| `PolyInterp/Main.lean`, `theorem1` | "its existence is not proved" | there is exactly one |
| `PolyInterp/Main.lean`, **`theoremC`** | "its existence is not proved" | the same. **Not yet corrected in the version that I saw** |
| `PolyInterp/Main.lean`, header | "the equilibrium measure of the ball and of a convex domain (`eq_ballEquilibrium`, `IsSmoothConvexDomain.exists_limit_bounds`)" | not wrong; add the new theorems |
| `PolyInterp/Density/Ball.lean`, `eq_ballEquilibrium` | "If the closed unit ball has an equilibrium measure …, it is `ballEquilibrium n`" | not false; it has one |
| `Pluripotential/Equilibrium.lean`, `tendsto_bergman` | "that there is one is not proved here" | `exists_mongeAmpereMeasure` |
| `PolyInterpChallenge.lean` | the same sentences in `IsEquilibriumMeasure`, `tendsto_bergman`, `theorem1`, `theoremC` | generate it again after the docstrings are final |
| `Pluripotential/BLUEPRINT.md`, Status | "except that part (6), existence (goal C), was not checked" | checked and formalized: `BLUEPRINT_C.md` |
| `Pluripotential/BLUEPRINT_C.md`, beginning | "It is not in the library yet" | implemented |

Several of these were already corrected in the worktree, not committed, when I looked. Still right: "There is no Bedford–Taylor theory, no energy functional" (the existence proof uses neither).

## What was checked, and how

**1. The definition.**
- `siciak`: with `d = deg p ≥ 1`, `log⁺|p|/d`, complex polynomials, `|p| ≤ 1` on `L`: the Siciak extremal function. If `L` is not pluripolar the supremum is finite and locally bounded, so `sSup` and the real `limsup` have no junk value; `𝓝 z` contains `z`, so `limsup` is the usc regularization. `Real.log 0 = 0` is harmless under `log⁺`.
- `complexHessian`: `¼(∂x+∂y terms) + (i/4)(D(eᵢ,ieⱼ) - D(ieᵢ,eⱼ))` is `∂²u/∂zᵢ∂z̄ⱼ`. The matrix is Hermitian and `det.re` is the determinant.
- The integral: `f = 0` outside `tsupport f ⊆ W`, so the values of `fderiv` outside `W` do not matter; the integrand is continuous with compact support, so integrable; the parentheses are right (`c * ∫ z, (f z * det.re)`).
- Not empty for the sets of the theorems: smooth psh functions on all `ℂⁿ` decrease to the envelope (`IsSubmean.exists_antitone`), so the condition with `W = ℂⁿ` determines `c⁻¹μ`, and the mass 1 determines `c`. "Every sequence, every open `W`", with one `c` for all, is the strong form; as a hypothesis (`theorem1`, `theoremC`) this could be suspicious, but existence now shows that it can be satisfied. For compact `L` not pluripolar, Bedford–Taylor convergence and convolution show that the definition is the usual measure.
- `n = 0`: `ℂ⁰` is a point, `det = 1`, `siciak = 0` (empty set), the measure is the Dirac mass. Correct.

**2. Constants.** `polyEnvelope = 2 · siciak` (`|p|² ≤ e^{mφ}`, `log|p|²`), so `det` has the factor `2ⁿ`; `maDensity` has `n!/πⁿ`, because `det ∂∂̄ log(1+|z|²) = (1+|z|²)^{-(n+1)}` has integral `πⁿ/n!`. Total `c = 2ⁿ n!/πⁿ`; for `n = 1` it is `(2/π)(Δu/4) = Δu/2π`. Correct.

**3. Statements.** The definitions and the claim were written again from zero with all the types explicit (`scratch/refG/A.lean`: `ℝ`-valued constants, `ContDiffOn ℝ ∞`, `≤` in place of `Antitone`, parentheses around the integrals, the hypotheses on `Ω` one by one). Lean accepts the equivalence with the definition of the repository, and `∃!` for `closure Ω`. So there is no hidden hypothesis, coercion or binder type. The hypotheses of `exists_isEquilibriumMeasure` can be satisfied: `IsSmoothConvexDomain.exists_isEquilibriumMeasure` does it for all the convex domains (and the ball is one).

**4. The mathematics**, read step by step:
- *Gluing.* `v = L·ℓ(z-a) - A` is `≤ -M₁-1` for `|z-a| ≤ r` and `≥ M₁+2` for `|z-a| ≥ R`, with `Lγ = 2M₁+3`; `θ(s) = s` for `s ≥ 1`, `0` for `s ≤ -1`. The function equals `w` in the small ball and `v` near and outside the sphere. The Hessian of the regularized maximum is computed at a point with `C²` germs only (the change in `Hessian.lean`): `(1-θ')H_v + θ'H_w + θ''|∂(w-v)|² ≥ 0`. `w` is never used outside `W`.
- *Uniformity.* `L` is chosen before `w`, and depends on `r, R, M`. The additive constant in `HasLogGrowth L g` depends on `w`, but the mass bound `Lⁿ` does not contain it, so the `δ` of `exists_forall_abs_integral_maDensity_sub_le` depends only on `f, L, ε`. This is the critical point, and it is right. `M = sup|V| + 1` bounds `u_j` for large `j` only; that is enough.
- *Partition of unity.* Finite cover by balls of half radius, `f = Σψ_m f`, support of `ψ_m f` in the ball; the splitting of the integral uses the integrability of each term, given for large `j`. Right.
- *Prokhorov.* The masses are exactly 1 (upper bound by growth 1, lower bound by `exists_le_setIntegral_maDensity`), the radius of the lower bound is uniform in `i`, so the sequence is tight; the limit is a probability.
- *Carried by `ℝⁿ`.* `h ≥ 0` is psh, of logarithmic growth, equal to `|Im z|²` in a ball that contains `K`. The comparison with the Bergman measures (`M = 0`) gives `∫χh dm ≤ δ`, since `h = 0` on `K`. So `m` has no mass where `|z| ≤ N`, `Im z ≠ 0`, for all `N`. The integrals are of continuous functions with compact support. Right; Bernstein–Markov is used only here.
- *Dini.* Decreasing continuous functions on `W` with a continuous limit converge locally uniformly on `W`. The continuity of `V` is used and proved (`continuous_polyEnvelope_convex`).
- *Uniqueness.* Both measures are limits of the same Bergman measures; finite measures with the same integrals on `C_c` are equal. No circle: `bermanBoucksomWittNystrom` does not use existence.
- *Ball.* Uniqueness in the form `eq_ballEquilibrium`, and existence. `(1-|x|²)^{-1/2}` is the known density.

**5. The code.** No `sorry` (except in `PolyInterpChallenge.lean`, as intended), `axiom`, `native_decide`, `set_option`, `unsafe`, macro, notation, local instance or `implemented_by` in `PolyInterp/`, `Pluripotential/`. Axioms of the seven theorems (five of the claim, `tendsto_integral_maDensity_sub`, `exists_isSmoothPsh_eqOn_closedBall`): the standard three. The other changes of the commit: five private lemmas are public now (`norm_toCn`, `norm_imCn_le`, `isSmoothPsh_comp_reCn_add`, `isAdmissible_map`, `hasBernsteinMarkov_map`), and in `Hessian.lean` the regularized maximum has a version at a point, from which the old statement follows unchanged, and there is the new `IsSmoothPsh.comp_sub`.

**Limits of this review.** Read in full: `Localization`, `Existence` (both), `Convergence`, `Mass`, `Smoothing`, `Equilibrium` (all but the first lines of some headers), the diff of `Hessian`. Of `Envelope`, `Comparison`, `ConvexBody` I read only the first lines of the declarations, the definitions `HasGrowthBound`, `HasBernsteinMarkov`, and the full statement of `exists_forall_le_integral_bergman`. `Bergman`, `Gram`, `Piola` were not opened (only the search for suspicious keywords). For all these I rely on Lean and the axiom check. I did no build of my own: the check used the compiled files of the worktree (18:08, after the commit). The comparator was not run.
