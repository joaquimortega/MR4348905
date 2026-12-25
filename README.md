# Formalization of Antezana, Marzo and Ortega-Cerdà, *Necessary conditions for interpolation by multivariate polynomials* (2021)

A Lean 4 / Mathlib formalization of

> J. Antezana, J. Marzo, J. Ortega-Cerdà, *Necessary conditions for interpolation by multivariate polynomials*, Comput. Methods Funct. Theory **21** (2021), 831–849. [doi:10.1007/s40315-021-00410-8](https://doi.org/10.1007/s40315-021-00410-8). MR4348905.

Page numbers are those of the journal. The formalization was directed by one of the authors.

Let `Ω ⊂ ℝⁿ` be a smooth bounded convex domain and `P_k` the polynomials of degree at most `k`, with the norm of `L²(Ω)`. The paper gives necessary conditions for a sequence of finite sets `Λ_k` to be interpolating for `P_k`: separation, a Carleson condition, and a density condition with the
equilibrium measure of `Ω`. For the ball the same is proved with the weights `(1-|x|²)^{a-1/2}`, `a ≥ 0`. In dimension `n > 1` it is also proved that `P_k` has no orthogonal basis of reproducing kernels if `k` is big enough.

## What is proved

All the numbered results of the paper, with complete proofs: no `sorry`, and no axioms beyond `propext`, `Classical.choice`, `Quot.sound`. No theorem of the literature is a hypothesis. The equilibrium measure in Theorems 1 and C is defined by a property; it is proved that every smooth bounded convex domain has exactly one, see below. The results that the paper quotes are proved too:
the localized kernels of Petrushev and Xu (Theorem A, Lemma B), the volumes of the anisotropic balls (Dai and Xu), the density of sampling sequences (Berman and Ortega-Cerdà), Fuglede's theorem on orthogonal exponentials in the ball, the limits of the kernels of the ball (Bos; Kroó and Lubinsky), and the convergence of the Bergman measures to the equilibrium measure (Berman, Boucksom and Witt Nyström) for the convex domains; see below.

| Paper | Lean (namespace `PolyInterp`) | File |
|---|---|---|
| Theorem 1: density of interpolating sequences in convex domains | `theorem1`, `theorem1_of_bergmanConvergence` | `Main.lean` |
| Theorem 2: no orthogonal bases of reproducing kernels, `n > 1`; the Remark after its proof | `theorem2`; `not_forall_exists_le_ncard` | `Main.lean`; `Orthogonal/Basis.lean` |
| Section 2.2: anisotropic distances | `IsSmoothConvexDomain.isAnisotropicDist_gluedDist`, `isAnisotropicDist_ballDist` | `Domain/Riemannian.lean` |
| Theorem 3, Proposition 4: size of the kernels on the diagonal | `theorem3`, `proposition4`, `proposition4_sphere` | `Main.lean` |
| Theorem A, Lemma B (Petrushev, Xu) | `theoremA`, `lemmaB` | `Main.lean` |
| Kernels; interpolating sequences and the Riesz–Fischer property | `IsAdmissible.exists_isPolyKernel`, `IsRieszFischer.exists_interpolant`, `isRieszFischer_of_interpolant`, `bessel_iff` | `Hilbert/` |
| Theorem 5: separation; the same in the ball | `theorem5`, `IsRieszFischer.exists_separated_ball` | `Main.lean`, `Ball/Carleson.lean` |
| Theorems 6, 7: Carleson measures | `theorem6`, `theorem7` | `Main.lean` |
| (3.8): volumes of the anisotropic balls | `exists_ballMeasure_distBall_bounds` | `Ball/Volume.lean` |
| Theorem C (Berman, Ortega-Cerdà): sampling sequences | `theoremC`, `theoremC_of_bergmanConvergence` | `Main.lean` |
| Theorem 8 and its Remark; complete interpolating sequences | `theorem8`, `theorem8_sampling`, `theorem8_interpolating`, `theorem8_distBall`, `tendsto_of_isSampling_of_isInterpolating` | `Main.lean` |
| Theorem D (Fuglede) | `theoremD`, `theoremD_bessel` | `Main.lean` |
| Propositions 9, 10 | `proposition9`, `proposition10` | `Main.lean` |
| The limit of the kernels at the centre of the ball | `tendsto_kernel_div` | `Ball/Universality.lean` |
| Equilibrium measure of the ball as a limit; bounds in convex domains | `bergmanConvergence_ball`, `eq_ballEquilibrium`; `IsSmoothConvexDomain.exists_limit_bounds` | `Ball/Asymptotics.lean`, `Density/` |
| Convergence to the equilibrium measure (Berman, Boucksom, Witt Nyström): convex domains; compact sets of `ℝⁿ` with a weight | `IsSmoothConvexDomain.bermanBoucksomWittNystrom`; `Pluripotential.tendsto_bergman` | `Equilibrium/Convergence.lean`; `Pluripotential/Equilibrium.lean` |
| Existence and uniqueness of the equilibrium measure of a convex domain; that of the ball | `IsSmoothConvexDomain.exists_isEquilibriumMeasure`, `IsSmoothConvexDomain.isEquilibriumMeasure_unique`, `isEquilibriumMeasure_ballEquilibrium` | `Equilibrium/Existence.lean` |
| Examples: dimension 1; the counterexample to "any open set" | `isOrthogonalKernelBasis_line`, `exists_isInterpolating_of_separated`, `exists_isOpen_lt_limsup` | `Examples/` |

## The theorem of Berman, Boucksom and Witt Nyström

If a Bernstein–Markov inequality holds in `Ω`, the measures `K_k(x,x)dx / dim P_k` converge to the equilibrium measure of `Ω` (R. Berman, S. Boucksom and D. Witt Nyström, *Fekete points and convergence towards equilibrium measures on complex manifolds*, Acta Math. 207 (2011), 1–27; their Theorem B is for a big line bundle on a compact complex manifold, any compact set `K` that is not pluripolar and any continuous weight on `K`). Theorems 1 and C and `eq_ballEquilibrium` use it. It was a hypothesis in the first version of this repository, and is now proved for the convex domains (`IsSmoothConvexDomain.bermanBoucksomWittNystrom`).

- **General statement**: `Pluripotential.tendsto_bergman`, for a finite measure on a compact set `K ⊂ ℝⁿ ⊂ ℂⁿ` with a continuous weight, if the weighted extremal function of `K` is continuous on `ℂⁿ` and the Bernstein–Markov property holds. This is less general than Theorem B: the line bundle is `O(1)` on `ℙⁿ` (polynomials), `K` is in `ℝⁿ`, and the extremal function is assumed to be finite and continuous. For the convex domains, with weight `0`, both properties are proved.
- **The proof** is not the one of the Acta paper. The equilibrium measure is defined here by the limits of the Monge–Ampère measures of all the decreasing sequences of smooth plurisubharmonic functions, so only smooth functions are needed: the Gram determinants of the measure are compared with those of smooth plurisubharmonic weights on `ℂⁿ`, whose Bergman functions are bounded by the Monge–Ampère density (Berman's local estimate), and the total mass closes the inequalities. There is no Bedford–Taylor theory, no energy functional and no regularity theorem for envelopes. What the two proofs have in common is the logarithm of the Gram determinant (Donaldson's functional `L_k`), its concavity, and the fact that its derivative is the Bergman measure. Details: [`Pluripotential/BLUEPRINT.md`](Pluripotential/BLUEPRINT.md).
- **Existence of the equilibrium measure.** The equilibrium measure is defined by the property `IsEquilibriumMeasure`. For the smooth bounded convex domains there is exactly one measure with it. More generally, `Pluripotential.exists_mongeAmpereMeasure` gives the Monge–Ampère measure of the weighted extremal function under the hypotheses of `tendsto_bergman`: the densities of smooth plurisubharmonic approximations are tight probabilities, and by a gluing argument the limit does not depend on the approximation ([`Pluripotential/BLUEPRINT_C.md`](Pluripotential/BLUEPRINT_C.md)). The general theorem of Bedford and Taylor, for all locally bounded plurisubharmonic functions, is not proved. `theorem1_of_bergmanConvergence` and `theoremC_of_bergmanConvergence` do not mention it: there the measure is any limit of the measures `K_k(x,x)dx / dim P_k`. For the ball this limit is the explicit density `c(1-|x|²)^{-1/2}`; Theorem 8 is stated for it, and `isEquilibriumMeasure_ballEquilibrium` and `eq_ballEquilibrium` say that it is the equilibrium measure of the ball.

## Statements

- The definitions of the general theorem on Bergman measures are in `Pluripotential/Defs.lean`, `HasGrowthBound` in `Envelope`, `HasBernsteinMarkov` in `Comparison` and `IsMongeAmpereLimit` in `Equilibrium`. Those of the paper are in [`PolyInterp/Defs.lean`](PolyInterp/Defs.lean) and use Mathlib only; `IsAdmissible` (`Hilbert/PolySpace.lean`) and `height` (`Ball/Average.lean`) are defined where they are used, and the Jacobi polynomials are those of Tau Ceti.
- A smooth convex domain is a nonempty bounded convex set `{σ < 0}` with `σ` of class `C^∞` on `ℝⁿ` and `∇σ ≠ 0` where `σ = 0`.
- The kernels, interpolating and sampling sequences and Carleson measures are defined for the spaces `P_k ⊂ L²(μ)`; Definitions 1–3 ask for the inequalities for `k ≥ 1`.
- The theorems on convex domains are proved for every distance comparable to `|x-y| + |√d(x,∂Ω) - √d(y,∂Ω)|`; the distances of Section 2.2 have this property.
- **Theorem 8 for interpolating sequences** is stated for sets whose boundary has measure zero. The Remark after it, "any open set", is right for sampling sequences and false for interpolating ones (`exists_isOpen_lt_limsup`, NOTEBOOK 2).
- **Theorem 2** is proved for points anywhere in `ℝⁿ`, not only in the ball (NOTEBOOK 3).
- What is not formalized (some comments that no proof uses) is listed in the NOTEBOOK.

## Repository

| Path | Content |
|---|---|
| `PolyInterp/` | the formalization of the paper |
| `Pluripotential/` | the convergence of Bergman measures in `ℂⁿ`; it does not import the paper, and has its own proof documents, `BLUEPRINT.md` and `BLUEPRINT_C.md` (existence) |
| `PolyInterpChallenge.lean`, `PolyInterpSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | proof documents, one for each group of files, and the report of the quality pass (`QUALITY_PASS.md`) |
| `reviews/` | independent reviews |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build PolyInterp Pluripotential`: no `sorry`, no warning with the Mathlib standard linter set. `#lint`: 0 errors in 764 declarations of `PolyInterp` and 294 of `Pluripotential`.
- The 43 main theorems use only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the 43 theorems ([`comparator/last_run.log`](comparator/last_run.log)): their statements are those of [`PolyInterpChallenge.lean`](PolyInterpChallenge.lean), which imports only Mathlib, and the kernel accepts the proofs.
- The definitions, the statements and the proof documents were reviewed by three independent agents before the implementation, and the final statements and texts by a fourth one ([`reviews/`](reviews)). The findings of the fourth one are corrected in the present texts. For `Pluripotential/`: before the implementation, one agent that had not written it checked the proof on paper (`optionA_check.md`; `bbwn_plan_check.md` is about an earlier version of it), and two agents checked the statements (`statements_A.md`, `statements_B.md`); one false statement, and one that said nothing, were found and corrected then. A last independent agent read the final state (`final_bbwn.md`): no serious finding; its minor corrections are made. The existence of the equilibrium measure was added later: its proof on paper and its statements were checked before the implementation (`existence_check.md`, `statements_C.md`), and another independent agent read the final Lean text (`final_C.md`).

## Building

Lean `v4.37.0-rc2`; Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) come through AnalysisToolkit `v0.3.0`, a private library of the same author: without access to it the project cannot be built as it is, but `PolyInterpChallenge.lean` needs only Mathlib. Some files are adapted from the formalization of MR3805019; their headers say so.

```sh
lake exe cache get
lake build PolyInterp
```
