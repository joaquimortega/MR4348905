# Referee report rv4: final review

Read: the PDF (page images of pp. 833, 835-844, 846-848; text of pp. 831, 832, 834, 845), `Defs.lean`, `Main.lean`, the statements of the 38 theorems of `comparator/challenge.json`, README, NOTEBOOK, `fixed/` (TeX, CHANGES, two pages of the red PDF).

## Verdict

**Lean: accept.** No blocker. No false, vacuous or unfaithful statement found in `Defs`, `Main` or the 38 theorems. All 38 depend only on `propext`, `Classical.choice`, `Quot.sound`.
**Texts: accept after corrections.** Three majors (1-3), all outside Lean: one wrong justification in the corrected paper, one wrong sentence and one placeholder in the README. The rest is minor.

## Major

**1. `fixed/`, proof of Theorem 2, tag 3 (and the row of `CHANGES.md`): the reason given for the separation is false.**
Text: "The points of Λ_k in 𝔹(0,1/2) are uniformly separated [...] because K_k(λ,λ')/K_k(0,0) would be close to 1 for points with k|λ-λ'| small."
The limit of Kroó and Lubinsky that is quoted is only for points at distance O(1/k) from 0. In 𝔹(0,1/2) the quotient is not close to 1: K_k(x,x)/K_k(0,0) → (1-|x|²)^{-a}. Numerically, for n = 1, a = 1/2, x = 1/2: 1.1306, 1.1485, 1.1531 for k = 50, 200, 800 (limit 1.1547). The conclusion is true, but this does not prove it. NOTEBOOK 3 ("the points near the centre") and the Lean proof are right.
Only the points in 𝔹(0,M/k) are needed. Replace by:
> There is ε>0 such that for every M>0 and k ≥ k(M) the points of Λ_k in 𝔹(0,M/k) satisfy ρ(λ_k,λ_k') ≥ ε/k, because by the limit above K_k(μ_a,λ_k,λ_k')/K_k(μ_a,0,0) is close to J\*_{n/2}(k|λ_k-λ_k'|)/J\*_{n/2}(0), which is not zero if k|λ_k-λ_k'| is small. Then the sets X_k = k(Λ_k ∩ 𝔹(0,1/2)) are uniformly separated in every fixed ball for k big, and a subsequence of X_k converges weakly to some uniformly separated set X.

In the next sentence, "for any M>0 big enough and k ≥ 4M" becomes "for any M>0 big enough and k ≥ k(M)". Since the global separation is no longer stated, "If Λ_k ⊂ 𝔹 this is Proposition 10" needs "(Λ_k is separated by the observation after Theorem 5)".

**2. README, second paragraph: Theorem 2 is stated wrongly.**
"it follows that in dimension `n > 1` the spaces `P_k` do not have orthogonal bases of reproducing kernels for infinitely many `k`." Theorem 2 says that there is none for every k ≥ k₀. It also does not follow from the density theorem (the paper says so on p. 848).
Fix: "For the ball the same is proved with the weights `(1-|x|²)^{a-1/2}`, `a ≥ 0`. In dimension `n > 1` it is also proved that `P_k` has no orthogonal basis of reproducing kernels if `k` is big enough."

**3. README, section Checks: the placeholder `@CHECKS@`** is still there. Known in STATE.md; it must be filled before publication.

## Minor: corrected paper

**4. Theorems 6, 7 and Definition 3, tag 9.** The sequences are still {μ_k}_{k≥0}, but (3.3), (3.4) are now for k ≥ 1. The equivalence is then false for a trivial reason: take μ_0 with infinite mass and μ_k = 0 for k ≥ 1. Fix: {μ_k}_{k≥1} in the three places. Lean is right (`IsCarleson` has `1 ≤ k`).

**5. Theorem 6, necessity, tag 4.** Q uses L_j, but the last display before "Finally" still has L_k^{1/2} and K_k. Fix: "∫ L_j^{1/2}(x_i,y_i)² dμ_{1/2}(y_i) ≃ K_j(μ_{1/2};x_i,x_i) ≃ K_k(μ_{1/2};x_i,x_i)".

**6. Theorem 7, necessity, tag 5.** The integral is now over B(x,ε/k) and k ≥ 2, but the text goes directly to (3.4) for B(x,1/k). Fix, before "we get inequality (3.4)": "(and K_j ≃ K_k; for k = 1 take p = 1), first for the balls B(x,ε/k) and then, by a covering as in Theorem 6,".

**7. Theorem 7, p. 842, tag 10.** "its support is contained in [0,2]" is left, against the correction of p. 837. Fix: "and it is zero on [2,∞)".

**8. Theorem 5, p. 839: a misprint not found.** "the ball of radius r(Ω) centered at x": there is no x; it must be λ (checked on the page image). Correct in `fixed/`; add to NOTEBOOK 10.

**9. Theorem 6, sufficiency, p. 841: factor and distances.**
(a) First display: by (2.3) the factor 1/V(𝔹_x) is missing. It is bounded, so `≤` must be `≲`. Add p. 841, and (3.1) on p. 839, to the pages of NOTEBOOK 7. `fixed/` corrects (3.1), under tag 1.
(b) The kernel gives β and ρ of 𝔹_x, and the proof continues with those of Ω. β_{2k} of 𝔹_x at y is not bounded by that of Ω. It is bounded by β_{2k}(x)(1+2kρ(x,y)), since x is on the axis, and a larger γ absorbs the factor. Lemma B, stated for 𝔹, is used in Ω. Both are the point of NOTEBOOK 1(a), so a clarification is enough.

**10. Is tag 7 minimal?** The printed text is consistent if the factor 1/μ_a(𝔹) is deleted in (2.3). Then K_k = ΣP_j, β_k ≤ L_k ≤ β_{2k}, (3.1), ‖L_k‖² on p. 842 and the display of p. 846 are all right as printed. That is one change instead of about eight. The present choice is also correct, and it agrees with `theoremA`, which keeps the printed (2.3). At least say in NOTEBOOK 7 that this alternative exists: "`P_j` must be" is true only if (2.3) is kept.

## Minor: NOTEBOOK

**11. Entry 10, wrong page.** "p. 840: in V(B(x,1/k))" is on p. **841** (first display).
**12. Entry 9** omits Theorem 3 and Proposition 4, although CHANGES gives them tag 9. For k = 0 the right sides of (2.1), (2.2) are 0 and β_0 > 0. Fix: "(2.1), (2.2), (3.3) and (3.4) are for k ≥ 1".
**13. Entry 8.** "2^{-n}-type" is not precise. A maximal separated set gives N ≥ max(1, ((M-A)/2A)^n), so c_n = 3^{-n} works for all M > A. Write "for example `3^{-n}`".
**14. "Not formalized" is not complete.** Also absent, and not declared:
 - the description of the anisotropic balls as boxes (p. 836); only the volumes are proved;
 - the Remark after Theorem 8 for the anisotropic balls of a general Ω: `theorem8_distBall` is for the ball, and `theorem1_of_bergmanConvergence` needs a boundary of measure zero, which is not proved for `gluedDist`;
 - "if Λ is interpolating then μ_k is Carleson" (p. 840) in terms of `IsCarleson`; the content is `bessel_iff`.

 Add them, and change "two comments that no proof uses" in the README.

## Minor: README and docstrings

**15. Where the hypothesis is used.** "One theorem of the literature is a hypothesis of `theorem1` and `theoremC`, for general convex domains" omits `eq_ballEquilibrium`, which the section below names correctly. The same omission is in the header of `Main.lean` and in the docstring of `BermanBoucksomWittNystrom` ("the theorems on general convex domains"). Fix: "`theorem1`, `theoremC` and `eq_ballEquilibrium`" in the three places.
**16. Theorem 8 and the equilibrium measure.** "Theorems 2 and 8 have no such hypothesis" is right for the explicit measure. Add: "Theorem 8 is stated for the measure `c(1-|x|²)^{-1/2}dV`; that this is the measure `(dd^c G*)ⁿ` of Section 2.1 is `eq_ballEquilibrium`, which uses the hypothesis."
**17. "The definitions are in `Defs.lean`"**: `IsAdmissible` (`Hilbert/PolySpace.lean`) and `height` (`Ball/Average.lean`) also occur in the 38 statements, and `jacobi` is not a definition of `Defs` either. Add "except `IsAdmissible`, `height` and the Jacobi polynomials".
**18. "degrees are `k ≥ 1` where the paper divides by `k`"**: the three definitions also ask for the inequalities only for k ≥ 1, while the paper has k ≥ 0. As a hypothesis this is weaker, so the theorems are not weaker. Say it: "Definitions 1-3 ask for the inequalities for `k ≥ 1`".
**19. The table** omits `not_forall_exists_le_ncard` (Remark, p. 848), `IsSmoothConvexDomain.exists_limit_bounds` (p. 836) and `IsAdmissible.exists_isPolyKernel`, which are in `challenge.json`.

## What I checked

**Definitions.**
 - `polySpace`, `IsKernel`: `IsAdmissible.exists_isPolyKernel` gives existence and uniqueness, so `IsPolyKernel` is satisfiable. K(x,x) > 0 everywhere since 1 ∈ P_k: no division by zero in `normalizedKernel` or `IsSampling`.
 - `ballMeasure`: 0^{a-1/2} matters only on the sphere, a null set for n ≥ 1. `ballEquilibrium` is a probability measure.
 - `IsSmoothConvexDomain`: `{σ = 0}` is exactly ∂Ω, since ∇σ ≠ 0 there. The ball and the ellipsoids satisfy it.
 - `gluedMetric`: with x-p = -(r-d)∇d it is the pullback of the metric of the sphere. A junk value 0 of the length integral could only make `gluedDist` smaller, and the lower bound is proved.
 - `IsOrthogonalKernelBasis`: orthogonal and nonzero, so independent; with the span it is a basis.
 - `LimsupLE`, `LiminfGE`, `#/dim` in `ℝ≥0∞`: no junk. `ncard` is only of finite sets.
 - `besselStar`: Mathlib defines `besselJ a x = (x/2)^a * regularizedHGFun 0 {a+1} (-(x/2)^2)`, so the factor 2^{-ν} is right; `besselJ_eq_rpow_mul_besselStar` proves it.

**Equilibrium measure.** `complexHessian` agrees with ∂²u/∂z_i∂z̄_j for a non-trivial test function in ℂ² (symbolic computation). The definition is satisfied by the measure of Bedford and Taylor (one constant c for all W and all sequences; the measure lives on L because a compact set of ℝⁿ is polynomially convex), and it is unique: take W = ℂⁿ and convolutions, and the mass fixes c. The siciak `sSup` is over a nonempty bounded set because L has interior points; degree 0 is excluded correctly.

**`BermanBoucksomWittNystrom Ω`.** For a smooth bounded convex Ω it is true, and it is a special case of the theorem of Acta Math. 207: Lebesgue measure, a polynomial Bernstein-Markov constant (stronger as a hypothesis than the subexponential one), real polynomials (the complex case follows from real and imaginary parts, and the kernels coincide). It has the Bernstein-Markov property as a premise, so it does not claim more than the theorem; the premise is proved in `Main` (`exists_sq_le`). Used only in `theorem1`, `theoremC`, `eq_ballEquilibrium` (grep).

**Statements against the PDF.** Theorems 1-3, 5-8, A, C, D, Propositions 4, 9, 10, Lemma B, (3.8), the moment problem and (1.2): the quantifiers and the dependence of the constants are right (L does not depend on γ; γ₀ depends on α, a, n; A only on C, ε, n, a; M₀ on Λ). Differences are generalizations: balls not contained in Ω, points anywhere in ℝⁿ, all open sets for sampling, every ρ comparable to the model. Theorem D: `n / 2` is a quotient in ℂ.

**NOTEBOOK.** Each correction compared with the page image. Entries 1-10 are really in the printed text, and the corrections are right, with the remarks above. Numerical checks: entry 3, k = 6: the seven points 1.05, 0.8826, 0.5634, 0.1356, -0.3150, -0.6990, -0.9404 give an orthogonal basis (Gram matrix equal to the identity up to 1e-14); entry 8: π⁴/384 = 0.2537 < 1/2. The Lean names in README and NOTEBOOK exist.

**`fixed/`.** Read against the printed text. The new proof of Theorem 5 (point z = λ'-ην', η = Cρ²) is correct: s ≲ ρ and τ ≥ η/2 give z ∈ 𝔹. The quadrature argument of Theorem 2 is correct (degree 2j+2 ≤ k). Every entry of the NOTEBOOK has its correction in `fixed/`, with the omissions of findings 4-9.

## What I did not check

 - The Lean proofs, beyond the kernel and the axioms; the blueprint, except its README.
 - The comparator was not run. `PolyInterpChallenge.lean` appeared during this review: I only saw that it imports Mathlib alone.
 - The references of the paper ([1]-[18]) were not consulted; the theorem of Acta Math. is judged from knowledge of the literature.
 - The page images of pp. 831, 832, 834, 845 (only the text), and the clean PDF page by page (only its TeX).
 - The claim of NOTEBOOK 1 on ellipses: checked by hand, no computation.

Scratch: `scratch/rv4/x.lean` (axioms and definitions; its last `#check` was a test if `IsInterpolating.isCarleson` exists; it does not, finding 14).
