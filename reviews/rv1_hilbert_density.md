# Referee report rv1: Defs, Main, Hilbert, Density, Ball/Asymptotics

Read: the PDF (page images 832–848), `Defs.lean`, `Main.lean`, `Hilbert/*`, `Density/*`, `Ball/Asymptotics.lean`, `A_hilbert.md`, `G_density.md`; for interfaces also `I_examples.md`, `H_orthogonal.md`, `Examples/*`, `Orthogonal/*`, `Ball/{Average,Kernel,Carleson}`, `Domain/{Metric,Carleson,Riemannian}` and the sibling MR3805019. Not reviewed here: the truth and the proofs of the statements of Domain, Zonal, Fuglede, Orthogonal (other referees); I only compared their form in `Main.lean` with the PDF.

## Verdicts

| File | Verdict |
|---|---|
| `Defs.lean` | accept; minor 5, 6 |
| `Main.lean` | accept, all statements true as far as reviewed and faithful; major 2, minors 3, 4, 7 |
| `Hilbert/Kernel.lean`, `Hilbert/Transport.lean` | accept: identical to the sibling except header and namespace, no `sorry`, standard axioms only, they fit |
| `Hilbert/PolySpace.lean` | accept; minor 9 |
| `Hilbert/Density.lean` | true; major 1 (superfluous hypothesis) |
| `Density/Convex.lean` | accept; minor 8 |
| `Density/Ball.lean` | accept; follows major 1 |
| `Ball/Asymptotics.lean` | accept |
| `A_hilbert.md` | correct; incomplete for sampling and one missing name (minor 10) |
| `G_density.md` | correct, including the claim on the Remark after Theorem 8 |

No blocker. No false statement found.

## Major

**1. `IsInterpolating.limsupLE` (Hilbert/Density): the hypothesis `hB` is superfluous, and with it `Λ ⊆ Ω`, `Λ ⊆ 𝔹` in the density theorems.**
The Bessel inequality in degree `k+1` is not needed. Write `κ_a = α_a + β_a`, `α_a = K_{k-1}(a,·)/√K_k(a,a)`. Then `(a_i-x_i)K_{k-1}(a,x)` has degree `≤ k` in `a`, so the Bessel inequality in degree `k` (part of `IsInterpolating`) suffices for `α_a`, and `Σ_a‖β_a‖² ≤ C(dim P_k - dim P_{k-1}) ≤ C'dim P_k/k`. For `β_a` use `|f(a)-f(x)| ≤ 2 sup|f|`. This is already proved, for all weighted measures and points anywhere, in the sibling: `RealSampling/Hilbert/Interpolation.lean`, `IsInterpolating.exists_abs_le` (line 386) and `limsupLE_of_abs_le` (line 486), used in `theorem5_general`; written proof in its `blueprint/M05_Interpolation.md`.
Consequences: `limsupLE_convex`, `limsupLE_ball`, `theorem1`, `theorem1_of_bergmanConvergence`, `theorem8_interpolating`, `theorem8`, `theorem8_distBall`, `tendsto_of_isSampling_of_isInterpolating` hold without `hΛΩ` / `hΛB`, and they do not depend on Theorems 5, 6, 7. (`theorem8_distBall`, sampling: the interior of the ball has the same `ballEquilibrium` measure by `volume_frontier_distBall`, so `hΛB` is not needed there either.)
Fix: as in the sibling, two theorems:
```lean
theorem IsInterpolating.limsupLE (hμ : IsAdmissible μ) (hK : IsPolyKernel μ K)
    (hΛ : IsInterpolating μ K Λ) {μeq : Measure (Rn n)} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence μ K μeq) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) μeq
```
and the present one renamed `IsInterpolating.limsupLE_of_bessel` (the route of the paper). Remove `hΛΩ`/`hΛB` from the weak forms and from `theorem1_of_bergmanConvergence`, `theorem8_interpolating`; the versions "as in the paper" (`theorem1`, `theorem8`) can keep them only if the unused-variable linter is accepted. NOTEBOOK: the step that the paper calls "problematic" (p. 844) can be avoided. The present statements are true, so this is not a blocker.

**2. `ballEquilibrium` is called "the equilibrium measure of the unit ball", but no statement connects it with `IsEquilibriumMeasure`, and the README does not say so.**
In Theorem 8 `μeq` is the pluripotential equilibrium measure (p. 835); its value for the ball is quoted on p. 836 ("In particular … `dμ₀ = 1/√(1-|x|²) dV`", from [3,5]). The formalization takes the formula as a definition. The README ("Hypothesis: …", "Not formalized") must list it. The link costs nothing: `bergmanConvergence_ball` with `a = 1/2` and uniqueness of the weak limit give
```lean
/-- The equilibrium measure of the ball (Section 2.1). -/
theorem eq_ballEquilibrium (hn : 1 ≤ n) (hBBN : BermanBoucksomWittNystrom (ball (0 : Rn n) 1))
    {μeq : Measure (Rn n)} (hμeq : IsEquilibriumMeasure (closedBall 0 1) μeq) :
    μeq = ballEquilibrium n
```
(`closure (ball 0 1) = closedBall 0 1`; `ballMeasure n (1/2) = volume.restrict (ball 0 1)`, since the exponent is `0` and the sphere is null; equality of finite measures from continuous functions with compact support.)
The other sentence of p. 836, `dμeq ≃ d(x,∂Ω)^{-1/2} dV`, is also neither formalized nor listed. The sibling proves it (`exists_equilibrium_bounds_convex`, `IsSmoothConvexDomain.exists_limit_bounds`); `IsSmoothConvexDomain.absolutelyContinuous` is one half of it. Add it, or list it under "Not formalized".

## Minor

**3. `Main.lean` says "The results in the form of the paper" but omits some.** All exist in other modules; none of the numbered results is missing from the project. Not in `Main`: Proposition 9 (`exists_mem_distBall_of_sampling`), Proposition 10 (`IsSampling.exists_ncard_bounds`), separation for `μ_a` (remark after Theorem 5, `IsRieszFischer.exists_separated_ball`), the moment problem and (1.2), (3.8), the limit of Kroó–Lubinsky, the Remark after Theorem 2, the example of Section 3.4, the counterexample to the Remark after Theorem 8. Fix: add `proposition9`, `proposition10` to `Main` and a list of the others, with names, to its docstring; add `bessel_iff` to `comparator/challenge.json`.

**4. `theorem1`: `hxr : ball x r ⊆ Ω` is not used** by the proof in G (`theorem1_of_bergmanConvergence` with `A = ball x r`). Fix: remove it, and say in the docstring that the paper has balls contained in `Ω`. In `theorem8`, `hΛB` is not used for sampling.

**5. `BermanBoucksomWittNystrom` includes more than the quoted theorem.** The theorem of Acta Math. has the Bernstein–Markov property as a hypothesis; the definition omits it, so for a general set `Ω` it is not the theorem (for smooth convex `Ω` it is true, see below). Fix: add the premise
`(∃ C N : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p ∈ polySpace n k, ∀ x ∈ Ω, p x ^ 2 ≤ C * (k : ℝ) ^ N * ∫ y in Ω, p y ^ 2) →`
and prove it in `theorem1`, `theoremC` from Theorem 3 (`N = n + 1`) and `IsKernel.sq_le`. Then the hypothesis is only the literature. The sibling does this. Alternatively, say in the docstring that Bernstein–Markov holds for the domains of the paper.

**6. `IsEquilibriumMeasure`:** say in the docstring that existence (Bedford–Taylor) is not proved, as the sibling does. The paper requires `L` not pluripolar; here `L = closure Ω` has interior points; add this to the docstring of `siciak` (for a pluripolar `L` the `sSup` of an unbounded set is the junk value `0`).

**7. Docstring of `Main`:** the hypothesis `BermanBoucksomWittNystrom` is used in `theorem1` and in `theoremC`. There is no version of Theorem C without results of the literature: add `theoremC_of_bergmanConvergence` (`IsSampling.liminfGE` and `LiminfGE.measure_le`), like `theorem1_of_bergmanConvergence`.

**8. Duplicates in `Density/Convex.lean`.** `LiminfGE.le_liminf_measure` is `LiminfGE.measure_le` of `Transport.lean`. `LimsupLE.limsup_measure_le` is `LimsupLE.measure_le_of_frontier` with "finite" in place of "probability", and every use has a probability measure. Fix: delete both. (The docstring says "measurable sets"; the statement does not ask for it and does not need it.)

**9. `tendsto_dimPoly_div`: `hc : 0 < c` is superfluous**: `C(m+n,n) = ∏(m+i)/i` and `(j_k+i)/(k+i) → c` for every `c`. Remove it.

**10. `A_hilbert.md`.**
 - `IsSampling.liminfGE`, "same argument with the dual frame", hides the main point: there is no Bessel inequality in degree `k+1`, so the plan must use `P_k` with the points of `Λ_{k+1}`, `v_a = K_k(a,·)/√K_{k+1}(a,a)`, and then shift the index. Copy the text of `M04_Sampling` of the sibling.
 - `limsupLE_of_abs_le` does not exist in this project. Name the source file and say that it must be copied. Write the reduction from bounded Lipschitz `f` to `fη`, `η = 1` on the support: `BergmanConvergence` tests only compact support.

**11. NOTEBOOK.** Checked on the page images: p. 843, the denominator is printed `K_k(x,x)` and must be `K_k(λ,λ)`: correct claim; in the same display `≤` needs a constant. p. 833, first display: `‖p‖² ≤ CΣ|v_λ|² = Σ|p(λ)|²/β_k(λ)`, the constant `C` is lost in the last term: not recorded in A.

## Checks asked for

**`IsEquilibriumMeasure`.** Correct, neither vacuous nor inconsistent for `L = closure Ω`.
 - `siciak`: `L` has interior points, so by Bernstein–Walsh the set is bounded at each `z`, locally uniformly; it is not empty for `n ≥ 1`. No junk value in `sSup` or `limsup`. Constants are excluded by `1 ≤ totalDegree`.
 - `complexHessian`: sign and order of the mixed terms verified symbolically, `u = Re((2+i)z₀z̄₁) + …` gives the entry `(2+i)/2`.
 - `volume` on `Cn n` is an additive Haar measure (instance found by Lean); the factor is absorbed by `c`.
 - Existence: Bedford–Taylor, for every open `W` and every decreasing sequence, with the same `c`. If there is no sequence on `W` the condition is empty; `W = ∅` gives `0 → 0`.
 - Uniqueness: `W = univ`: convolutions of `G_L^*` are smooth, plurisubharmonic and decreasing, so for each `f` the limit is prescribed up to `c`, and `f = 1` near `L` fixes `c` by mass one. Functions of `C_c(ℝⁿ)` extend to `C_c(ℂⁿ)`.
 
**`BermanBoucksomWittNystrom Ω`.** True for smooth bounded convex `Ω`: `closure Ω` is not pluripolar, Lebesgue measure is Bernstein–Markov (Theorem 3: `K_k ≤ Ck^{n+1}`), real and complex kernels coincide on `ℝⁿ`, total mass `1` on both sides. Not vacuous: `K` and `μeq` exist and are unique. It cannot introduce an inconsistency, being true. It is about one `Ω`, and only a hypothesis, not an axiom. `closure Ω` against `Ω`: no difference, the boundary is null.

**Remark after Theorem 8.** The claim in `G_density.md` is right: "any open set" is false for interpolating sequences. Independent proof for `n = 1`, `a = 0` with the example of the paper itself (Section 3.4): `Λ_k` = zeros of `T_{k+1}`; the normalized kernels are orthonormal (Gram matrix checked for `k = 9`, error `2·10⁻¹⁵`), so `Λ` is interpolating with `C = 1` and `#Λ_k = dim P_k`. The points are countably many, so an open `U ⊇ ⋃Λ_k` has arbitrarily small `μeq(U)`, while the ratio is `1` for all `k`. The proof of document I for all `n`, `a` is also correct (interpolation of sparse sequences by Schur's test, density `≥ c'`). `a = 1/2` is also a counterexample for Theorem 1. The Remark is right for sampling (all open sets) and for sets with null boundary, thus for anisotropic balls: `theorem8_distBall`.

**Statement by statement (PDF).**
 - Definitions 1, 2, 3: faithful; `k ≥ 1` instead of `k ≥ 0` is a documented convention, weaker as a hypothesis, and needed for `1/k`. Real coefficients: equivalent. `K_k(a,a) > 0` for all `a`, no division by zero.
 - Theorem 1: faithful, with hypothesis BBN. Theorem 2: faithful, points anywhere in `ℝⁿ` (stronger). Theorem 3: faithful, `d > 0` in `Ω`. Proposition 4: faithful; the separate statement on the sphere is needed for `a > 0` because `x / 0 = 0`.
 - Theorem A: (1)–(6) faithful; `L` does not depend on `γ`, `c` depends only on `γ`. Lemma B: faithful, "γ big enough" is `γ ≥ γ₀(α)`.
 - Theorem 5: faithful, and also the separation of p. 838. Theorems 6, 7: faithful. Theorem C: faithful, for all open sets.
 - Theorem 8: faithful except major 2. Theorem D: both forms; `n/2` is elaborated in `ℂ`, not as a natural quotient.
 - Proposition 9: Lean gives `ρ(x₀,b) < A/k`, stronger than `|x₀-b| < A/k`. Proposition 10: faithful.
 - Not formalized and disclosed: sequences with density close to the critical one; spherical designs. Not formalized and not disclosed: the two sentences of p. 836 (major 2).

**`n = 1`, small `k`.** `n = 1`: no problem (arcsine measure, `Ω` an interval). `k = 1`: both sides of Theorem 3 and Proposition 4 are bounded above and below. `n = 0` is excluded where needed.

**Asymptotics.** `diag_ball_zero` compared with kernels computed from moments with 60 digits, `(n,k) = (1,5),(2,4),(3,3)`, `|x| = 0, 0.3, 0.8, 1`: equal in all 12 digits printed. `tendsto_diag_ball`: numerical values approach `(1-|x|²)^{-a}/μ₀(𝔹)` for `n = 1,2`, `a = 1/2, 1`. The written proof (comparison with `Q = (1-|y-x|²/4)^j`) is complete and correct: upper bound `(1+2η)ⁿ/(M₀(w(x)-ε))`, lower bound `(1-2η)ⁿ/(M₀(w(x)+ε))` (take `η < 1/2` for the subtraction in `ℕ`). `dimPoly_succ_sub` checked for `n ≤ 5`, `j < 30`. The dominating function `C(1-|x|²)^{-1/2}` is integrable.

**Interfaces.** `exists_sum_le_succ` and `exists_sum_le_succ_ball` have exactly the form of `hB`; `isAdmissible` exists for both measures; `modelDist Ω` is an anisotropic distance with `C = 1`, so Theorem 5 supplies the hypothesis of `exists_sum_le_succ`. Mathlib and TauCeti names checked: `MvPolynomial.funext`, `funext_set`, `TauCeti.finrank_restrictTotalDegree`, `Complex.besselJ`.
