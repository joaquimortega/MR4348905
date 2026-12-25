# Existence of the equilibrium measure (goal C): check of sections 9 and 11(6) of `bbwn_plan_check.md`

Referee: helper refC of w1 (Opus 5.6), 25 Dec 2026. Not the author of the plan, of section 9 or of section 11. Paper check, no Lean proofs. Section 2.9 of the plan is the sketch of section 9 and is covered by it.

**Verdict: the existence is correct and it is cheap (about 700 lines). No false step.** One claim is not free on the route that is in Lean: "no Bernstein-Markov measure is needed" (step 9.7) uses parts of w3's route that were never formalized. For Ω convex this does not matter: Lebesgue measure on Ω has the property, and it is proved.

| Step | Claim | Verdict |
|---|---|---|
| 9.1 | gluing of a function on a ball to a global one (GLUE) | correct |
| 9.2 | local weak continuity | correct; the constant depends also on the centre a, through f |
| 9.3 | uniform convergence of the v_i, limit functional, measure m of mass ≤ 1 | correct; not needed in Lean (Prokhorov) |
| 9.4 | Dini and the common bound \|u_j\|, \|v_i\| ≤ M | correct with precision P1 |
| 9.5 | partition of unity, f smooth | correct with precision P2 |
| 9.6 | f only continuous | correct; shorter in the other order, P3 |
| 9.7 | m is a probability carried by K | (a) with a Bernstein-Markov measure: correct. (b) without one: correct on paper, **but not available in Lean**, P4 |
| 9.8 | constant c = 2ⁿc_n for V/2, one for all W; n = 0; junk values outside W | correct |
| 11(6).1 | the mass of m is 1 | correct with precision P5 |
| 11(6).2 | m is carried by ℝⁿ | correct, and simpler than written, P6 |
| 11(6).3 | β_k^μ → m, m carried by K | correct with precision P7; **not needed** for the definition |
| 11(6).4 | "then section 9" | correct, no circularity |

Notation: E = ℂⁿ, z = x+iy, ℓ = log(1+|z|²), c_n = n!/πⁿ, D_u = c_n det H(u) = `maDensity u`, V = `polyEnvelope K φ`, pG = `pluriGreen L`. For φ = 0, K = toCn '' L: V = 2·siciak L.

# Section 9, step by step

**9.1 GLUE.** 0 < r < R, M ≥ 0, w smooth with H(w) ≥ 0 on a neighbourhood W of B̄(a,R), |w| ≤ M on B̄(a,R). R' = (r+R)/2, r < r' < R', γ = log(1+R'²)-log(1+r'²) > 0, B = 2(M+1)/γ, A = B log(1+r'²)+M+1, λ = Bℓ(z-a)-A.
- |z-a| ≤ r': λ ≤ -M-1 ≤ w-1, so θ(w-λ) = w-λ and ŵ = w.
- |z-a| ≥ R': λ ≥ Bγ-M-1 = M+1, so λ ≥ w+1 where w is defined, θ(w-λ) = 0 and ŵ = λ.
- The open sets {|z-a| < R} and {|z-a| > R'} cover E, and the two definitions agree on the intersection: ŵ is smooth.
- H(λ+θ(w-λ)) = (1-θ')H(λ)+θ'H(w)+θ''∂(w-λ)⊗∂̄(w-λ) ≥ 0 at each point of B(a,R). Only the values of w near the point count, so "smooth and psh on W" is enough.
- θ(s) ≥ max(s,0) gives ŵ ≥ w on B(a,R). B and A depend only on r, R, M.
Correct. For Lean the intermediate radii r', R' can be dropped (BLUEPRINT_C, C4): the equality ŵ = w on B̄(a,r) gives equality of the Hessians only in the open ball, and that is enough if supp f is in the open ball. With λ ≥ M+2 on |z-a| = R, w continuous there (R such that B̄(a,R) ⊂ W, W open) makes w-λ < -1 near the sphere.

**9.2 Local weak continuity.** f ∈ C_c^∞, supp f ⊂ B̄(a,r). û, v̂ from 9.1 with the same B, A. 1+|z-a|² ≤ 1+2|z|²+2|a|² ≤ (1+|z|²)(2+2|a|²), so ℓ(z-a) ≤ ℓ(z)+log(2+2|a|²). Outside B(a,R) û = λ ≤ Bℓ+const, inside û is bounded: `HasLogGrowth B û`, the same B for all u with |u| ≤ M. So 2.4 (proved: `exists_abs_integral_maDensity_sub_le`, whose constant depends on f and L = B only, not on the additive constants of the growth) gives |∫f(D_û-D_v̂)| ≤ C sup_{supp f}|û-v̂| = C sup_{supp f}|u-v|. û = u near supp f, so D_û = D_u there, and elsewhere f = 0. Correct.

**9.3 The functional.** V is uniformly continuous and sub-mean, so there are v_i smooth psh with V ≤ v_i ≤ V+1, v_i → V uniformly on E (`IsSubmean.exists_antitone`), |v_i-ℓ| ≤ C for all i. f ∈ C_c^∞: |∫f(D_{v_i}-D_{v_j})| ≤ C(f)sup_E|v_i-v_j|: Cauchy. f ∈ C_c: g smooth, |f-g| ≤ η, support in a fixed compact set, ∫D_{v_i} ≤ 1, so |∫(f-g)D_{v_i}| ≤ η: Cauchy again. The limit is linear and positive on C_c(E), bounded by sup|f|: a measure m of mass ≤ 1 (Riesz). Correct.

**9.4 Dini.** u_j smooth psh on W, decreasing to V on W. V is continuous on E, u_j is continuous on W (W open, C^∞ on W), B̄(a,R) ⊂ W compact: u_j → V uniformly on B̄(a,R). V ≤ u_j ≤ u_0 bounds all the |u_j|.
**P1.** The bound M must also cover the v_i. Take M = sup_{B̄(a,R)}|V|+1; it holds for both sequences for j, i large, which is all that is needed. Monotonicity is used only here, so the right lemma is: two sequences of smooth psh functions on W, both converging to V locally uniformly on W, V continuous ⇒ ∫f D_{u_j}-∫f D_{v_j} → 0 for f ∈ C_c(W).

**9.5 Partition of unity.** S = supp f ⊂ W compact. For a ∈ S choose R_a > 0 with B̄(a,R_a) ⊂ W, r_a = R_a/2; finitely many balls B(a_l,r_l) cover S; Σψ_l = 1 on S, supp ψ_l ⊂ B(a_l,r_l); f = Σψ_l f. The constants C_l, M_l are finitely many.
**P2.** To split ∫f D_{u_j} into the sum, each ψ_l f D_{u_j} must be integrable, where D_{u_j} is junk outside W. It is equal to ψ_l f D_{û_j}, continuous with compact support, for j large.
S = ∅ (in particular W = ∅): f = 0, both sides are 0.

**9.6 f continuous.** As written (χ ∈ C_c^∞(W), χ = 1 near S, |f-f_δ| ≤ δχ, ∫χD_{u_j} bounded because it converges): correct.
**P3.** Shorter: do the approximation on the ball, after the gluing. If supp f ⊂ B(a,r), Mathlib gives g smooth with |f-g| < η and {g ≠ 0} ⊂ {f ≠ 0} (`Continuous.exists_contDiff_approx`), and ∫D_û ≤ Bⁿ (`IsSmoothPsh.integral_maDensity_le`), so |∫(f-g)D_û| ≤ ηBⁿ. No χ, and the partition of unity can be the continuous one of Mathlib (`exists_continuous_sum_one_of_isOpen_isCompact`).

**9.7 m is a probability carried by K.** (a) β_k^μ → m and β_k^μ are probabilities on the compact set K: with F ∈ C_c, F = 1 near K, ∫F dm = 1, so m(E) = 1; with F = 0 on K, ∫F dm = 0. Correct on w3's route, where 2.7 does not use μeq. On the route A' the convergence itself needs m carried by ℝⁿ first: this is 11(6).
(b) φ_j = j d(z,K)² (φ = 0): on {Pφ_j = φ_j}, j d² ≤ V ≤ C₁+2d², so d² ≤ C₁/(j-2); m_j = D_{Pφ_j}dV has mass 1, |Pφ_j-V| → 0 uniformly, ∫f dm_j → ∫f dm. Correct.
**P4.** (b) uses 2.1(b)-(e), 2.5(d) and 2.4 for Pφ_j, which A' removed. In Lean only (a) is possible, so a general compact L needs a measure with the Bernstein-Markov property as a hypothesis, or an extra argument. Two were checked on paper, about 200 lines each:
 (i) Fekete points: F_k ⊂ L with |F_k| = N_k that maximize |det(z^α(x_j))|; the Lagrange polynomials are ≤ 1 on L, so sup_L|p|² ≤ N_k Σ_{F_k}|p|², and μ = Σ_k k⁻²N_k⁻¹Σ_{x∈F_k}δ_x has sup_L|p|² ≤ k²N_k²∫|p|²dμ.
 (ii) U_δ ⊃ L a finite union of closed real balls of radius δ with centres in L. V_{U_δ} is continuous (V_{U_δ} ≤ V_{ball}), V_L-ω(δ) ≤ V_{U_δ} ≤ V_L with ω the modulus of continuity of V_L, Lebesgue measure on U_δ has the Bernstein-Markov property; so m_{U_δ} is carried by ℝⁿ and m_{U_δ} → m_L weakly by 2.4; ℝⁿ is closed.
 For the closure of a convex domain neither is needed.

**9.8 The constant.** u_j → pG = V/2 (V continuous, so the limsup along 𝓝 z is the value). 2u_j → V, D_{2u_j} = 2ⁿc_n det H(u_j). So c = 2ⁿc_n = 2ⁿn!/πⁿ > 0, the same for all W, u_j, f. n = 0: c = 1, E is a point, volume is the Dirac mass, det of the empty matrix is 1: both sides are f(0). No step needs n ≥ 1, except the Bernstein-Markov lemma of the paper (`IsSmoothConvexDomain.exists_sq_le` has `1 ≤ n`; for n = 0 the functions are constant and it is trivial).
The integral in the definition is over E, with junk values of the second derivatives outside W. There f = 0, so the integrand is 0 whatever the junk is. On W, open, `fderiv ℝ (fderiv ℝ u)` is the true second derivative.

# Section 11(6)

**11(6).1 Mass.** 11(4) (proved: `exists_le_setIntegral_maDensity`): for η > 0 there is R with ∫_{B_R}D_{v_i} ≥ 1-η for all i, since |v_i-ℓ| ≤ C with one C.
**P5.** To pass to the limit use a cut-off: ∫χdm = lim∫χD_{v_i} ≥ 1-η. In Lean it is better to see it as tightness: the measures D_{v_i}dV are probabilities and tight, so Prokhorov gives directly a probability measure m, without the functional 9.3.

**11(6).2 m is carried by ℝⁿ.** (∗) of 11(3) does not mention μeq; in Lean it is `exists_forall_le_integral_bergman` and has no hypothesis on μeq: no circularity. Take the test function 0, M₂ = 0, Λ = 1: h₀ smooth psh, h₀ = |y|² on B̄(0,r), h₀ ≥ 0 on E, log growth. If K ⊂ ℝⁿ ∩ B̄(0,r), then h₀ = 0 on K and ∫h₀dβ_k^μ = 0.
**P6.** The limit χ ↑ 1 is not needed: with χ = 1 on B̄(0,r), (∗) says ∫χh₀D_{v_i} ≤ δ for i ≥ i₀(δ), so ∫χh₀dm ≤ δ for every δ > 0. χh₀ ≥ 0 is continuous, so it is 0 m-a.e., and y = 0 for m-a.e. z in B̄(0,r). Then r = 1, 2, ….
Trap in Lean: `exists_isSmoothPsh_extension` for g = 0 does **not** give this. It says h = 0 on ℝⁿ and h ≥ 0, but not h > 0 outside ℝⁿ (its Λ may be 0). A separate lemma is needed (C10).

**11(6).3 β_k^μ → m.** For u ∈ C_c^∞(ℝⁿ), (∗) and χ ↑ 1 give liminf∫u dβ_k^μ ≥ ∫h dm ≥ ∫u dm, the last because h ≥ u on ℝⁿ and m is carried by ℝⁿ.
**P7.** h is not bounded: ∫(h+M₂)dm < ∞ is a consequence of (∗), whose left side is ≤ M₂, by monotone convergence. With -u: the limit. So m = 0 on ℝⁿ∖K. Correct. In Lean it is already contained in `tendsto_bergman`, applied to m.
The definition asks only for a probability measure on ℝⁿ and the limits, not for the support. So this step can be left out.

**11(6).4** 9.4-9.6 for the sequence v_i and this m. The definition needs a measure on ℝⁿ: μeq = image of m by z ↦ Re z. m-a.e. z = toCn(Re z), so ∫f(toCn x)dμeq = ∫f dm. Correct.

# Route: comparison

| Way to get m | Cost | Remarks |
|---|---|---|
| **Prokhorov for the measures D_{v_i}dV on ℂⁿ** | ≈ 80 lines | chosen. Mass 1 is included; replace v_i by the subsequence at once, so 9.3 disappears |
| f ↦ lim∫f D_{v_i} and Riesz (`RealRMK.rieszMeasure`, used in MR1611181, MR1675972, MR2086705) | ≈ 130-150 | Cauchy for all f ∈ C_c, linear, positive, then mass = 1 apart |
| weak limit of the β_k^μ on K | more | compactness is trivial, but to identify the limit one needs the functional lim∫f D_{v_i} and its support in ℝⁿ anyway |
| vague compactness of Tau Ceti (`exists_subseq_tendsto_integral_of_iSup_measure_ne_top`) | ≈ 100 | mass 1 apart; no advantage |

Names verified in this Mathlib: `isCompact_closure_of_isTightMeasureSet`, `isTightMeasureSet_iff_exists_isCompact_measure_compl_le`, `IsCompact.tendsto_subseq`, `FirstCountableTopology (ProbabilityMeasure (Cn 3))` found by instance search, `Antitone.tendstoLocallyUniformlyOn_of_forall_tendsto` (Dini), `Continuous.exists_contDiff_approx`, `exists_continuous_sum_one_of_isOpen_isCompact`.
`isCompact_setOf_isTightMeasureSet` does not exist.

# Tests
- All the statements of `BLUEPRINT_C.md` elaborate (`scratch/refC/T.lean`, with `sorry`); `check_binders.py`: 0 to review. Nothing is proved in Lean.
- Constants of C4 (`scratch/refC/glue.py`): 300 random cases, n = 1, 2, 3, a ≠ 0, w = positive form + Re of a quadratic polynomial + log|z₁-b₁| with the singularity outside the ball: the two margins, ŵ ≥ w, the growth, and H(ŵ) ≥ 0 at points of the transition layer. All hold. (A first run with a fixed step of the finite differences gave negative eigenvalues; the layer was thinner than the step.)

# Not checked
- The proofs in Lean of the lemmas that are used (I read their statements, and the proofs of `exists_glue`, `regularizedMax`, Smoothing, Equilibrium and Convergence).
- 2.1(b)-(e) and 2.5 of the plan, on which 9.7(b) rests: taken from section 1-5 of `bbwn_plan_check.md`.
- No numerical test of the final limits for n ≥ 2.
