# Check of `workers/reports/BBWN-plan.md`, section 2 (case A), line by line

Referee: helper of w1 (Opus 5.6), 25 Dec 2026. Not the author of the plan. Every step was written out again from zero; the numbers come from the scripts in `scratch/plan_check/`. No Lean was compiled.

**Result: the proof is correct. No gap, no false step.** There are precisions, all repaired below; four of them matter for the Lean statements (P1-P4). Section 11 has a shorter variant (A') of my own that removes the envelope of the weights on ℂⁿ, Rademacher and the density points; it has been read by nobody but me.

| Step | Verdict | Precision or remark |
|---|---|---|
| 2.0 | correct | L² for k ≥ n+1 and not for k ≤ n: everything about dV is "for k ≥ n+1" |
| 2.1(a) | correct | |
| 2.1(b) | correct | order: first the radius R, then δ |
| 2.1(c) | correct | degree 2mm', competitors that do not vanish at z±h |
| 2.1(d) | correct | the bound is for the real quadratic form, so for the operator norm by symmetry |
| 2.1(e) | correct | symmetry of the second derivative at one point is needed, and exists in Mathlib |
| 2.2 | correct | θ needs 0 ≤ θ' ≤ 1 and θ'' ≥ 0; θ(s) = s can be weakened to θ(s) = s - c₀ |
| 2.3 | correct | index: Σᵢ ∂ᵢ adj(H)ⱼᵢ = 0, Σⱼ ∂̄ⱼ adj(H)ⱼᵢ = 0. With the wrong index it is false |
| 2.4 | correct | **P1**: C(f) depends on f and n only, not on the constants in the growth. 2.7 needs exactly this |
| 2.4 with Pφ | correct | the limit is taken in u with v fixed, then in v |
| 2.5(a) | correct | with r = (Ck)^{-1/2} the constant is e^{1/2}Cⁿn!/πⁿ, polynomial in C |
| 2.5(b) | correct | |
| 2.5(c) | correct | k → ∞ with R fixed, then R → ∞. det H = 0 included. R can be avoided (section 5) |
| 2.5(d) | correct | reverse Fatou can be replaced by dominated convergence of (g_k - g)⁺, and D disappears |
| 2.6(a) | correct | extrapolation constant is exactly log((1+√s)/(1-√s)) for log\|p\|, twice this for V |
| 2.6(b) | correct | |
| 2.6(c) | correct | j(ε) explicit in section 6 |
| 2.7 G1, G2 | correct | Gram determinants ≠ 0: section 7 |
| 2.7 S1-S5 | correct | signs checked, also numerically |
| 2.7 S6 | correct | order: k, then i, then ε → 0 (with j = j(ε)) with t fixed, then t → 0. ε = t² is also fine |
| 2.8 | correct | c = 2ⁿn!/πⁿ comes out; n ≥ 1; n = 0 apart |
| 2.9 local 2.4 | correct | full statement and proof in section 9. The bound on both functions must be uniform in j: V ≤ u_j ≤ u_0 |
| 2.9 "every compact K with V continuous" | correct with a precision | **P2**: "weak limit of β_k^μ" needs a Bernstein-Markov measure on K. For the closure of Ω it is there. In general use det H(Pφ_j) instead (section 9) |
| 2.10 | correct with precisions | **P3**: finiteness of the envelope must be a hypothesis (sSup junk). **P4**: φ_j ≤ φ on K, no longer φ_j = φ, so (S2) becomes an inequality, in the good direction |
| 2.10, factor C_ε e^{εk} | **enough** | it adds ε to the error of (S3), nothing else |

Notation: E = ℂⁿ, n ≥ 1, ℓ = log(1+|z|²), H(u)ᵢⱼ = ∂ᵢ∂̄ⱼu, c_n = n!/πⁿ, ⟨Hw,w⟩ = Σ Hᵢⱼwᵢw̄ⱼ, N = N_k = C(n+k,n).

Checks of the constants: `complexHessian` is ∂ᵢ∂̄ⱼu: ¼[xᵢxⱼ + yᵢyⱼ + i(xᵢyⱼ - yᵢxⱼ)]. det H(ℓ) = (1+|z|²)^{-n-1} (symbolic, n ≤ 3), and c_n∫_{|z|<R}det H(ℓ) = (R²/(1+R²))ⁿ, because this is the primitive in polar coordinates (|S^{2n-1}| = 2πⁿ/(n-1)!). Total 1.

# 1. Step 2.1, φ ∈ 𝒲

**(a)** φ → ∞, so it has a minimum b; the constant e^{mb/2} is a competitor of degree 0 ≤ m. Pφ ≤ φ is trivial. Let M = max_{|z|≤1}φ and |z| > 1: q(ζ) = p(ζz/|z|) has |q|² ≤ e^{mM} on the closed unit disc and degree ≤ m; the maximum principle for ζ^m q(1/ζ) gives |p(z)|² ≤ e^{mM}|z|^{2m}, so (1/m)log|p(z)|² ≤ M+log|z|² ≤ M+ℓ. If |z| ≤ 1, Pφ ≤ φ ≤ M. Correct.

**(b)** Given ε. For |h| ≤ 1, ℓ(w+h) ≤ ℓ(w)+log 3. Choose R with ℓ(w) ≥ A+M+log 3 for |w| ≥ R: there (1/m)log|p(w+h)|² ≤ ℓ(w+h)+M ≤ 2ℓ(w)-A ≤ φ(w). Then δ ≤ 1 from the uniform continuity of φ on B_{R+1}: for |w| ≤ R, |h| < δ, ≤ φ(w+h) ≤ φ(w)+ε. So e^{-mε/2}p(·+h) is a competitor and Pφ(z+h) ≤ Pφ(z)+ε for all z; the opposite inequality with -h at z+h. Correct.

**(c)** (m,p) with p(z+h) ≠ 0, (m',q) with q(z-h) ≠ 0; r(w) = p(w+h)^{m'}q(w-h)^m e^{-mm'C|h|²/2}, degree ≤ mm'+mm'. |r(w)|² ≤ exp(mm'(φ(w+h)+φ(w-h)-C|h|²)) ≤ e^{2mm'φ(w)}, r(z) ≠ 0, so 2mm'Pφ(z) ≥ m'log|p(z+h)|²+m log|q(z-h)|²-mm'C|h|². Divide by mm' and take the two suprema. Correct, same constant C.

**(d)** Sub-mean inequality of P: for a competitor with p(z) ≠ 0, Jensen on ζ ↦ p(z+ζw) gives (1/m)log|p(z)|² ≤ mean of (1/m)log|p|² ≤ mean of P (P continuous, so integrable). It passes to P∗ρ_ε by Fubini, so H(P∗ρ_ε) ≥ 0. Second differences ≤ C|h|² pass to averages of translates, so D²(v,v) ≤ C|v|². From D²(v,v)+D²(iv,iv) = 4⟨Hv,v⟩ ≥ 0: D²(v,v) ≥ -C|v|². So the symmetric form has norm ≤ C, and |Hᵢⱼ| ≤ C. With g = P∗ρ_ε-P∗ρ_ε', |g| ≤ η, |D²g| ≤ 2C: |Dg(z)h| ≤ |g(z+h)-g(z)|+C|h|² ≤ 2η+C|h|², so |Dg| ≤ 2√(2ηC) → 0. So P ∈ C¹ with C-Lipschitz gradient, and in the limit |P(z+h)+P(z-h)-2P(z)| ≤ C|h|². Correct.

**(e)** G = DP is Lipschitz, so differentiable a.e.; let A = DG(z₀). G(z₀+w) = G(z₀)+Aw+o(|w|); integration on segments gives P(z₀+w) = P(z₀)+G(z₀)w+½A(w,w)+o(|w|²). A is symmetric (`second_derivative_symmetric_of_eventually`: P is differentiable near z₀ and DP at z₀). D²(P∗ρ_ε)(z₀)v = ∫(G(z₀-y))Dρ_ε(y)v dy: constant part 0, linear part Av exactly, rest o(ε)·‖Dρ_ε‖₁ = o(ε)O(1/ε). So D²(P∗ρ_ε)(z₀) → A, H(P∗ρ_ε)(z₀) → H(P)(z₀) ≥ 0, entries ≤ C. Correct. (One order of derivative on ρ_ε is simpler than the two of the plan.)

Awkward in Lean: (d)-(e), about 5 different limits. Only this output is used later: |second differences of P| ≤ C|h|², smooth psh u_i → P uniformly with |H(u_i)| ≤ C, and a.e. H(u_i)(z) → H(z) ≥ 0 together with the expansion of P at z. Do not define H(P) through `fderiv (fderiv P)`; carry H as a function. The scaffold (`exists_regularization`) does this.

# 2. Steps 2.2 and 2.3

**2.3.** Piola. adj(H)ⱼᵢ is the cofactor of Hᵢⱼ = det(H with column j replaced by eᵢ). Apply ∂ᵢ and sum: Σ_{b≠j}Σᵢ det(col j = eᵢ, col b = ∂ᵢH_{·b}). Here (∂ᵢH_{·b})_a = ∂ᵢ∂_a(∂̄_b w) =: S_{ai}, symmetric. For an alternating bilinear D, Σᵢ D(eᵢ,Seᵢ) = Σ_{i,a}S_{ai}D(eᵢ,e_a) = 0. This is probably the shortest Lean proof: `Matrix.det` with `updateCol`, no permutations. For ∂̄ⱼ, the same with rows. Symbolic check for n = 1, 2, 3; with the index interchanged (Σⱼ∂ⱼ adjⱼᵢ) the sum is not 0.
Then tr(adj H(w)·H(g)) = Σ adjⱼᵢ∂ᵢ∂̄ⱼg and ∫f Σ adjⱼᵢ∂ᵢ∂̄ⱼg = -∫Σ adjⱼᵢ ∂ᵢf ∂̄ⱼg = ∫g Σ adjⱼᵢ∂̄ⱼ∂ᵢf. One of f, g has compact support, no matter which: 2.4 uses it with f of compact support and g = u-v not. d/ds det(B+sD) = tr(adj(B+sD)D) and the fundamental theorem of calculus. Correct.

**2.2.** Given R, ε. w is bounded below on the compact ball, so A exists with v = (1+ε)ℓ-A ≤ w-2 on B_R. Far away v-w ≥ εℓ-A-C ≥ 2, for |z| ≥ R'. ṽ = v+θ(w-v): H(ṽ) = (1-θ')H(v)+θ'H(w)+θ''∂(w-v)⊗∂̄(w-v) ≥ 0. ṽ = w on B_R, ṽ = v for |z| ≥ R', so g = ṽ-v has compact support and 2.3 with f = 1 gives ∫(det H(ṽ)-det H(v)) = 0 (on a large ball, no integrability needed). c_n∫_{B_R}det H(w) ≤ c_n∫_{B_{R'}}det H(ṽ) = c_n∫_{B_{R'}}det H(v) ≤ (1+ε)ⁿ. ε → 0, then R → ∞. Correct. Fatou for Pφ: P∗ρ_ε ≤ ℓ∗ρ_ε+M ≤ ℓ+M+log 3 for ε ≤ 1. Correct.

Simpler: θ' = `Real.smoothTransition` gives θ(s) = 0 for s ≤ 0, θ(s) = s-c₀ for s ≥ 1; the constant c₀ disappears in H. No bump with two integrations.
State it once in the general form, it is used three times (here, section 9, section 11):
**(COMP)** u, v smooth psh on E, v ≤ u-1 on B_R, v ≥ u+1 for |z| ≥ R' ≥ R. Then ∫_{B_R}det H(u) ≤ ∫_{B_{R'}}det H(v). (ṽ = v+θ(u-v).)

# 3. Step 2.4

Exact statement (P1): for f ∈ C_c^∞(E) there is C(f) such that for ALL smooth psh u, v on E for which there are constants a, b with u ≤ ℓ+a, v ≤ ℓ+b: |∫f(det H(u)-det H(v))| ≤ C(f)·sup_{supp f}|u-v|. C(f) does not depend on a, b.
Proof. w_s = (1-s)v+su is smooth psh, ≤ ℓ+max(a,b). By 2.3 the left side is |∫₀¹∫(u-v)tr(adj H(w_s)H(f))|. adj of a psd matrix is psd, so |tr(adj H(w_s)H(f))| ≤ ‖H(f)‖tr adj H(w_s), and H(f) = 0 outside supp f. On B_R ⊃ supp f the eigenvalues of H(ℓ) are (1+|z|²)⁻¹ (n-1 times) and (1+|z|²)⁻², so H(ℓ) ≥ a_R I, a_R = (1+R²)⁻². For M ≥ 0 with eigenvalues λ: a tr adj M = a e_{n-1}(λ) ≤ Π(λᵢ+a). So a_R tr adj H(w_s) ≤ det(H(w_s)+H(ℓ)) = 2ⁿdet H((w_s+ℓ)/2), and (w_s+ℓ)/2 ≤ ℓ+const: integral ≤ 2ⁿ/c_n. C(f) = 2ⁿ sup‖H(f)‖/(a_R c_n). Correct; the constants a, b enter only through "some constant exists" in 2.2.

With Pφ: apply it to u_i = P∗ρ_{ε_i} (smooth psh, ≤ ℓ+const). ∫f det H(u_i) → ∫f det H(Pφ) by dominated convergence (bounded, supp f compact), sup_{supp f}|u_i-v| → sup|Pφ-v|. Correct, for one or both functions.

Scaled version, needed in 9 and 11: if u, v ≤ Lℓ+const, L > 0, the constant is L^{n-1}C(f) (apply it to u/L, v/L).

Simpler: tr(adj M·N) ≤ det(M+N) for M, N ≥ 0 (20000 random tests, also singular matrices), with N = H(ℓ) directly and -ΛH(ℓ) ≤ H(f) ≤ ΛH(ℓ). Then a_R and the eigenvalues of H(ℓ) are not needed, only H(ℓ) > 0 and compactness.

# 4. Step 2.5(a), (b)

(a) q(w) = p(z+w)p(z-w), |q(0)| ≤ mean of |q| on |w| < r. -φ(z) ≤ -½(φ(z+w)+φ(z-w))+½C|w|². So |p(z)|²e^{-kφ(z)} ≤ e^{kCr²/2}·vol(B_r)⁻¹∫_{B_r}|p(z+w)|e^{-kφ(z+w)/2}|p(z-w)|e^{-kφ(z-w)/2}dw ≤ e^{kCr²/2}·n!/(πⁿr^{2n})·‖p‖². r = k^{-1/2}: C' = e^{C/2}n!/πⁿ. Correct, z ∈ E arbitrary. (r = (Ck)^{-1/2} if C ≥ 1: C' = e^{1/2}Cⁿn!/πⁿ. Only a remark; C' may depend on everything except k and p.)

(b) ‖p‖ = 1 ⇒ |p|² ≤ C'kⁿe^{kφ} on E ⇒ p/√(C'kⁿ) is a competitor with m = k ⇒ |p|² ≤ C'kⁿe^{kPφ}. φ-Pφ ≥ 0 and ≥ (2ℓ-A)-(ℓ+M) = ℓ-A'. For k ≥ n+1: k^{-n}B_k ≤ C'e^{-(n+1)(φ-Pφ)} ≤ C'e^{(n+1)A'}(1+|z|²)^{-n-1}, integrable, one function for all k. Off D the bound tends to 0. Correct.

# 5. Step 2.5(c), (d)

**(c), in full.** D = {Pφ = φ} is closed. f = φ-Pφ ≥ 0.
1. Second differences: φ ≤ C|h|², -Pφ ≤ C|h|² (end of 2.1(d)); so f(a+h)+f(a-h)-2f(a) ≤ 2C|h|². For a ∈ D, f(a) = 0, f ≥ 0: f(a+h) ≤ 2C|h|².
2. z₀ a density point of D. For 0 < η < 1 there is r₀ such that for |w| < r₀ the ball B(z₀+w,η|w|) meets D; if not, B(z₀,(1+η)|w|) has a part of proportion ≥ (η/(1+η))^{2n} outside D for arbitrarily small |w|. So f(z₀+w) ≤ 2Cη²|w|²: f(z₀+w) = o(|w|²). In Mathlib `IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div` (S = D, K = 1/η, centres z₀+w, radii η|w|) gives it directly; then η = 1/m, countable intersection.
3. Expansion of P at z₀ (2.1(e)) and f = o(|w|²): ½(φ(z₀+w)+φ(z₀-w)) = φ(z₀)+½D²P(w,w)+o(|w|²), because φ(z₀) = P(z₀). (An equality; the plan claims only ≤, which is what is used.)
4. ½D²P(w,w) = ⟨Hw,w⟩+Re b(w), Hᵢⱼ = ∂ᵢ∂̄ⱼP, b(w) = Σ(∂ᵢ∂ⱼP)wᵢwⱼ, a holomorphic quadratic form. Checked numerically with random forms.
5. deg p ≤ k, q(w) = p(z₀+w)p(z₀-w)e^{-kb(w)}, holomorphic, q(0) = p(z₀)². ω(w) = e^{-k⟨Hw,w⟩} is invariant under w ↦ e^{iθ}w, so |q(0)|∫_{|w|<ρ}ω ≤ ∫_{|w|<ρ}|q|ω (mean on each circle, Fubini). With ρ = R/√k and -k(Re b+⟨Hw,w⟩) = kφ(z₀)-½k(φ(z₀+w)+φ(z₀-w))+k·o(|w|²): |p(z₀)|²e^{-kφ(z₀)}·k^{-n}I_R ≤ e^{σ_k}‖p‖², I_R = ∫_{|w|<R}e^{-⟨Hw,w⟩}, σ_k = k·sup_{|w|<R/√k}|o(|w|²)| → 0 for R fixed. The error does not depend on p, so p = p_k extremal is allowed.
6. k → ∞: limsup k^{-n}B_k(z₀) ≤ 1/I_R; then R → ∞: I_R ↑ Π(π/λᵢ) = πⁿ/det H, or ∞ if some λᵢ = 0. Correct, also for det H = 0. The order cannot be interchanged, and it is not.

Simpler (recommended): absorb the error in the Hermitian part. For δ > 0 there is r₀ > 0 with error ≤ δ|w|² for |w| < r₀. Take the fixed ball |w| < r₀ and the weight e^{-k⟨(H+δ)w,w⟩}: k^{-n}B_k(z₀) ≤ 1/∫_{|w|<r₀√k}e^{-⟨(H+δ)w,w⟩} → det(H+δ)/πⁿ, then δ → 0. No R, no σ_k, no infinite Gaussian integral: only positive definite matrices, where the substitution w ↦ (H+δ)^{1/2}w, `LinearMap.det_restrictScalars` and `GaussianFourier.integral_rexp_neg_mul_sq_norm` suffice.

**(d)** g_k = B_k/N_k, ∫g_k = 1 for k ≥ n+1 (∫B_k = dim 𝒫_k = N_k), kⁿ/N_k ≤ n! and → n!, so g_k ≤ G integrable and limsup g_k ≤ g a.e., g = c_n det H(Pφ) (on D by (c); off D the limit is 0 ≤ g). ∫g ≤ 1 by 2.2. The argument of the plan (reverse Fatou for g_k, then for (M±f)g_k ≥ 0, dominated by 2MG) is correct, and gives det H(Pφ) = 0 a.e. off D because 1 ≤ ∫1_D g ≤ ∫g ≤ 1.
Simpler: (g_k-g)⁺ → 0 a.e. and ≤ G, so ∫(g_k-g)⁺ → 0; ∫(g_k-g) = 1-∫g ≥ 0, so ∫(g_k-g)⁻ ≤ ∫(g_k-g)⁺ → 0. So g_k → g in L¹(E): all bounded measurable f at once, no D, no reverse Fatou.
Numerical test (n = 1, φ = |z|⁴-|z|², not psh near 0; D = {½ ≤ |z|² ≤ 1}, limit density (4|z|²-1)/π): L¹ distance .656, .329, .161, .079 for k = 10, 40, 160, 640.

# 6. Step 2.6

V = 2·siciak K: a competitor of siciak with |p(z)| ≥ 1 has the value (2/deg p)log|p(z)|, one with |p(z)| < 1 has 0, which p = 1 attains in V; conversely deg p ≤ m makes (1/m)log|p|² ≤ (2/deg p)log⁺|p|, and constants give ≤ 0. In Lean the supremum must be proved bounded above first (sSup), by (a) and (b).

**(a)** B(a,r) ⊂ K (real ball). x = (1-s)b+sa ∈ K_s, b ∈ K ⇒ B(x,sr) = (1-s)b+sB(a,r) ⊂ K. Let η ≤ ½, |ζ-x| ≤ ηsr, x ∈ K_s, ζ ∈ ℂⁿ. Re ζ has depth ≥ (1-η)sr, |Im ζ| ≤ ηsr; on the line through Re ζ with direction Im ζ, |q| ≤ 1 on [-(1-η)sr,(1-η)sr] and Bernstein-Walsh at the point i|Im ζ| gives V(ζ) ≤ 2arsinh(η/(1-η)) ≤ 4η. For z = b+v, |v| ≤ ηsr, the points a+v+τ(b-a), 0 ≤ τ ≤ 1-s, are at distance |v| from K_s (a+τ(K-a) ⊂ K_s for τ ≤ 1-s, because K is convex and a ∈ K). One variable on [0,1-s], evaluated at 1: x = (1+s)/(1-s), x+√(x²-1) = (1+√s)/(1-√s). So V(z) ≤ 4η+2log((1+√s)/(1-√s)). First s, then η, δ = ηsr. Correct.
**(b)** V ≤ 1 on a complex ball B(a,δ): V ≤ 1+2log⁺(|z-a|/δ) ≤ ℓ+C. For |h| < δ, x ∈ K: |p(x+h)|² ≤ e^{mε}, so V(z+h) ≤ V(z)+ε for all z ∈ E. Correct.
**(c)** K ⊂ B_{R₀}: ℓ(z) ≤ log(2+2R₀²)+2d(z,K)². So V ≤ C₂+2d², and for d ≥ δ(ε), V ≤ (C₂/δ²+2)d²: j(ε) = C₂/δ(ε)²+2. For d < δ, V ≤ ε. So V-ε ≤ φ_j on E; e^{-mε/2}p is a competitor of φ_j for every competitor p of V; Pφ_j ≤ V since φ_j = 0 on K. Correct.

# 7. Step 2.7

Gram determinants: G(ν,φ)_{αβ} = ∫z^αz̄^βe^{-kφ}dν is positive definite iff no nonzero p ∈ 𝒫_k vanishes ν-a.e. True for dV, and for dx on Ω (a complex polynomial that vanishes on an open set of ℝⁿ is 0).
**(G1)** det G ≤ c^N det G'. **(G2)** sᵢ orthonormal for φ and orthogonal for φ', λᵢ = ‖sᵢ‖²_{φ'}: L_k(ν,φ')-L_k(ν,φ) = -(kN)⁻¹Σlog λᵢ, and Jensen with the probability |sᵢ|²e^{-kφ}ν: -log λᵢ ≤ k∫(φ'-φ)|sᵢ|²e^{-kφ}dν. Sum. Needs φ'-φ integrable for |sᵢ|²e^{-kφ}ν: here it is bounded. A linear lower bound e^{-kh} ≥ 1-kh does not replace Jensen (log(1-x) ≤ -x is in the wrong direction). Correct.

ψ = φ_j+tũ ∈ 𝒲: second differences ≤ (2j+t sup‖D²ũ‖)|h|².
- (S1) G2 with φ = 0, φ' = tu, ν = μ. Correct.
- (S2) ∫_Ω|p|²e^{-ktu}dx = ∫_Ω|p|²e^{-kψ}dx ≤ vol(Ω)C'kⁿ∫_E|p|²e^{-kψ}dV; G1. C' depends on j, t. Correct.
- (S3) M = C_{BM}k^{N₀}∫_Ω|p|² ≥ 0 (C_{BM} > 0 follows from p = 1); complex p = p₁+ip₂, |p|² = p₁²+p₂² on ℝⁿ; from Ω to K by continuity. p/√M is a competitor of V (M = 0 ⇒ p = 0). φ_j-V ≥ max(-ε, ℓ-A'') ⇒ ∫e^{-k(φ_j-V)}dV ≤ C(j)e^{kε} for k ≥ n+1. G(dV,φ_j) ≤ C(j)C_{BM}k^{N₀}e^{kε}G(μ,0) ⇒ L_k(μ,0) ≤ L_k(dV,φ_j)+ε+k⁻¹log(C(j)C_{BM}k^{N₀}). Correct.
- (S4) G2 at ψ with φ' = φ_j: L_k(dV,φ_j)-L_k(dV,ψ) ≤ -t∫ũdβ_k^ψ. Correct.
- (S5) t∫u dβ_k^μ ≥ t∫ũdβ_k^ψ-ε-o_{k,j,t}(1). Divide by t, k → ∞ with j, t, ũ fixed, 2.5(d) for ψ. Correct.
- (S6) Pφ_j-t‖ũ‖ ≤ Pψ ≤ Pφ_j+t‖ũ‖, so |Pψ-V| ≤ t‖ũ‖+ε. By 2.4: liminf_k∫u dβ_k^μ ≥ c_n∫ũdet H(u_i)-c_nC(ũ)(t‖ũ‖+ε+sup_{supp ũ}|V-u_i|)-ε/t; limsup in i. Here P1 is essential: Pψ ≤ ℓ+M with M that depends on j and t. Then ε → 0 (j = j(ε)) with t fixed, then t → 0. With -ũ: limsup_k ≤ liminf_i. So limsup_k ≤ liminf_i ≤ limsup_i ≤ liminf_k. Correct.

| constant | depends on | fate |
|---|---|---|
| C' (S2), C(j) (S3), G and k₀ in 2.5(d) | j, t, ũ | killed by k → ∞ |
| ε in (S3) | j ≥ j(ε) | divided by t: ε → 0 with t fixed |
| C(ũ) of 2.4 | ũ, n only | multiplied by t‖ũ‖+ε |

Numerical test of the signs (n = 1, K = [-1,1], u = ±x²e^{-x²/2}, k = 10, 20, 40, j = 20, 60, t = .5, .2): all four slacks are ≥ 0, those of (S1), (S4) are between .0009 and .009.

Awkward in Lean: G2 (diagonalization). If e is an orthonormal basis for φ and U diagonalizes ⟨eⱼ,eᵢ⟩_φ', then Ue is the basis; `bergmanFun` must be independent of the orthonormal basis.

# 8. Step 2.8

u_{i+1} ≤ V+3·4^{-i-1} ≤ V+4^{-i} ≤ u_i. Correct. V is continuous, so pluriGreen = siciak = V/2 (`limsup` along 𝓝 z of a continuous function). u_i/2 is admissible for W = E, det H(u_i/2) = 2^{-n}det H(u_i), so c_n∫ũdet H(u_i) → a∫u dμeq with a = 2ⁿc_n/c, one constant for all ũ. β_k^μ lives on K, so 1 = lim∫ũ_R dβ_k^μ = a∫ũ_R dμeq, R → ∞: a = 1. μeq is a probability on ℝⁿ, its support need not be known. f ∈ C_c(ℝⁿ): extend by f(x)χ(y), mollify in ℂⁿ, uniform approximation, both sides have mass 1. Correct.
Small points: K_k (real kernel) equals the complex kernel on ℝⁿ (a real orthonormal basis is a complex one), dimPoly n k = N_k. n = 0 apart: any probability measure on a point is the Dirac mass, and N⁻¹K_k(x,x)μ is the same.

# 9. Step 2.9, the local version, written out

**Gluing lemma (GLUE).** 0 < r < R, a ∈ E, M ≥ 0. There are B > 0, A, depending only on r, R, M, such that for every g : E → ℝ, C^∞ with H(g) ≥ 0 on a neighbourhood W of the closed ball B̄(a,R), |g| ≤ M on B̄(a,R), there is ĝ smooth psh on E with: ĝ = g near B̄(a,r); ĝ = λ := Bℓ(·-a)-A for |z-a| ≥ (r+R)/2; ĝ ≥ g on B(a,R).
Proof. R' = (r+R)/2, r < r' < R', γ = log(1+R'²)-log(1+r'²) > 0, B = 2(M+1)/γ, A = B log(1+r'²)+M+1. For |z-a| ≤ r', λ ≤ -M-1 ≤ g-1. For R' ≤ |z-a| ≤ R, λ ≥ Bγ-M-1 = M+1 ≥ g+1. ĝ = λ+θ(g-λ) on B(a,R), ĝ = λ for |z-a| ≥ R'; the two agree on the common part since θ = 0 on (-∞,-1]. psh as in 2.2. ĝ = g on B(a,r') (θ(s) = s; with the shifted θ of section 2 add c₀ to ĝ: all three properties hold, λ replaced by λ+c₀). ĝ ≥ g because θ(s) ≥ s, by convexity. ∎ (The radius r' > r is a precision: the Hessians must agree at the boundary points of the ball too.)

**Local weak continuity.** W ⊂ E open, B̄(a,R) ⊂ W, 0 < r < R, M ≥ 0, f ∈ C_c^∞(E) with supp f ⊂ B̄(a,r). There is C = C(f,r,R,M) such that for all u, v, C^∞ on W with H ≥ 0 there and |u|, |v| ≤ M on B̄(a,R): |∫f(det H(u)-det H(v))| ≤ C sup_{supp f}|u-v|.
Proof. û, v̂ from GLUE with the same B, A. Near supp f, û = u, v̂ = v, so the integral is the one of û, v̂. ℓ(z-a) ≤ ℓ(z)+log(2+2|a|²), so û, v̂ ≤ Bℓ+const (outside a compact set they are λ). The scaled version of 2.4: C = B^{n-1}C(f). ∎ The sketch of the plan is correct.

**Existence.** K compact, V finite (in the sense of P3) and continuous; then V is uniformly continuous, ≤ ℓ+C. Let v_i be smooth psh, v_i → V uniformly. For f ∈ C_c^∞(E), c_n∫f det H(v_i) is Cauchy by 2.4; the masses are ≤ 1, so this extends to f ∈ C_c(E) and defines a positive functional: a measure m, mass ≤ 1.
*m is a probability carried by K.* If there is a measure on K with Bernstein-Markov (closure of Ω, dx), 2.7 gives ∫f dβ_k^μ → ∫f dm and β_k^μ are probabilities on the compact K. In general (P2) use the weights φ_j: by 2.5(d), m_j = c_n det H(Pφ_j)dV is a probability carried by {Pφ_j = φ_j} ⊂ {j d(z,K)² ≤ V ≤ C₁+2d²} ⊂ {d² ≤ C₁/(j-2)} (case φ = 0; with a weight add -min φ), and |Pφ_j-V| → 0 uniformly, so ∫f dm_j → ∫f dm by 2.4. So no Bernstein-Markov measure is needed.
*m is the Monge-Ampère measure in the sense of the definition.* W open, u_j smooth psh on W, decreasing to V on W, f ∈ C_c(E), S = supp f ⊂ W.
 1. f smooth: finite cover of S by balls B(a_l,r_l) with B̄(a_l,R_l) ⊂ W, smooth partition of unity, so supp f ⊂ B̄(a,r). On B̄(a,R): V ≤ u_j ≤ u_0, so |u_j| ≤ M for all j, and u_j → V uniformly (Dini; V is continuous). Local weak continuity for u_j and v_i: |∫f(det H(u_j)-det H(v_i))| ≤ C(sup|u_j-V|+sup|v_i-V|). So c_n∫f det H(u_j) → ∫f dm.
 2. f continuous: χ ∈ C_c^∞(W), χ ≥ 0, χ = 1 on a neighbourhood S' of S; f_δ smooth, supp in S', |f-f_δ| ≤ δχ. |∫(f-f_δ)det H(u_j)| ≤ δ∫χdet H(u_j), bounded in j by step 1. This point is missing in the plan; it is easy.
For V/2 the constant of the definition is c = 2ⁿc_n; n = 0: c = 1. The integrand in Lean is over E with junk values of the Hessian outside W, where f = 0. ∎

# 10. Step 2.10, in full

**Hypotheses.** K ⊂ E compact, not empty; μ finite, μ(E∖K) = 0; φ : K → ℝ continuous; V = V_{K,φ};
(H1) **(P3)** there is C with |p|² ≤ e^{m(ℓ+C)} on E for every competitor (m,p). It must be a hypothesis: with `sSup` in ℝ an infinite envelope has the junk value 0. Example: K = {0} ⊂ ℂ, φ = 0, μ = δ₀: Bernstein-Markov holds, `polyEnvelope` is 0 everywhere, so continuous and ≤ ℓ, but the true envelope is ∞ and the Gram determinants are 0 for k ≥ 1, so the proof stops. If V is truly finite and bounded on one ball, (H1) follows (2.1(a)). The scaffold has it (`HasGrowthBound`).
(H2) V is continuous.
(H3) for ε > 0 there is C_ε with |p|²e^{-kφ} ≤ C_εe^{εk}∫|p|²e^{-kφ}dμ on K, deg p ≤ k, k ≥ 1.
V ≤ φ on K is automatic. V is uniformly continuous on E automatically: uniformly near K, |p(x+h)|² ≤ e^{mV(x+h)} ≤ e^{m(φ(x)+ε)}, x ∈ K, |h| < δ; so V(z+h) ≤ V(z)+ε for all z.
Gram(μ,φ) is positive definite: if p ≠ 0 and p = 0 μ-a.e., (H3) gives p = 0 on K, then all multiples cp are competitors, against (H1).

**The weights.** φ_j(z) = min_{a∈K}(φ(a)+j|z-a|²). Continuous; with a optimal at z, φ_j(z±h) ≤ φ(a)+j|z±h-a|², so second differences ≤ 2j|h|²; φ_j ≥ min φ+j d(z,K)² ≥ 2ℓ-A_j. So φ_j ∈ 𝒲, and φ_j+tũ too. **(P4)** φ_j ≤ φ on K; equality is false in general.

**2.6(c) for this case.** For ε there is j(ε) with V-ε ≤ φ_j on E for j ≥ j(ε). Let ω be the modulus of continuity of V and δ with ω(δ) ≤ ε. For a ∈ K: if |z-a| ≤ δ, V(z) ≤ V(a)+ε ≤ φ(a)+ε. If |z-a| > δ, V(z) ≤ ℓ(z)+C ≤ C₁+2|z-a|² ≤ φ(a)+(C₁-min φ)⁺+2|z-a|² ≤ φ(a)+j|z-a|² for j ≥ 2+(C₁-min φ)⁺/δ². Minimum over a ∈ K. So V-ε ≤ Pφ_j (competitors of V times e^{-mε/2}), and Pφ_j ≤ V since φ_j ≤ φ on K. So |Pφ_j-V| ≤ ε.

**S1-S6.** ũ ∈ C_c^∞(E,ℝ), t > 0, ψ = φ_j+tũ, β_k^μ = N_k⁻¹B_k^{μ,φ}μ.
- (S1) t∫ũdβ_k^μ ≥ L_k(μ,φ+tũ)-L_k(μ,φ).
- (S2) on K ψ ≤ φ+tũ, so ∫|p|²e^{-k(φ+tũ)}dμ ≤ ∫|p|²e^{-kψ}dμ ≤ μ(K)C'kⁿ∫_E|p|²e^{-kψ}dV. So L_k(μ,φ+tũ) ≥ L_k(dV,ψ)-k⁻¹log(μ(K)C'kⁿ).
- (S3) M = C_εe^{εk}∫|p|²e^{-kφ}dμ: |p|² ≤ Me^{kφ} on K ⇒ |p|² ≤ Me^{kV} on E ⇒ ∫|p|²e^{-kφ_j}dV ≤ M∫e^{-k(φ_j-V)}dV ≤ MC(j)e^{εk}, since φ_j-V ≥ max(-ε,ℓ-A''). So L_k(μ,φ) ≤ L_k(dV,φ_j)+2ε+k⁻¹log(C_εC(j)).
- (S4) L_k(dV,ψ)-L_k(dV,φ_j) ≥ t∫ũdβ_k^ψ.
- (S5) liminf_k∫ũdβ_k^μ ≥ c_n∫ũdet H(Pψ)-2ε/t.
- (S6) |Pψ-V| ≤ t‖ũ‖+ε, the end is the same with 2ε/t in place of ε/t.
So **C_εe^{εk} is enough**, and any factor M_k with k⁻¹log M_k → 0. This is the form of `BernsteinMarkov` in MR3805019 (B_k ≤ C_εe^{εk} on the support gives (H3)).
In (S6) the u_i need to converge only uniformly on supp ũ. The identification as in 2.8 (there V, not V/2, and ν is normalized by ν(univ)⁻¹).
For MR3805019 with M = ℝⁿ, φ = 0: `IsLelong.le_of_bernsteinWalsh` with D = e^{V(z)/2} (≥ 1 since V ≥ 0) gives u(z) ≤ V(z). Read: correct. In the other direction (1/m)log|p|² is not bounded below, so use max((1/m)log|p|², min φ), which is in `lelongBelow`. For φ ≠ 0 that theorem does not suffice.

# 11. A shorter variant (A') for K ⊂ ℝⁿ. Mine, nobody else has read it

Idea: use only **smooth psh** weights on E. For these no envelope is needed: the bound of 2.5(c) holds at every point, and 2.2 bounds the total mass. The perturbation φ_j+tũ is not psh, but on K ⊂ ℝⁿ only the values of ũ on ℝⁿ count, and u(x)+Λ|y|² is psh for Λ large, for u AND for -u.
It removes: 2.1(b)-(e), 𝒲, φ_j and 2.6(c), Rademacher, density points, 2.4 for Pφ. It adds: GLUE (needed for 2.9 anyway) and the lower bound for the mass (COMP again). It keeps: 2.2-2.4, 2.6(a)(b), G1, G2, 2.8, and the mollification of V. It covers both targets (A, and the convex case or any K ⊂ ℝⁿ with V continuous in MR3805019), with weights and with C_εe^{εk}. It does not cover K ⊂ ℂⁿ not in ℝⁿ, where it gives only one inequality, for psh test functions.

Hypotheses as in section 10 with K ⊂ ℝⁿ (u for functions on ℝⁿ, z = x+iy). V ≤ ℓ+C, V uniformly continuous, V sub-mean, and V ≥ ℓ-C (competitors z_i/R₀ and constants).

**(1) Weights.** u ∈ C_c^∞(ℝⁿ), M₂ = max|u|. ũ(x+iy) = u(x)+Λ|y|², H(ũ) = ¼D²u+½ΛI ≥ 0 for Λ ≥ ½ sup‖D²u‖. K ∪ supp u ⊂ B(0,r). GLUE (a = 0) gives h smooth psh on E, fixed from now on: h = ũ near B̄(0,r) (so h = u on K), h ≥ ũ on B(0,R), h = Bℓ-A ≥ M₂ outside. So h ≥ -M₂ on E, h ≤ Bℓ+C, and h ≥ u on ℝⁿ.
For 0 < ε, t ≤ 1 let v be smooth psh with |v-V| ≤ ε on E, φ' = v+εℓ, ψ = φ'+th. Both smooth psh, (1+ε)ℓ-C ≤ φ', ψ ≤ (1+ε+tB)ℓ+C.

**(2) Bergman measures of such a ψ** (smooth psh, (1+ε)ℓ-C₃ ≤ ψ ≤ Lℓ+C₃). For kε ≥ n+1, 𝒫_k ⊂ L²(e^{-kψ}dV). g_k = B_k/N_k.
 - Upper bound: on a compact set ψ has bounded second derivatives, so B_k ≤ C'kⁿ there (2.5(a) with r ≤ 1; or `weighted_submean` of MR3805019, `Hormander/Levi.lean`, which asks only an upper bound of the Levi form). On the unit ball this gives |p|² ≤ C'kⁿe^{kM}‖p‖², hence |p|² ≤ C'kⁿe^{k(M+ℓ)}‖p‖² on E and B_k ≤ C'kⁿe^{k(C₄-εℓ)}. For εℓ ≥ C₄ this is ≤ C'kⁿe^{k₀(C₄-εℓ)}, k₀ε ≥ n+1. So g_k ≤ G integrable. No global bound of D²ψ is needed.
 - limsup g_k ≤ g := c_n det H(ψ) at every point: 2.5(c) from item 3 on, with the Taylor formula of the smooth ψ.
 - ∫g ≤ Lⁿ (2.2 for ψ/L).
 - So for 0 ≤ f ≤ F bounded: ∫fg_k = F-∫(F-f)g_k ≥ F-∫(F-f)g-F∫(g_k-g)⁺, so **liminf ∫fg_k ≥ ∫fg-F(Lⁿ-1)**.

**(3) Chain.** κ = sup_Kℓ. (S1) as before. (S2) on K ψ = v+εℓ+tu ≤ φ+tu+ε(1+κ), so L_k(μ,φ+tu) ≥ L_k(dV,ψ)-ε(1+κ)-o(1). (S3) φ'-V ≥ -ε+εℓ, so ∫e^{-k(φ'-V)} ≤ e^{kε}/c_n for kε ≥ n+1 and L_k(μ,φ) ≤ L_k(dV,φ')+2ε+o(1). (S4) L_k(dV,ψ)-L_k(dV,φ') ≥ t∫h dβ_k^ψ (h is integrable: 0 ≤ h+M₂ ≤ Bℓ+C, g_k ≤ G and k large). Hence
 liminf_k∫u dβ_k^μ ≥ liminf_k∫h dβ_k^ψ-ε(3+κ)/t.
Let χ ∈ C_c^∞(E), 0 ≤ χ ≤ 1, f = χ(h+M₂) ∈ C_c^∞, F = max f. h ≥ f-M₂, so by (2) with L = 1+ε+tB:
 liminf_k∫u dβ_k^μ ≥ c_n∫f det H(ψ)-M₂-F(Lⁿ-1)-ε(3+κ)/t.
By 2.4 (scaled), |∫f det H(ψ)-∫f det H(u_i)| ≤ C(f,B)(ε(1+max_{supp f}ℓ)+t max_{supp f}|h|+sup_{supp f}|V-u_i|). i → ∞, ε → 0, t → 0 (f, F, B, h do not depend on ε, t, i):
 **(∗) liminf_k∫u dβ_k^μ ≥ limsup_i c_n∫χ(h+M₂)det H(u_i)-M₂.**

**(4) Mass.** u_i smooth psh, ℓ-C ≤ u_i ≤ ℓ+C. For ε₀, R there is R' = R'(C,ε₀,R) with c_n∫_{B_{R'}}det H(u_i) ≥ (1-ε₀)ⁿ(R²/(1+R²))ⁿ for all i: COMP with u = (1-ε₀)ℓ+A, A = sup_{B_R}(ε₀ℓ)+C+1, v = u_i.

**(5) End of case A.** c_n∫f det H(u_i) → a∫f(toCn x)dμeq, a > 0. (4) gives a ≥ 1. h ≥ u on ℝⁿ and h+M₂ ≥ 0, so (∗) gives liminf_k∫u dβ_k^μ ≥ a∫χ(u+M₂)dμeq-M₂; χ ↑ 1: ≥ a∫(u+M₂)dμeq-M₂ ≥ ∫u dμeq. The same for -u (another Λ and h, the same M₂). So ∫u dβ_k^μ → ∫u dμeq, and then C_c by density. ∎
Here a = 1 is not "for free" as in 2.8: without (4) the two inequalities do not close.

**(6) Existence.** m = lim c_n det H(u_i)dV as in section 9, mass 1 by (4). (∗), χ ↑ 1: liminf_k∫u dβ_k^μ ≥ ∫h dm. u = 0, Λ = 1: 0 ≥ ∫h₀dm with h₀ ≥ 0, h₀ = |y|² on B(0,r), r arbitrary: m is carried by ℝⁿ. Then h ≥ u on ℝⁿ and ±u: β_k^μ → m, so m is carried by K. Then section 9.

Test (n = 1, K = [-1,1], u = ±x², ε = .4, .3, .2, k = 10, 20, 40, v = (1/60)log of the mean of |T_j|², j ≤ 60): the slacks of (S1)-(S4) are ≥ 0; ∫u dβ_k^μ = ±.4999, limit ±½. The inequality of (2) for ψ = 1.3ℓ, f = (1-|z|²/6)⁺: .733, .821, .843, .847 against the lower bound .578.

Against the present scaffold: `exists_regularization`, `HasExpansionAt`, the density hypothesis of `limsup_bergmanFun_le`, `infConv`, and the block "Good weights" of `Envelope.lean` would go; `limsup_bergmanFun_le` would be stated for a smooth psh φ at every point; `exists_tendsto_bergman` would be for K = toCn '' L. The route of the plan is safe as it is; A' is an option, and should have its own check before anybody builds on it.

# 12. What is most delicate in Lean, by step

1. 2.3 Piola: use the alternating argument of section 2 with `updateCol`. For the real part (`.det.re`): det of a Hermitian matrix is real, prove it once.
2. 2.1(d)-(e): the longest chain of soft analysis; disappears in A'.
3. 2.5(c): state it with an error δ|w|² on a fixed ball (section 5), not with o and R.
4. 2.5(d): L¹ convergence through (g_k-g)⁺ and `tendsto_integral_of_dominated_convergence`.
5. 2.4: C(f) quantified before u, v and their growth constants.
6. 2.7: write the inequality for fixed k with all its constants as one lemma, then only take limits. Order of the quantifiers: ∀ũ ∀t ∀ε ∃j ∃C ∀k ≥ n+1.
7. 2.2, GLUE: one lemma for θ and one for H(v+θ(w-v)) ≥ 0, local (on an open set), because section 9 needs it for functions that are smooth only on W.
