# Check of section 11 of `bbwn_plan_check.md` (variant A' for K ⊂ ℝⁿ)

Referee: helper ref-B of w1 (Opus 5.6), 25 Dec 2026. Not the author of section 11 nor of the plan. (1)-(5) were written out again with the constants. **Not checked: (6), existence.** Steps 2.2, 2.3, 2.4, 2.6 of the plan, G1 and G2 are used as statements; I read the proofs of 2.2, 2.4, G1, G2 while using them, and not the Piola identity 2.3.

**Verdict: (1)-(5) are correct. No gap, no false step.** The precisions A1-A7 are for the Lean statements; none changes the argument.

Notation: E = ℂⁿ, z = x+iy, ℓ = log(1+|z|²), c_n = n!/πⁿ, N = N_k, g_k = B_k/N_k, β_k = N_k⁻¹B_kν, κ = sup_K ℓ. K ⊂ ℝⁿ compact, not empty; φ continuous; V = V_{K,φ} continuous, with the growth bound. Used about V: uniformly continuous, sub-mean, V ≤ φ on K, ℓ-C_V ≤ V ≤ ℓ+C_V. Lower bound: b = min_K φ, R₀ ≥ 1 with |zᵢ| ≤ R₀ on K; the competitors e^{b/2} and e^{b/2}zᵢ/R₀ (m = 1) give V ≥ b-log R₀²+log max(1,|z|²/n) ≥ ℓ+b-log R₀²-log(1+n).

## (1) The function h
Data: g ∈ C_c^∞(ℝⁿ) (called u in section 11), M = max|g|, Λ ≥ ½sup‖D²g‖, w(z) = g(x)+Λ|y|².
- H(w) = ¼D²g+½Λ I ≥ -¼‖D²g‖I+½ΛI ≥ 0. Correct (∂ᵢ∂̄ⱼ|y|² = ½δᵢⱼ; for a function of x only, ∂ᵢ∂̄ⱼ = ¼∂ᵢ∂ⱼ).
- θ smooth, 0 ≤ θ' ≤ 1, θ'' ≥ 0, θ = 0 on (-∞,-1], θ(s) = s on [1,∞). Then θ ≥ 0 (θ increasing from 0) and θ(s)-s decreases to 0 at s = 1, so θ(s) ≥ max(s,0), with equality for |s| ≥ 1.
- K ⊂ B̄(0,r), r < R₁ < R, M' = M+ΛR² ≥ |w| on B̄(0,R), γ = log(1+R₁²)-log(1+r²) > 0, B = 2(M'+1)/γ, A = B log(1+r²)+M'+1, λ = Bℓ-A. For |z| ≤ r: λ ≤ -M'-1 ≤ w-1. For |z| ≥ R₁: λ ≥ Bγ-M'-1 = M'+1; so λ ≥ w+1 for R₁ ≤ |z| ≤ R.
- h = λ+θ(w-λ) for |z| < R, h = λ for |z| > R₁. On R₁ < |z| < R both are λ, because w-λ ≤ -1. The two open sets cover E, so h is smooth. H(λ+θ(w-λ)) = (1-θ')H(λ)+θ'H(w)+θ''∂(w-λ)⊗∂̄(w-λ) ≥ 0.
- The definition by pieces is necessary: w-λ → +∞ like Λ|y|² (test: 6918 at z = 60i), so λ+θ(w-λ) without the cut has quadratic growth and is not ≤ Bℓ+C.
- Consequences. h = w = g on K. For x ∈ ℝⁿ: |x| < R gives h ≥ w = g(x); |x| ≥ R gives h = λ ≥ M'+1 > g(x). On E: |z| < R gives h ≥ w ≥ -M; otherwise h ≥ M'+1. h ≤ Bℓ+C with C = max(0, max_{|z|≤R}h). All correct.

For 0 < ε, t ≤ 1: v smooth psh with |v-V| ≤ ε on E; φ' = v+εℓ, ψ = φ'+th. Both smooth psh. φ' ≥ (1+ε)ℓ-C_V-1, ψ ≥ φ'-tM, φ' ≤ (1+ε)ℓ+C_V+1, ψ ≤ (1+ε+tB)ℓ+C. So φ' and ψ satisfy the hypotheses of (2) with L = 1+ε and L = 1+ε+tB.

## (2) ψ smooth psh, (1+ε)ℓ-C₃ ≤ ψ ≤ Lℓ+C₃
- **L².** |p|²e^{-kψ} ≤ C_p e^{kC₃}(1+|z|²)^{k-(1+ε)k} = C(1+|z|²)^{-kε}, integrable for kε ≥ n+1. So ∫g_k = 1 for k ≥ k₀ := ⌈(n+1)/ε⌉.
- **Local bound.** S compact, C_S = sup of ‖D²ψ‖ on S+B̄(0,1). For z ∈ S, |w| ≤ 1: ψ(z+w)+ψ(z-w)-2ψ(z) ≤ C_S|w|². The mean of p(z+w)p(z-w) over |w| < k^{-1/2} ≤ 1 and Cauchy-Schwarz: |p(z)|²e^{-kψ(z)} ≤ C'_S kⁿ‖p‖², C'_S = e^{C_S/2}n!/πⁿ.
- **Majorant.** S = unit ball, M₁ = max_S ψ: |p|² ≤ C'kⁿe^{kM₁}‖p‖² on S, so |p(z)|² ≤ C'kⁿe^{kM₁}max(1,|z|)^{2k}‖p‖² ≤ C'kⁿe^{k(M₁+ℓ)}‖p‖² on E, and B_k ≤ C'kⁿe^{k(C₄-εℓ)}, C₄ = M₁+C₃ ≥ 0 (evaluate at 0). Where εℓ ≥ C₄ the exponent is ≤ 0, so for k ≥ k₀ it is ≤ k₀(C₄-εℓ). On the closed ball S' = {εℓ ≤ C₄}: B_k ≤ C'_{S'}kⁿ. Since kⁿ ≤ n!N_k: g_k ≤ G := n!(C'_{S'}1_{S'}+C'e^{k₀(C₄-εℓ)}), integrable since (1+|z|²)^{-k₀ε} is; ℓG is integrable too (ℓ ≤ C_s(1+|z|²)^s, 0 < s < 1).
- **Every point.** Fix z₀, δ > 0, H = H(ψ)(z₀) ≥ 0. Taylor for the smooth ψ: there is ρ > 0 with ½(ψ(z₀+w)+ψ(z₀-w)) ≤ ψ(z₀)+⟨Hw,w⟩+Re b(w)+δ|w|² for |w| < ρ, b(w) = Σ∂ᵢ∂ⱼψ(z₀)wᵢwⱼ. With q(w) = p(z₀+w)p(z₀-w)e^{-kb(w)} and the weight ω = e^{-k⟨(H+δ)w,w⟩}, invariant under w ↦ e^{iτ}w: |p(z₀)|²∫_{|w|<ρ}ω ≤ ∫_{|w|<ρ}|q|ω ≤ e^{kψ(z₀)}‖p‖². So k^{-n}B_k(z₀) ≤ 1/∫_{|w|<ρ√k}e^{-⟨(H+δ)w,w⟩} → det(H+δ)/πⁿ. With kⁿ/N_k → n!: limsup g_k(z₀) ≤ c_n det(H+δ), and δ → 0: limsup g_k ≤ g := c_n det H(ψ) at every point. No density point and no second order theorem is needed. The variant of the present BLUEPRINT (only p(z+w), with the linear term in the holomorphic polynomial) is also correct and simpler.
- **Mass.** ψ/L ≤ ℓ+C₃/L is smooth psh, so 2.2 gives ∫g ≤ Lⁿ.
- **The inequality.** 0 ≤ f ≤ F, k ≥ k₀. 0 ≤ F-f ≤ F gives ∫(F-f)g_k ≤ ∫(F-f)g+F∫(g_k-g)⁺, so
 ∫fg_k = F-∫(F-f)g_k ≥ F-F∫g+∫fg-F∫(g_k-g)⁺ ≥ ∫fg-F(Lⁿ-1)-F∫(g_k-g)⁺.
 (g_k-g)⁺ → 0 everywhere and ≤ G (g ≥ 0), so the last integral → 0. Correct. The support of f plays no role.
 It is only an inequality: g_k does not converge to g, since ∫g can be near Lⁿ > 1.

## (3) The chain (k ≥ k₀; ε, t, v fixed while k → ∞)
- (S1) G2 for μ, weights φ → φ+th: L_k(μ,φ+th)-L_k(μ,φ) ≤ t∫h dβ_k^μ. th is bounded on K, so nothing to prove about integrability.
- (S2) On K, ψ ≤ V+ε+εκ+tg ≤ φ+tg+ε(1+κ). ∫|p|²e^{-k(φ+tg)}dμ ≤ e^{kε(1+κ)}μ(K)sup_K|p|²e^{-kψ} ≤ e^{kε(1+κ)}μ(K)C'_K kⁿ∫|p|²e^{-kψ}dV. G1: L_k(μ,φ+tg) ≥ L_k(dV,ψ)-ε(1+κ)-k⁻¹log(μ(K)C'_K kⁿ).
- (S3) Bernstein-Markov and the envelope: |p|² ≤ C_εe^{εk}‖p‖²_μ e^{kV} on E. φ'-V ≥ -ε+εℓ, so ∫e^{-k(φ'-V)}dV ≤ e^{kε}∫(1+|z|²)^{-(n+1)} = e^{kε}/c_n. G1: L_k(μ,φ) ≤ L_k(dV,φ')+2ε+k⁻¹log(C_ε/c_n).
- (S4) G2 for dV at ψ, new weight φ' = ψ-th: L_k(dV,φ')-L_k(dV,ψ) ≤ -t∫h dβ_k^ψ. **h is not bounded**, so the two integrabilities in Jensen are to be proved. With s orthonormal for ψ and the probability |s|²e^{-kψ}dV: e^{kth}|s|²e^{-kψ} = |s|²e^{-kφ'} is integrable because φ' is admissible for kε ≥ n+1; h|s|²e^{-kψ} because |h| ≤ Bℓ+C+M and |s|²e^{-kψ} ≤ C(1+|z|²)^{-(n+1)}. (The second also follows from the first: h ≥ -M and kth ≤ e^{kth}.) Correct.
- Sum: t∫g dβ_k^μ ≥ t∫h dβ_k^ψ-ε(3+κ)-o_k(1). All signs are right; numerically all slacks are > 0.
- f = χ(h+M) ∈ C_c^∞, f ≥ 0, F = max f. h ≥ f-M, since h+M ≥ 0 and χ ≤ 1; so ∫h dβ_k^ψ ≥ ∫f dβ_k^ψ-M. By (2) with L = 1+ε+tB: liminf_k∫g dβ_k^μ ≥ c_n∫f det H(ψ)-M-F(Lⁿ-1)-ε(3+κ)/t.
- 2.4, scaled with L ≤ 2+B, constant C(f,B) fixed before ε, t, i, v and the growth constants: |c_n∫f(det H(ψ)-det H(u_i))| ≤ C(f,B)(ε(1+max_{supp f}ℓ)+t max_{supp f}|h|+sup_{supp f}|V-u_i|).

**Order of the choices.** g; then r, R₁, R, Λ, B, A, h, M; then χ, f, F, C(f,B). Given η > 0: t small (F((1+t²+tB)ⁿ-1), t max|h|, t(3+κ) small), ε = t², then v; then i₀ from sup_{supp f}|V-u_i|; then k₀ from the o_k(1) for this ε, t, v. i₀ and k₀ do not depend on each other. Hence
 (∗) for η > 0 there are k₀, i₀ with ∫g dβ_k^μ ≥ c_n∫χ(h+M)det H(u_i)-M-η for all k ≥ k₀, i ≥ i₀.

## (4) Mass from below, uniform in i
Hypothesis |u_i-ℓ| ≤ C for all i with the same C. 0 < ε₀ < 1, R > 0, A = sup_{B_R}ε₀ℓ+C+1, w = (1-ε₀)ℓ+A. On B_R: w-u_i ≥ -ε₀ℓ+A-C ≥ 1. For ε₀ℓ(z) ≥ A+C+1: u_i-w ≥ ε₀ℓ-C-A ≥ 1. So R' = R'(C,ε₀,R) with ε₀log(1+R'²) = A+C+1, no dependence on i. Gluing (w inside, u_i outside) and equal mass in B_{R'}: c_n∫_{B_{R'}}det H(u_i) ≥ c_n∫_{B_R}det H(w) = ((1-ε₀)R²/(1+R²))ⁿ. Correct.

## (5) The end
c_n∫f det H(u_i) → a∫f(toCn x)dμeq for f ∈ C_c(E), with one a = 2ⁿc_n/c.
- **a ≥ 1.** χ₀ ∈ C_c, 0 ≤ χ₀ ≤ 1, χ₀ = 1 on B_{R'}: a∫χ₀dμeq ≥ ((1-ε₀)R²/(1+R²))ⁿ > 0. As 0 ≤ ∫χ₀dμeq ≤ 1, first a > 0, then a ≥ that number; R → ∞, ε₀ → 0.
- i → ∞ in (∗): liminf_k∫g dβ_k^μ ≥ a∫χ(h+M)(toCn x)dμeq-M ≥ a∫χ(g+M)dμeq-M, by h ≥ g on ℝⁿ, χ ≥ 0, a ≥ 0. χ ↑ 1: ≥ a∫(g+M)dμeq-M ≥ ∫(g+M)dμeq-M = ∫g dμeq. **Here a ≥ 1 is used exactly once, with g+M ≥ 0, and μeq(ℝⁿ) = 1.**
- The same for -g, with another h and the same M: limsup_k∫g dβ_k^μ ≤ ∫g dμeq. The two inequalities close. Correct. C_c by uniform approximation, since β_k^μ and μeq have mass 1.

## Precisions
- **A1.** supp g ⊂ B(0,r) is not needed, only K ⊂ B̄(0,r). About g only sup|g| and sup‖D²g‖ < ∞ are used.
- **A2.** Everything about dV holds for kε ≥ n+1, not for k ≥ n+1. In Lean: a hypothesis `(n + 1 : ℝ) ≤ k * ε` or `∀ᶠ k`.
- **A3.** G2 must not ask |φ'-φ| ≤ B a.e. The integrability of (φ'-φ)|p|²e^{-kφ} (present scaffold), or φ'-φ ≤ B a.e. alone, is enough.
- **A4.** The constant of 2.4 must be uniform for all L ≤ 2+B: apply it with L₀ = 2+B, and ψ ≤ (1+ε+tB)ℓ+C ≤ L₀ℓ+C since ℓ ≥ 0.
- **A5.** (4) needs one C for all i. `IsSubmean.exists_antitone` gives only V ≤ u_i and uniform convergence: discard the first terms, or add `u i z ≤ P z + 1` to its conclusion.
- **A6.** μeq must be carried by ℝⁿ (h ≥ g only there), and K ⊂ ℝⁿ (h = g only there). True by definition in case A.
- **A7.** (∗) in the form "∃ k₀ i₀ ∀ k ∀ i" avoids liminf and limsup in ℝ, which have junk values without boundedness.

## Numerical tests (n = 1, K = [-1,1], μ = dx; `scratch/refB/a1_optionA.py`, `a2_optionA.py`)
- h for g = ±e^{-2(x-.3)²}: B = 42.4, H(h) ≥ 0 on the grid, h = g on K and h ≥ g on [-40,40] up to 1e-14, h ≥ -M.
- (S1)-(S4), (ε,t) = (.4,.03), (.2,.01), k = 12, 24, 40, both signs: all slacks > 0; S1 between 4e-6 and 4e-5, S4 between 1.8e-5 and 9e-4.
- (2) with that ψ tests nothing: F(Lⁿ-1) is so large that the bound is between -37 and -95. Separate test with F = 1, L = 1.1 and 1.25, smooth ψ: for the disc ∫fg_k = .887, .926, .938 against .879 (L = 1.1); six cases (one with a negative, so empty, bound), all above the bound at every k, and ∫(g_k-g)⁺ = .0025, .0009, .0006.
- The rule in a1 gives .983 for the mass of v; it is a quadrature error (.9999 on a finer grid).
- No test for n ≥ 2 of A' itself. Of the ingredients, n = 1, 2, 3: c_n, the mass of ℓ, limit of B_k/N_k for |z|².
