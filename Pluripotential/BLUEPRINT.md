# Blueprint: convergence of Bergman measures in ℂⁿ (theorem of Berman, Boucksom and Witt Nyström, case A)

Goal: `PolyInterp.IsSmoothConvexDomain.bermanBoucksomWittNystrom` (`PolyInterp/Equilibrium/Convergence.lean`). It removes the only hypothesis from the literature of MR4348905.
General theorem: `Pluripotential.tendsto_bergman`, for a finite measure on a compact K ⊂ ℂⁿ with a continuous weight φ, if the envelope `polyEnvelope K φ` is continuous and Bernstein-Markov holds.

The route is that of w3 (`workers/reports/BBWN-plan.md`, section 2). No Bedford-Taylor theory, no energy functional: only Monge-Ampère densities of smooth functions, Bergman kernels and polynomials.
The hypothesis `IsEquilibriumMeasure` gives the limit for EVERY decreasing sequence of smooth psh functions, so we choose the sequence.
**Status: w1 has read the proof and found no gap; an independent line-by-line check is in `reviews/bbwn_plan_check.md`; the statements are reviewed in `reviews/statements_*.md`.**

## Conventions
E = ℂⁿ, ℓ = `logWeight` = log(1+|z|²), H(u) = `complexHessian u` with entries ∂²u/∂zᵢ∂z̄ⱼ, c_n = n!/πⁿ, `maDensity u = c_n det H(u)`, N_k = `Fintype.card (Idx n k)` = C(n+k,n). Weights: |p|²e^{-kφ}.
Smooth psh: `IsSmoothPsh`. Growth `u ≤ ℓ + C`: `HasLogGrowth`. Good weight (`IsGoodWeight φ C`): continuous, φ(z+h)+φ(z-h)-2φ(z) ≤ C|h|², φ ≥ 2ℓ - A.
Envelope: P_S φ = `polyEnvelope S φ` = sup {(1/m)log|p|² : m ≥ 1, deg p ≤ m, |p|² ≤ e^{mφ} on S}.

## Dependencies
```
Defs ─┬─ Hessian ─┬─ Piola ── Mass ─────────┐
      │           ├─ Regularity ────────────┤
      │           └─ Envelope ─┬────────────┤
      │                        └ ConvexBody │
      └─ Gram ──────────────────────────────┴─ Bergman ── Comparison ── Equilibrium ── PolyInterp/Equilibrium/Convergence
```
In parallel after the review: Hessian+Piola, Gram, Envelope+ConvexBody, Regularity; then Mass, Bergman (local bound, conclusion), Comparison; last Equilibrium and Convergence.
Riskiest: `sum_wirt_adjugate` (Piola), `IsSubmean.exists_regularization`, `IsGoodWeight.limsup_bergmanFun_le`.

## Hessian
- `sum_mul_complexHessian`: bilinearity of D²u with v = Σ vᵢeᵢ over ℂ, i.e. v = Σ (Re vᵢ) eᵢ + (Im vᵢ) i eᵢ, and symmetry of D²u. `posSemidef_complexHessian_iff`: Mathlib's form is Σ conj(xᵢ)Hᵢⱼxⱼ; take v = conj x.
- `IsSubmean.isSmoothPsh`: φ(r) = mean of u(z+re^{iθ}w) ≥ u(z); second order Taylor expansion in r gives D²u(w,w)+D²u(iw,iw) ≥ 0. A proof with an auxiliary function is in MR3805019 `Extremal/LeviForm.lean`, `levi_nonneg_of_submean`; a direct one: Taylor with uniform o(r²) on the circle, ∫cos² = ∫sin² = π, ∫ sin cos = 0.
- `regularizedMax`: with g = w-v, H(v+θ(g)) = (1-θ'(g))H(v) + θ'(g)H(w) + θ''(g) ∂g⊗∂̄g. In terms of real second derivatives: D²(θ∘g)(x,x) = θ''(g)(Dg x)² + θ'(g)D²g(x,x).
- ℓ: H(ℓ) = (1+|z|²)⁻¹ (I - z̄zᵀ/(1+|z|²)) (entry (i,j): δᵢⱼ/(1+|z|²) - z̄ᵢzⱼ/(1+|z|²)²). Determinant: `Matrix.det_one_add_mul_comm`/rank one: (1+|z|²)⁻ⁿ(1-|z|²/(1+|z|²)) = (1+|z|²)^{-n-1}. Lower bound: H(ℓ) ≥ (1+|z|²)⁻² I by Cauchy-Schwarz; a = (1+R²)⁻².
- `integral_maDensity_logWeight`: polar coordinates (`integral_fun_norm_addHaar`, real dimension 2n, volume of the unit ball πⁿ/n!): 2n∫₀^∞ r^{2n-1}(1+r²)^{-n-1}dr = 1, primitive (r²/(1+r²))ⁿ. n = 0: the space is a point, volume is a Dirac mass, density 1.

## Piola
- `sum_wirt_adjugate`: adj(H)ⱼᵢ = Σ_{σ: σ(i)=j} sgn σ Π_{l≠i} H_{l,σ(l)} (or `Matrix.adjugate_apply`, det of H with row i replaced by eⱼ). ∂ᵢ of it: Σ_{k≠i} sgn σ (∂ᵢH_{k,σ(k)}) Π_{l≠i,k} H_{l,σ(l)}, and ∂ᵢH_{k,m} = ∂ᵢ∂ₖ∂̄ₘu is symmetric in (i,k). The involution (i,k,σ) ↦ (k,i,σ∘(i k)) of the index set changes the sign and keeps the rest, so the sum over i is minus itself. Alternative: with M = H and D a derivation, Σᵢ (det with rows i ↦ eⱼ, k ↦ ∂ᵢHₖ) is antisymmetric in (i,k).
- `sum_wirtBar_adjugate`: conjugate, or the same with columns.
- `integral_mul_wirt`: `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` in the directions eᵢ, i eᵢ.
- `integral_mul_trace_adjugate`: tr(adj H(w) H(g)) = Σᵢⱼ adjⱼᵢ ∂ᵢ∂̄ⱼg = Σᵢ ∂ᵢ(Σⱼ adjⱼᵢ ∂̄ⱼg) by the Piola identity; so ∫ f tr = -∫ Σ adjⱼᵢ ∂ᵢf ∂̄ⱼg. In the same way with ∂̄ first (H(f)ᵢⱼ = ∂̄ⱼ∂ᵢf and `sum_wirtBar_adjugate`), ∫ g tr(adj H(w)H(f)) = -∫ Σ adjⱼᵢ ∂̄ⱼg ∂ᵢf. Equal. (Only g has compact support.)
- `det_sub_det_eq_integral`: d/ds det(B+sD) = tr(adj(B+sD)D) (Jacobi; polynomial in s; Tau Ceti `sum_det_updateRow_eq_trace_adjugate_mul`), fundamental theorem of calculus.
- `integral_mul_det_sub`: the last two and Fubini on [0,1]×supp f. `integral_det_sub_eq_zero`: the same with f = 1: `integral_mul_trace_adjugate` with f = 1, g = u - v, and H(1) = 0.

## Mass
- θ: θ'' = a bump function with integral 1, support in [-1,1], even; θ(s) = ∫∫. For s ≥ 1: θ(s) = s - ∫tθ''(t)dt = s.
- **Total mass.** c_n∫det H(w) ≤ 1. For R, ε > 0, v = (1+ε)ℓ - A, A so large that v ≤ w - 2 on B_R; since w ≤ ℓ + C, v ≥ w + 2 far away. ṽ = v + θ(w-v) is smooth psh, ṽ = w on B_R, ṽ = v far away. `integral_det_sub_eq_zero` gives ∫(det H(ṽ) - det H(v)) = 0; det H(v) = (1+ε)ⁿ det H(ℓ) is integrable, so det H(ṽ) too, and ∫_{B_R}maDensity w ≤ (1+ε)ⁿ. R → ∞, ε → 0; integrability by monotone convergence.
- `mul_trace_adjugate_le`: eigenvalues: a Σᵢ Π_{j≠i}λⱼ ≤ Π(λᵢ+a). `norm_trace_adjugate_mul_le`: adj A is positive semidefinite, |Mᵢⱼ| ≤ tr M.
- **Weak continuity.** With w_s = v+s(u-v): |∫f(det H(u)-det H(v))| ≤ δ ∫₀¹∫_{supp f} ‖H(f)‖ tr adj H(w_s). On B_R ⊃ supp f, H(ℓ) ≥ aI, so a tr adj H(w_s) ≤ det(H(w_s)+aI) ≤ det(H(w_s)+H(ℓ)) (Tau Ceti `PosSemidef.det_le_det`) = 2ⁿ det H((w_s+ℓ)/2), and (w_s+ℓ)/2 is smooth psh ≤ ℓ+const, so its mass is ≤ 1/c_n. C(f) = c_n sup‖H(f)‖ 2ⁿ/(a c_n).

## Envelope
- One variable: |q| ≤ M on the unit circle, deg ≤ d ⇒ |q(ζ)| ≤ M max(1,|ζ|)^d: maximum principle for q inside and for the reversed polynomial ζ^d q(1/ζ) outside. On the line through a and z: `sq_norm_polyEval_le`.
- Elementary properties: constants e^{b/2} are competitors for m = 1. `sq_norm_le_mul_exp`: divide by √M (M = 0: all multiples of p are competitors, so p = 0 by the growth bound).
- `isSubmean`: for a competitor, log|p|² is subharmonic on ζ ↦ p(z+ζw) (Jensen; Mathlib/Tau Ceti circle averages of log‖·‖); (1/m)log|p(z)|² ≤ mean of (1/m)log|p|² ≤ mean of P (a.e. on the circle where p ≠ 0); sup over competitors.
- Uniform continuity, S compact: V is uniformly continuous near S, so for |h| < δ, w ∈ S: |p(w+h)|² ≤ e^{mV(w+h)} ≤ e^{m(V(w)+ε)} ≤ e^{m(φ(w)+ε)}; p(·+h)e^{-mε/2} is a competitor; V(z+h) ≤ V(z)+ε for all z.
- Good weights: φ ≥ 2ℓ-A is bounded below; growth constant from max of φ on the unit ball. Uniform continuity: p(·+h) satisfies |p(z+h)|² ≤ e^{m min(φ(z+h), ℓ(z+h)+C')}; outside a ball ℓ(z+h)+C' ≤ φ(z)+ε, inside φ is uniformly continuous.
- **Second differences.** Competitors (m,p), (m',q) of φ: r(w) = p(w+h)^{m'} q(w-h)^m e^{-mm'C|h|²/2}, degree ≤ 2mm', |r|² ≤ e^{mm'(φ(w+h)+φ(w-h)-C|h|²)} ≤ e^{2mm'φ(w)}. So ½((1/m)log|p(z+h)|²+(1/m')log|q(z-h)|²) - C|h|²/2 ≤ P(z).
- `exists_logWeight_sub_le`: 2ℓ - A - (ℓ+C').

## Regularity
- Convolution with a radial bump ρ_ε (`ContDiffBump`): P∗ρ_ε smooth, submean, ≥ P. Uniformly continuous P: |P∗ρ_ε-P| ≤ ω(ε). Decreasing sequence: u_i = P∗ρ_{ε_i} + 2·4⁻ⁱ with 0 ≤ P∗ρ_{ε_i}-P ≤ 4⁻ⁱ: u_{i+1} ≤ P+3·4^{-i-1} ≤ u_i.
- For P with second differences ≤ C|h|²: 0 ≤ P∗ρ_ε - P = ½∫(P(z+w)+P(z-w)-2P(z))ρ_ε ≤ Cε²/2, uniformly, without uniform continuity. D²(P∗ρ_ε)(v,v) ≤ C|v|²; submean ⇒ D²(v,v)+D²(iv,iv) ≥ 0 ⇒ D²(v,v) ≥ -C|v|². So ‖D²(P∗ρ_ε)‖ ≤ C (polarization) and the entries of H are ≤ C; in the limit |second differences of P| ≤ C|h|².
- P is C¹ with Lipschitz gradient: D(P∗ρ_ε) is C-Lipschitz, uniformly in ε, and converges uniformly (|Dg|² ≤ 4 sup|g| · sup‖D²g‖ applied to differences, or: Cauchy in ε by g(z+h)-g(z)-Dg(z)h = O(|h|²)); `hasFDerivAt_of_tendstoUniformlyOnFilter`.
- Rademacher (`LipschitzWith.ae_differentiableAt`) for DP : E → E*. At a point z of differentiability, with A = D(DP)(z): P(z+w) = P(z)+DP(z)w+½A(w,w)+o(|w|²) (mean value inequality for P - Taylor polynomial); A is symmetric (`second_derivative_symmetric`). Then D²(P∗ρ_ε)(z) = D(DP∗ρ_ε)(z) → A: DP(z+w) = DP(z)+Aw+o(|w|), convolve the linear part (exact) and the rest (o(ε)·∫|Dρ_ε| = o(ε)O(1/ε)).
- H z = the matrix of A by the formula of `complexHessian`; ½·2·A(w,w) = 2⟨Hw,w⟩ + 2Re Σ wᵢwⱼBᵢⱼ with Bᵢⱼ = ½∂ᵢ∂ⱼ of the quadratic form: B i j = (A(eᵢ,eⱼ) - A(ieᵢ,ieⱼ) - i(A(eᵢ,ieⱼ)+A(ieᵢ,eⱼ)))/4. H z is the limit of positive semidefinite matrices.

## Gram
- N_k: stars and bars, or `MvPolynomial` dimension (`PolyInterp` has `dimPoly_eq`). k ↦ kⁿ/C(n+k,n) → n!.
- The monomials `monom s` are a basis of {deg ≤ k}; `polyInner` is a positive definite Hermitian form there. Orthonormal basis: Gram-Schmidt, or the spectral theorem for the Gram matrix G (positive definite): e = Σ (G^{-1/2}) monom.
- ∫B_k = Σ∫|eᵢ|²e^{-kφ} = N. `sq_norm_le`: p = Σ⟨p,eᵢ⟩eᵢ and Cauchy-Schwarz. `bergmanFun_le`: p = Σ conj(eᵢ(z))eᵢ has p(z) = Σ|eᵢ(z)|² = ∫|p|²e^{-kφ}.
- (G1): Gram matrices satisfy G ≤ cG' (Loewner) so det G ≤ c^N det G' (Tau Ceti `PosSemidef.det_le_det`); log, divide by -kN.
- (G2): with eᵢ an orthonormal basis for φ, change of basis: det G_φ' / det G_φ = det(⟨eⱼ,eᵢ⟩_φ'). Diagonalize this Hermitian matrix by a unitary change of eᵢ (which keeps B_k): fᵢ orthonormal for φ, orthogonal for φ', λᵢ = ∫|fᵢ|²e^{-kφ'}. Jensen (`ConvexOn.map_integral_le` for exp with the probability |fᵢ|²e^{-kφ}dν): λᵢ ≥ exp(-k∫(φ'-φ)|fᵢ|²e^{-kφ}dν). So -(1/kN)Σlog λᵢ ≤ (1/N)∫(φ'-φ)B_k dν.

## Bergman (φ a good weight, P = polyEnvelope univ φ, ν = dV)
- Admissible: |p|²e^{-kφ} ≤ C(1+|z|²)^{k-2k}, integrable for k ≥ n+1.
- `exists_sq_norm_le`: p(z)² = mean over |w| < r of p(z+w)p(z-w) (holomorphic in w), and -kφ(z) ≤ -k(φ(z+w)+φ(z-w))/2 + kC|w|²/2. Cauchy-Schwarz; r = k^{-1/2}; vol(B_r) = πⁿr^{2n}/n!.
- `exists_bergmanFun_le`: p with ∫|p|²e^{-kφ} = 1 has |p|² ≤ C'kⁿe^{kφ}, so |p|² ≤ C'kⁿe^{kP} (`sq_norm_le_mul_exp_polyEnvelope`).
- `exists_lt_integral_exp_neg`: unitary diagonalization, Fubini: ∫e^{-⟨Hw,w⟩} = Ππ/λᵢ, or ∞.
- **`limsup_bergmanFun_le`.** D = {P = φ} is closed, z ∈ D (density). f = φ-P ≥ 0 has second differences ≤ 2C (`IsGoodWeight.sndDiffLE` for φ, `exists_regularization` for -P) and vanishes on D: f(a+h) ≤ 2C|h|², a ∈ D. Density: for every η there is r₀ with D ∩ B(z+w,η|w|) ≠ ∅ if |w| < r₀; so f(z+w) ≤ 2Cη²|w|²·const: f(z+w) = o(|w|²). With the expansion: (φ(z+w)+φ(z-w))/2 ≤ φ(z)+⟨Hw,w⟩+Re b(w)+o(|w|²), b(w) = Σwᵢwⱼ Bᵢⱼ. For deg p ≤ k let q(w) = p(z+w)p(z-w)e^{-kb(w)}: holomorphic, q(0) = p(z)². The weight e^{-k⟨Hw,w⟩} is invariant under w ↦ e^{iθ}w, so |q(0)|∫_{|w|<R/√k}e^{-k⟨Hw,w⟩} ≤ ∫_{|w|<R/√k}|q|e^{-k⟨Hw,w⟩} ≤ e^{kφ(z)+k·o(R²/k)}∫|p(z+w)|e^{-kφ(z+w)/2}|p(z-w)|e^{-kφ(z-w)/2} ≤ e^{kφ(z)+o(1)}∫|p|²e^{-kφ}. Scaling: the integral on the left is k⁻ⁿ∫_{|w|<R}e^{-⟨Hw,w⟩}. First k → ∞ with R fixed, then R by `exists_lt_integral_exp_neg`. Finally kⁿ/N_k → n!.
- **`exists_tendsto_bergman`.** g_k = B_k/N_k ≥ 0, ∫g_k = 1, g_k ≤ C''e^{-(n+1)(φ-P)} ≤ C'''(1+|z|²)^{-n-1} integrable; limsup g_k ≤ g := 1_D c_n det H(z) a.e. (on D by the previous item at density points, outside D by the exponential decay). ∫g ≤ ∫c_n det H ≤ 1 by Fatou, maDensity(u_i) → c_n det H a.e. and `integral_maDensity_le_one` (u_i ≤ P+const has log growth). Reverse Fatou: 1 = lim∫g_k ≤ ∫g ≤ 1, so g = c_n det H a.e., and for f continuous with compact support, reverse Fatou for (M±f)g_k gives ∫fg_k → ∫fg. ∫f maDensity(u_i) → ∫f c_n det H by dominated convergence (bounded Hessians, f of compact support).

## Comparison
φ_j = `infConv K φ j`. A = {a ∈ K attains the infimum at z}: φ_j(z±h) ≤ φ(a)+j|z±h-a|², so second differences ≤ 2j|h|². φ_j ≥ min φ + j d(z,K)² ≥ 2ℓ - A.
- `eventually_...`: V = polyEnvelope K φ is uniformly continuous with V ≤ ℓ+C, V ≤ φ on K. V(z) ≤ V(a)+ω(|z-a|) ≤ φ(a)+ω(|z-a|) and ω(t) ≤ ε+jt² for j ≥ j(ε) (ω(t) ≤ ε for t < δ, and V(z) - V(a) ≤ ℓ(z)+C-min V ≤ j|z-a|² for |z-a| ≥ δ, j large). So V-ε ≤ φ_j on E; competitors of V then give V-ε ≤ Pφ_j; and Pφ_j ≤ V because φ_j ≤ φ on K.
- **Main theorem.** f ∈ C_c^∞, t > 0, j ≥ j(ε), ψ = φ_j+tf (good weight). L_k = `logGram`.
  (S1) t N⁻¹∫fB_k^μ dμ ≥ L_k(μ,φ+tf) - L_k(μ,φ), by (G2).
  (S2) L_k(μ,φ+tf) ≥ L_k(dV,ψ) - k⁻¹log(C'kⁿμ(K)): on K, ψ ≤ φ+tf, so ∫|p|²e^{-k(φ+tf)}dμ ≤ μ(K) sup_K|p|²e^{-kψ} ≤ μ(K)C'kⁿ∫|p|²e^{-kψ}dV; (G1).
  (S3) L_k(μ,φ) ≤ L_k(dV,φ_j)+2ε+o(1): by Bernstein-Markov |p|² ≤ Me^{kφ} on K with M = C_ε e^{εk}∫|p|²e^{-kφ}dμ, so |p|² ≤ Me^{kV} on E; ∫e^{-k(φ_j-V)}dV ≤ C e^{kε} because V-ε ≤ φ_j and φ_j - V ≥ ℓ - A' ; (G1).
  (S4) L_k(dV,ψ)-L_k(dV,φ_j) ≥ t N⁻¹∫fB_k^ψ dV, by (G2) at ψ.
  Hence, with `IsGoodWeight.exists_tendsto_bergman` for ψ: liminf N⁻¹∫fB_k^μ dμ ≥ L(ψ) - 2ε/t, where L(ψ) = lim∫f maDensity(u_i^ψ), u_i^ψ → Pψ uniformly, |Pψ-V| ≤ t‖f‖+ε.
  By weak continuity |L(ψ)-∫f maDensity(u_i)| ≤ C(f)(t‖f‖+2ε) for i large. ε = t², t → 0: liminf ≥ limsup_i ∫f maDensity(u_i). With -f: limsup_k ≤ liminf_i. So both limits exist and are equal.

## ConvexBody
- `norm_eval_le_exp`: ζ = r(w+1/w)/2 with |w| ≥ 1; w^d q(r(w+1/w)/2) =: Q(w) polynomial with Q(w) = w^{2d}Q(1/w), |Q| ≤ M on |w| = 1, so |q(ζ)| ≤ M|w|^d; |w| ≤ |ζ|/r+√((|ζ|/r)²+1) ≤ e^{|ζ|/r}. `norm_eval_zero_le`: the same for the segment [τ,1], where 0 corresponds to |w| = (1+√τ)/(1-√τ).
- Growth: closedBall(a,ρ) ⊂ L (real ball): |p| bounded on a complex ball by e^{Cm} (twice `norm_eval_le_exp`), then `sq_norm_polyEval_le`.
- Continuity: for every ε there is δ with V ≤ ε on the δ-neighbourhood of toCn '' L. b ∈ L, |v| ≤ δ, x_t = b+t(a-b), closedBall(x_t,tρ) ⊂ L. For t ≥ τ and v = c+id: x_t+c has a real ball of radius tρ/2 in L, so log|p(x_t+v)| ≤ m·2|v|/(τρ); extrapolate from t ∈ [τ,1] to 0 along t ↦ p(b+v+t(a-b)): V(b+v) ≤ 2(2|v|/(τρ)+log((1+√τ)/(1-√τ))). First τ, then |v|. Then translate the competitors: V(z+h) ≤ V(z)+ε for |h| < δ.

## Equilibrium
u_i from `IsSubmean.exists_antitone` for V (submean and uniformly continuous by Envelope). `exists_tendsto_bergman` with f smooth: L = lim N⁻¹∫fB_k dμ = lim∫f maDensity(u_i) = (c_n/c)∫f dμeq (c ≠ 0, because μeq is a probability measure and the hypothesis gives c·(...) → ∫f dμeq). f_R = 1 on B_R ⊃ K, 0 ≤ f_R ≤ 1: N⁻¹∫f_RB_k dμ = 1, so 1 = (c_n/c)∫f_R dμeq → c_n/c. For f continuous: uniform approximation by smooth functions, both sides are probabilities.

## Convergence (paper)
siciak: log⁺|p|/deg p over deg p ≥ 1, so 2·siciak = envelope of the weight 0. n = 0: Ω is the point, everything is f(0). `IsEquilibriumMeasure` for u_i/2 on W = ℂⁿ gives `IsMongeAmpereLimit` for the image of μeq by toCn, with constant c·2⁻ⁿ.
`diag_eq_bergmanFun`: both are the supremum of |p(x)|²/∫|p|² (complex p: real and imaginary parts of the coefficients). Bernstein-Markov: the hypothesis of the definition, for real p; the same splitting, and closure Ω by continuity.
