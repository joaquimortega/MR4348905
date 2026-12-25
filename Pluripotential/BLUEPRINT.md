# Blueprint: convergence of Bergman measures in ℂⁿ (theorem of Berman, Boucksom and Witt Nyström, case A)

Goal: `PolyInterp.IsSmoothConvexDomain.bermanBoucksomWittNystrom` (`PolyInterp/Equilibrium/Convergence.lean`). It removes the only hypothesis from the literature of MR4348905.
General theorem: `Pluripotential.tendsto_bergman`, for a finite measure on a compact K ⊂ ℝⁿ ⊂ ℂⁿ with a continuous weight φ, if the envelope `polyEnvelope K φ` is continuous and Bernstein-Markov holds.

The route is that of w3 (`workers/reports/BBWN-plan.md`, section 2) in the shorter variant A' for K ⊂ ℝⁿ (`reviews/bbwn_plan_check.md`, section 11), found by the helper that checked w3's proof. No Bedford-Taylor theory, no energy functional: only Monge-Ampère densities of smooth functions, Bergman kernels and polynomials.
The hypothesis `IsEquilibriumMeasure` gives the limit for EVERY decreasing sequence of smooth psh functions, so we choose the sequence.
**Status: w3's proof was checked line by line by an independent helper (`reviews/bbwn_plan_check.md`): correct. Variant A': checked line by line by w1 and by an independent helper (`reviews/optionA_check.md`): correct, except that part (6), existence (goal C), was not checked. Statements: `reviews/statements_*.md`.**

## Conventions
E = ℂⁿ, ℓ = `logWeight` = log(1+|z|²), H(u) = `complexHessian u` with entries ∂²u/∂zᵢ∂z̄ⱼ, c_n = n!/πⁿ, `maDensity u = c_n det H(u)`, N_k = `Fintype.card (Idx n k)` = C(n+k,n). Weights: |p|²e^{-kφ}.
Smooth psh: `IsSmoothPsh`. `HasLogGrowth L u`: u ≤ Lℓ + C. Good weight (`IsGoodWeight φ ε L`): smooth psh with (1+ε)ℓ - C ≤ φ ≤ Lℓ + C.
Envelope: P_S φ = `polyEnvelope S φ` = sup {(1/m)log|p|² : m ≥ 1, deg p ≤ m, |p|² ≤ e^{mφ} on S}.

## Dependencies
```
Defs ─┬─ Hessian ─┬─ Piola ── Mass ────┬─ Bergman ── Comparison ── Equilibrium ── PolyInterp/Equilibrium/Convergence
      │           ├─ Smoothing ────────┤                                          │
      │           └─ Envelope ─────────┴──────────────── ConvexBody ──────────────┘
      └─ Gram ─────────────────────────┘
```
First wave: Hessian + Piola; Gram; Envelope + ConvexBody + Smoothing. Second: Mass; Bergman (local bound). Third: Comparison; Equilibrium + Convergence.
Riskiest: `sum_wirt_adjugate` (Piola), `exists_glue`, `IsGoodWeight.eventually_bergmanFun_le`, `exists_forall_le_integral_bergman`.

## Hessian
- `sum_mul_complexHessian`: bilinearity of D²u with v = Σ vᵢeᵢ over ℂ, i.e. v = Σ (Re vᵢ) eᵢ + (Im vᵢ) i eᵢ, and symmetry of D²u. `posSemidef_complexHessian_iff`: Mathlib's form is Σ conj(xᵢ)Hᵢⱼxⱼ; take v = conj x.
- `IsSubmean.isSmoothPsh`: φ(r) = mean of u(z+re^{iθ}w) ≥ u(z); second order Taylor expansion in r gives D²u(w,w)+D²u(iw,iw) ≥ 0. A proof with an auxiliary function is in MR3805019 `Extremal/LeviForm.lean`, `levi_nonneg_of_submean`; a direct one: Taylor with uniform o(r²) on the circle, ∫cos² = ∫sin² = π, ∫ sin cos = 0.
- `regularizedMax`: with g = w-v, H(v+θ(g)) = (1-θ'(g))H(v) + θ'(g)H(w) + θ''(g) ∂g⊗∂̄g. In terms of real second derivatives: D²(θ∘g)(x,x) = θ''(g)(Dg x)² + θ'(g)D²g(x,x).
- ℓ: H(ℓ) = (1+|z|²)⁻¹ (I - z̄zᵀ/(1+|z|²)) (entry (i,j): δᵢⱼ/(1+|z|²) - z̄ᵢzⱼ/(1+|z|²)²). Determinant: `Matrix.det_one_add_mul_comm`/rank one: (1+|z|²)⁻ⁿ(1-|z|²/(1+|z|²)) = (1+|z|²)^{-n-1}. Lower bound: H(ℓ) ≥ (1+|z|²)⁻² I by Cauchy-Schwarz; a = (1+R²)⁻².
- `integral_maDensity_logWeight`: polar coordinates (`integral_fun_norm_addHaar`, real dimension 2n, volume of the unit ball πⁿ/n!): 2n∫₀^∞ r^{2n-1}(1+r²)^{-n-1}dr = 1, primitive (r²/(1+r²))ⁿ. n = 0: the space is a point, volume is a Dirac mass, density 1.

## Piola
- `sum_wirt_adjugate`, shorter argument (use this one): adj(H)ⱼᵢ is the determinant of H with a row or column replaced by a basis vector (`Matrix.adjugate_apply`, `cramer`). Differentiating, one gets a sum over pairs i ≠ k of an alternating form in the places (i,k) against ∂ᵢHₖ. = ∂ᵢ∂ₖ∂̄., symmetric in (i,k): zero. Without permutations. Needs that `wirt i` and `wirt k` commute on smooth functions. Compiled for abstract fields by referee A (`sum_wirt_adjugate_of_comm`). `sum_wirtBar_adjugate` follows by conjugation (H is Hermitian). The version with permutations:
- `sum_wirt_adjugate`: adj(H)ⱼᵢ = Σ_{σ: σ(i)=j} sgn σ Π_{l≠i} H_{l,σ(l)} (or `Matrix.adjugate_apply`, det of H with row i replaced by eⱼ). ∂ᵢ of it: Σ_{k≠i} sgn σ (∂ᵢH_{k,σ(k)}) Π_{l≠i,k} H_{l,σ(l)}, and ∂ᵢH_{k,m} = ∂ᵢ∂ₖ∂̄ₘu is symmetric in (i,k). The involution (i,k,σ) ↦ (k,i,σ∘(i k)) of the index set changes the sign and keeps the rest, so the sum over i is minus itself. Alternative: with M = H and D a derivation, Σᵢ (det with rows i ↦ eⱼ, k ↦ ∂ᵢHₖ) is antisymmetric in (i,k).
- `sum_wirtBar_adjugate`: conjugate, or the same with columns.
- `integral_mul_wirt`: `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` in the directions eᵢ, i eᵢ.
- `integral_mul_trace_adjugate`: tr(adj H(w) H(g)) = Σᵢⱼ adjⱼᵢ ∂ᵢ∂̄ⱼg = Σᵢ ∂ᵢ(Σⱼ adjⱼᵢ ∂̄ⱼg) by the Piola identity; so ∫ f tr = -∫ Σ adjⱼᵢ ∂ᵢf ∂̄ⱼg. In the same way with ∂̄ first (H(f)ᵢⱼ = ∂̄ⱼ∂ᵢf and `sum_wirtBar_adjugate`), ∫ g tr(adj H(w)H(f)) = -∫ Σ adjⱼᵢ ∂̄ⱼg ∂ᵢf. Equal. (Only g has compact support.)
- `det_sub_det_eq_integral`: d/ds det(B+sD) = tr(adj(B+sD)D) (Jacobi; polynomial in s; Tau Ceti `sum_det_updateRow_eq_trace_adjugate_mul`), fundamental theorem of calculus.
- `integral_mul_det_sub`: the last two and Fubini on [0,1]×supp f. `integral_det_sub_eq_zero`: the same with f = 1: `integral_mul_trace_adjugate` with f = 1, g = u - v, and H(1) = 0.

## Mass
- θ: θ' = a smooth step from 0 to 1 on [-1,1] with θ'(s)+θ'(-s) = 1, θ(s) = ∫_{-1}^s θ'. For s ≥ 1, θ(s) = s; θ convex with those values, so θ ≥ max(s,0).
- **Gluing.** g = v + θ(w-v) in B_R, g = v outside. `IsSmoothPsh.regularizedMax` for the first; near the sphere |z| = R, w - v < -1 by continuity and compactness, so both definitions agree in a neighbourhood of the sphere.
- `setIntegral_maDensity_eq_of_eqOn`: `integral_det_sub_eq_zero`; outside the closed ball the densities agree (open set where u = v), the sphere has measure zero.
- **Total mass ≤ Lⁿ.** For R, ε > 0: v = (L+ε)ℓ - A with A so large that v+1 ≤ u on B_R; since u ≤ Lℓ+C, v > u+1 on a large sphere. Glue w = u: ∫_{B_R}maDensity u ≤ ∫_{B_R'}maDensity g = ∫_{B_R'}maDensity v ≤ (L+ε)ⁿ. R → ∞, ε → 0; integrability by monotone convergence (density ≥ 0).
- **Lower bound.** For η choose ε₀, R with (1-ε₀)ⁿ∫_{B_R}maDensity ℓ ≥ 1-η. w = (1-ε₀)ℓ + A with A = sup_{B_R}ε₀ℓ + C + 1, so u+1 ≤ w on B_R (as u ≤ ℓ+C); and u ≥ ℓ-C > w+1 on the sphere of radius R', which depends only on C, ε₀, R. Glue (v := u): ∫_{B_R'}maDensity u = ∫_{B_R'}maDensity g ≥ ∫_{B_R}maDensity w.
- `trace_adjugate_mul_le_det_add`: if A is positive definite, reduce to A = I: tr B ≤ det(I+B) (Tau Ceti `PosSemidef.one_add_re_trace_le_re_det_one_add`); in general A+δI, δ → 0.
- **Weak continuity.** w_s = v+s(u-v): |∫f(det H(u)-det H(v))| ≤ δ∫₀¹∫_{supp f}|tr(adj H(w_s)H(f))|. On supp f, H(ℓ) ≥ aI, so ±H(f) ≤ (b/a)H(ℓ) with b = sup‖H(f)‖, and |tr(adj H(w_s)H(f))| ≤ (b/a)tr(adj H(w_s)H(ℓ)) ≤ (b/a)det H(w_s+ℓ), whose integral is ≤ (L+1)ⁿ/c_n. Needs also tr(adj A · X) ≥ 0 for A, X ≥ 0 (referee A, `trace_adj_mul_nonneg`).

## Envelope
- One variable: |q| ≤ M on the unit circle, deg ≤ d ⇒ |q(ζ)| ≤ M max(1,|ζ|)^d: maximum principle for q inside and for the reversed polynomial ζ^d q(1/ζ) outside. On the line through a and z: `sq_norm_polyEval_le`.
- Elementary properties: constants e^{b/2} are competitors for m = 1. `sq_norm_le_mul_exp_polyEnvelope`: divide by √M (M = 0: all multiples of p are competitors, so p = 0 by the growth bound).
- `isSubmean`: for a competitor, log|p|² is subharmonic on ζ ↦ p(z+ζw) (Jensen; Mathlib/Tau Ceti circle averages of log‖·‖); (1/m)log|p(z)|² ≤ mean of (1/m)log|p|² ≤ mean of P (a.e. on the circle where p ≠ 0); sup over competitors.
- Uniform continuity, S compact: V is uniformly continuous near S, so for |h| < δ, w ∈ S: |p(w+h)|² ≤ e^{mV(w+h)} ≤ e^{m(V(w)+ε)} ≤ e^{m(φ(w)+ε)}; p(·+h)e^{-mε/2} is a competitor; V(z+h) ≤ V(z)+ε for all z.
- `exists_logWeight_sub_le_polyEnvelope`: S ⊂ B_{R₀}, φ ≥ b: the competitors e^{b/2}zᵢ/R₀ and e^{b/2} (m = 1) give V ≥ b + max(0, maxᵢ log|zᵢ|²/R₀²) ≥ ℓ - C.

## Smoothing
Convolution with a radial bump ρ_ε = a smooth function of ‖z‖² (`Real.smoothTransition`, as in `exists_isCutoff` of MR3805019; NOT `ContDiffBump`, whose invariance under z ↦ e^{iθ}z is not known and is needed for P ≤ P∗ρ_ε): P∗ρ_ε is smooth, sub-mean, ≥ P, and |P∗ρ_ε-P| ≤ ω(ε). u_i = P∗ρ_{ε_i} + 2·4⁻ⁱ with 0 ≤ P∗ρ_{ε_i}-P ≤ 4⁻ⁱ: u_{i+1} ≤ P+3·4^{-i-1} ≤ u_i. (Start at i = 1, so that u_i ≤ P+1; the uniform bound is used for the lower bound of the mass.)

## Gram
- N_k: stars and bars, or `MvPolynomial` dimension (`PolyInterp` has `dimPoly_eq`). k ↦ kⁿ/C(n+k,n) → n!.
- The monomials `monom s` are a basis of {deg ≤ k}; `polyInner` is a positive definite Hermitian form there. Orthonormal basis: Gram-Schmidt, or the spectral theorem for the Gram matrix G (positive definite): e = Σ (G^{-1/2}) monom.
- ∫B_k = Σ∫|eᵢ|²e^{-kφ} = N. `sq_norm_le`: p = Σ⟨p,eᵢ⟩eᵢ and Cauchy-Schwarz. `bergmanFun_le`: p = Σ conj(eᵢ(z))eᵢ has p(z) = Σ|eᵢ(z)|² = ∫|p|²e^{-kφ}.
- (G1): Gram matrices satisfy G ≤ cG' (Loewner) so det G ≤ c^N det G' (Tau Ceti `PosSemidef.det_le_det`); log, divide by -kN.
- (G2): with eᵢ an orthonormal basis for φ, change of basis: det G_φ' / det G_φ = det(⟨eⱼ,eᵢ⟩_φ'). Diagonalize this Hermitian matrix by a unitary change of eᵢ (which keeps B_k): fᵢ orthonormal for φ, orthogonal for φ', λᵢ = ∫|fᵢ|²e^{-kφ'}. Jensen (`ConvexOn.map_integral_le` for exp with the probability |fᵢ|²e^{-kφ}dν; integrability of (φ'-φ)|fᵢ|²e^{-kφ} is a hypothesis, that of e^{-k(φ'-φ)} is the admissibility of φ'): λᵢ ≥ exp(-k∫(φ'-φ)|fᵢ|²e^{-kφ}dν). So -(1/kN)Σlog λᵢ ≤ (1/N)∫(φ'-φ)B_k dν.

## Bergman (φ a good weight, ν = dV, g_k = B_k/N_k)
- Admissible: |p|²e^{-kφ} ≤ C(1+|z|²)^{k-k(1+ε)} ≤ C(1+|z|²)^{-(n+1)}.
- `exists_sq_norm_le`: for z in a compact S, φ(z+w) ≤ φ(z)+Re ℓ_z(w)+C|w|² for |w| ≤ 1, ℓ_z complex linear, C uniform. F(w) = p(z+w)e^{-kℓ_z(w)/2} is holomorphic, so |F(0)|² ≤ mean of |F|² over |w| < k^{-1/2} ≤ e^{C}e^{kφ(z)}(volume)⁻¹∫|p|²e^{-kφ}.
- Majorant: the last item on the unit ball, with φ ≤ M there, gives |p|² ≤ C'kⁿe^{kM}‖p‖² on it, so |p|² ≤ C'kⁿe^{k(M+ℓ)}‖p‖² on E (`sq_norm_polyEval_le`) and B_k ≤ C'kⁿe^{k(C₄-εℓ)}. Where εℓ ≥ C₄ this is ≤ C'kⁿe^{k₀(C₄-εℓ)} for k ≥ k₀, k₀ε ≥ n+2 (n+2 because of the factor ℓ); on the compact set {εℓ ≤ C₄} the bound is C'kⁿ. kⁿ/N_k is bounded.
- `integral_exp_neg_hermitian`: unitary diagonalization and Fubini.
- **`eventually_bergmanFun_le`.** Taylor at z: φ(z+w) = φ(z)+Re q(w)+⟨Hw,w⟩+r(w), q a holomorphic polynomial of degree 2 with q(0) = 0, H = H(φ)(z), |r(w)| ≤ η|w|² for |w| ≤ ρ(η). For deg p ≤ k, F(w) = p(z+w)e^{-kq(w)/2}, |F|² sub-mean on circles and the weight e^{-k⟨(H+η)w,w⟩} invariant under w ↦ e^{iθ}w: |p(z)|²∫_{|w|<ρ}e^{-k⟨(H+η)w,w⟩} ≤ ∫_{|w|<ρ}|F|²e^{-k⟨(H+η)w,w⟩} ≤ e^{kφ(z)}∫|p|²e^{-kφ}. The left integral is k⁻ⁿ∫_{|w|<ρ√k}e^{-⟨(H+η)w,w⟩}, and tends (times kⁿ) to πⁿ/det(H+η). So limsup k⁻ⁿB_k(z) ≤ π⁻ⁿdet(H+η); η → 0; kⁿ/N_k → n!. H+η is positive definite, so det H = 0 needs no special case.
- **`eventually_le_integral_bergman`.** g = maDensity φ, ∫g ≤ Lⁿ, ∫g_k = 1. (g_k-g)⁺ → 0 everywhere and ≤ G, so ∫(g_k-g)⁺ → 0. ∫fg_k = F-∫(F-f)g_k ≥ F-∫(F-f)g-F∫(g_k-g)⁺ ≥ ∫fg-F(Lⁿ-1)-F∫(g_k-g)⁺.

## Comparison
V = polyEnvelope K φ (uniformly continuous, sub-mean, ℓ-C ≤ V ≤ ℓ+C, V ≤ φ on K). Put f = χ(h+M), F = max f; f, F, B, h, M are fixed. 0 < ε, t ≤ 1.
v smooth psh with V ≤ v ≤ V+ε (Smoothing); φ' = v+εℓ, ψ = φ'+th: good weights with (1+ε)ℓ-C ≤ φ', ψ ≤ (1+ε+tB)ℓ+C. κ = sup_K ℓ. L_k = `logGram`, β_k = N_k⁻¹B_k.
  (S1) t∫hβ_k^μ dμ ≥ L_k(μ,φ+th) - L_k(μ,φ), by (G2).
  (S2) L_k(μ,φ+th) ≥ L_k(dV,ψ) - ε(1+κ) - o(1): on K, ψ ≤ φ+th+ε(1+κ), so ∫|p|²e^{-k(φ+th)}dμ ≤ μ(K)e^{kε(1+κ)}C'kⁿ∫|p|²e^{-kψ}dV by `exists_sq_norm_le`; (G1).
  (S3) L_k(μ,φ) ≤ L_k(dV,φ')+2ε+o(1): Bernstein-Markov with ε and `sq_norm_le_mul_exp_polyEnvelope` give |p|² ≤ C_εe^{εk}‖p‖²_μ e^{kV} on E, and φ'-V ≥ εℓ, so ∫e^{-k(φ'-V)}dV is bounded; (G1).
  (S4) L_k(dV,ψ) - L_k(dV,φ') ≥ t∫hβ_k^ψ dV, by (G2) at ψ. h has log growth, so h|p|²e^{-kψ} is integrable for k large.
  So ∫hβ_k^μ dμ ≥ ∫hβ_k^ψ dV - ε(3+κ)/t - o(1)/t, and h ≥ f-M, `eventually_le_integral_bergman` with L = 1+ε+tB: ≥ ∫f maDensity ψ - M - F(Lⁿ-1) - ε(3+κ)/t - o(1).
  Weak continuity (constant C(f,2+B), fixed before ε, t, i): |∫f(maDensity ψ - maDensity u_i)| ≤ C(f,2+B)·sup_{supp f}|ψ-u_i| ≤ C(f,2+B)(ε(1+sup ℓ)+t sup|h|+sup_{supp f}|V-u_i|).
  Order: t small, then ε small (ε = t²), then i₀, then k₀.

## ConvexBody
- `norm_eval_le_exp`: ζ = r(w+1/w)/2 with |w| ≥ 1; w^d q(r(w+1/w)/2) =: Q(w) polynomial with Q(w) = w^{2d}Q(1/w), |Q| ≤ M on |w| = 1, so |q(ζ)| ≤ M|w|^d; |w| ≤ |ζ|/r+√((|ζ|/r)²+1) ≤ e^{|ζ|/r}. `norm_eval_zero_le`: the same for the segment [τ,1], where 0 corresponds to |w| = (1+√τ)/(1-√τ).
- Growth: closedBall(a,ρ) ⊂ L (real ball): |p| bounded on a complex ball by e^{Cm} (twice `norm_eval_le_exp`), then `sq_norm_polyEval_le`.
- Continuity: for every ε there is δ with V ≤ ε on the δ-neighbourhood of toCn '' L. b ∈ L, |v| ≤ δ, x_t = b+t(a-b), closedBall(x_t,tρ) ⊂ L. For t ≥ τ and v = c+id: x_t+c has a real ball of radius tρ/2 in L, so log|p(x_t+v)| ≤ m·2|v|/(τρ); extrapolate from t ∈ [τ,1] to 0 along t ↦ p(b+v+t(a-b)): V(b+v) ≤ 2(2|v|/(τρ)+log((1+√τ)/(1-√τ))). First τ, then |v|. Then translate the competitors: V(z+h) ≤ V(z)+ε for |h| < δ.

## Equilibrium (K ⊂ ℝⁿ)
- `exists_isSmoothPsh_extension`: w(x+iy) = g(x)+Λ|y|², H(w) = ¼D²g+½ΛI ≥ 0 for Λ ≥ ½sup‖D²g‖. Take r ≥ 1 (replace r by max r 1), v = Bℓ-A and R > r with v+1 ≤ w on B_r, v > w+1 on |z| = R, v ≥ M outside B_R; `exists_glue`. On ℝⁿ, h ≥ w = g in B_R, and h = v ≥ M ≥ g outside.
- **`tendsto_bergman`.** u_i from Smoothing for V, |u_i-ℓ| ≤ C uniformly in i. The hypothesis gives c_n∫f det H(u_i) → a∫f dμeq with a = c_n/c, for f ∈ C_c (c ≠ 0, because μeq is a probability measure). `exists_le_setIntegral_maDensity` with a cut-off gives a ≥ 1. For g ∈ C_c^∞(ℝⁿ), h from the extension on a ball that contains K: ∫gβ_k^μ dμ = ∫hβ_k^μ dμ ≥ ∫χ(h+M)maDensity(u_i) - M - δ → a∫χ(h+M)dμeq - M - δ ≥ a∫χ(g+M)dμeq - M - δ (μeq is carried by ℝⁿ); χ ↑ 1, g+M ≥ 0, a ≥ 1: liminf ≥ ∫g dμeq. The same for -g. For f continuous with compact support on ℂⁿ: f∘toCn is a uniform limit of functions g, and all the measures have mass 1.

## Convergence (paper)
siciak: log⁺|p|/deg p over deg p ≥ 1, so 2·siciak = envelope of the weight 0. No special case n = 0. `IsEquilibriumMeasure` for u_i/2 on W = ℂⁿ gives `IsMongeAmpereLimit` for the image of μeq by toCn, with constant c·2⁻ⁿ.
`diag_eq_bergmanFun`: both are the supremum of |p(x)|²/∫|p|² (complex p: real and imaginary parts of the coefficients). Bernstein-Markov: the hypothesis of the definition, for real p; the same splitting, and closure Ω by continuity. Compiled by referee B except three facts (`scratch/refB/T.lean`, `test_final`): (a) `IsAdmissible ((volume.restrict Ω).map toCn) (fun _ ↦ 0) k`: a complex polynomial that is 0 on an open set of ℝⁿ is 0 (`MvPolynomial.funext_set`); (b) f ∈ C_c(ℝⁿ) extends to F(z) = f(Re z)·max(0, 1-‖Im z‖) in C_c(ℂⁿ); (c) `HasBernsteinMarkov` on toCn '' closure Ω: |p|² = a²+b² with a, b ∈ `polySpace n k`, C k^N ≤ C'e^{εk}, closure by continuity.
