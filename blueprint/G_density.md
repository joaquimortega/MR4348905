# G. `Density/{Convex, Ball}`, `Ball/Asymptotics`
Paper: Theorems 1, C, 8 and the Remark after Theorem 8.
- `limsup_measure_le`, `le_liminf_measure`: `Transport.lean` has the versions for frontier zero and open sets.
- `integrableOn_inv_sqrt_bdDist`: `(√d)⁻¹≤2·domainSize k/kⁿ` if `√d≥1/k`. By `isLocalized` and Theorem 3, `∫_ΩdomainSize_k/kⁿ≤C∫β_k/kⁿ=C dim P_k/kⁿ≤C'`; Fatou as `k→∞` (`domainSize_k/kⁿ=1/(√d+1/k)↑1/√d`).
- `absolutelyContinuous`: `β_k/dim P_k≤C/√d` (Theorem 3), so `∫fdμeq≤C∫_Ωf/√d` for `f≥0` continuous with compact support; for a compact null set `F` take `f↓1_F`; inner regularity.
- **Theorem 1** (`limsupLE_convex`): Theorem 5 gives separation, `exists_sum_le_succ` the Bessel inequality in degree `k+1`, `IsInterpolating.limsupLE`. The proof of the paper, with BBN isolated in the hypothesis `hlim`.
- **`diag_ball_zero`**: `a=0`, `τ_0=(δ_1+δ_{-1})/2`, `eq_zonalKer`, `t_{±1}=|x|²±(1-|x|²)`.
- `tendsto_diag_ball_zero`: `S_k(1)/dim P_k=1+C(k+n-1,n)/C(k+n,n)→2`; `S_k(2|x|²-1)/S_k(1)→0` (`exists_one_sub_mul_abs_eval_zonalSum_one_le`).
- **`tendsto_diag_ball`, `a>0`**: `w(y)=(1-|y|²)^a`, `μ_a=wμ_0`, `w≤1`, `Q(y)=(1-|y-x|²/4)^j∈P_{2j}`, `0≤Q≤1` on `𝔹`, `Q(x)=1`, `j=⌊ηk⌋`. *Upper bound*: for `p∈P_k`, `p(x)²≤β_{k+2j}(μ_0,x)∫p²Q²dμ_0`. Near `x` (`|y-x|<δ`) `w≥w(x)-ε`; far, `Q²≤(1-δ²/4)^{2j}` and `∫p²dμ_0≤Ck^{n+2a}∫p²dμ_a` (`p(y)²≤β_k(μ_a,y)∫p²dμ_a`, Proposition 4). So `limsupβ_k(μ_a,x)/dim P_k≤(1+2η)ⁿ/(M_0(w(x)-ε))`. *Lower bound*: `p=K_{k-2j}(μ_0;x,·)Q∈P_k`: `∫p²dμ_a≤(w(x)+ε+(1-δ²/4)^{2j})β_{k-2j}(μ_0,x)`. Then `η,ε→0`. `tendsto_dimPoly_div`.
- **`bergmanConvergence_ball`**: `β_k/dim P_k≤C(1-|x|²)^{-a}`, `(1-|x|²)^{a-1/2-a}` integrable: dominated convergence; the limit is `M_0⁻¹∫f(1-|x|²)^{-1/2}`. In the paper this is BBN; here it is proved, so Theorem 8 needs no hypothesis.
- **Theorem 8**: `IsSampling.liminfGE`; `IsInterpolating.limsupLE` with separation and Bessel in degree `k+1` for `μ_a`.
- `volume_frontier_distBall`: the frontier is in `{|y|=1}∪{h(x)h(y)=cos r-⟨x,y⟩}`, contained in the zeros of `(cos r-⟨x,y⟩)²-(1-|x|²)(1-|y|²)`, not identically zero: along `y=tv`, `v⊥x` or `v=x`, the coefficient of `t²` is `(1-|x|²)|v|²+⟨x,v⟩²>0` for `v=x≠0` or, if `x=0`, any `v≠0`. Zeros of a polynomial have measure zero (Mathlib `MvPolynomial` / sibling lemma). For `r≤0` or `r>π` trivial.
- `Main.theorem1`: `hBBN` gives `hlim`; `μeq≪volume`; spheres have measure zero.
- NOTEBOOK. Remark after Theorem 8: "any open set" is right for sampling; for interpolation the boundary must have measure zero (document I).
