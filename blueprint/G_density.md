# G. `Density/{Convex, Ball}`, `Ball/Asymptotics`
Paper: Theorems 1, C, 8 and the Remark after Theorem 8.
- Sets: `LimsupLE.measure_le_of_frontier`, `LiminfGE.measure_le` and `countingMeasure_apply` in `Transport.lean`.
- `integrableOn_inv_sqrt_bdDist`: `(√d)⁻¹≤2·domainSize k/kⁿ` if `√d≥1/k`. By `isLocalized` and Theorem 3, `∫_ΩdomainSize_k/kⁿ≤C∫β_k/kⁿ=C dim P_k/kⁿ≤C'`; Fatou as `k→∞` (`domainSize_k/kⁿ=1/(√d+1/k)↑1/√d`).
- `exists_sq_le`: `p(x)²≤β_k(x)∫p²` (`IsKernel.sq_le`), `β_k≤Ck^{n+1}` (Theorem 3), `N=n+1`.
- `exists_limit_bounds`: sibling `Convex/Domain.lean`, `exists_limit_bounds`. `β_k/dim P_k≤C/√d`, so `∫fdμeq≤C∫_Ωf/√d` for `f≥0` continuous with compact support; `β_k/dim P_k≥c/(√d+1/k)` and Fatou for the other inequality; then inequality of measures from continuous functions (both finite, regular).
- **Theorem 1** (`limsupLE_convex`): Theorem 5 gives separation, `exists_sum_le_succ` the Bessel inequality in degree `k+1`, `IsInterpolating.limsupLE`. The proof of the paper, with BBN isolated in the hypothesis `hlim`.
- **`diag_ball_zero`**: `a=0`, `τ_0=(δ_1+δ_{-1})/2`, `eq_zonalKer`, `t_{±1}=|x|²±(1-|x|²)`.
- `tendsto_diag_ball_zero`: `S_k(1)/dim P_k=1+C(k+n-1,n)/C(k+n,n)→2`; `S_k(2|x|²-1)/S_k(1)→0` (`exists_one_sub_mul_abs_eval_zonalSum_one_le`).
- **`exists_diag_le_mul_diag_zero`** (uniform on compact sets; `w` is uniformly continuous there, and `w≥w_0>0`; for `η≥1/2` the second estimate has degree `k-2⌊ηk⌋=0` and follows from `β_k→∞`) **and `tendsto_diag_ball`, `a>0`**: `w(y)=(1-|y|²)^a`, `μ_a=wμ_0`, `w≤1`, `Q(y)=(1-|y-x|²/4)^j∈P_{2j}`, `0≤Q≤1` on `𝔹`, `Q(x)=1`, `j=⌊ηk⌋`. *Upper bound*: for `p∈P_k`, `p(x)²≤β_{k+2j}(μ_0,x)∫p²Q²dμ_0`. Near `x` (`|y-x|<δ`) `w≥w(x)-ε`; far, `Q²≤(1-δ²/4)^{2j}` and `∫p²dμ_0≤Ck^{n+2a}∫p²dμ_a` (`p(y)²≤β_k(μ_a,y)∫p²dμ_a`, Proposition 4). So `limsupβ_k(μ_a,x)/dim P_k≤(1+2η)ⁿ/(M_0(w(x)-ε))`. *Lower bound*: `p=K_{k-2j}(μ_0;x,·)Q∈P_k`: `∫p²dμ_a≤(w(x)+ε+(1-δ²/4)^{2j})β_{k-2j}(μ_0,x)`. Then `η,ε→0`. `tendsto_dimPoly_div`.
- **`bergmanConvergence_ball`**: `β_k/dim P_k≤C(1-|x|²)^{-a}`, `(1-|x|²)^{a-1/2-a}` integrable: dominated convergence; the limit is `M_0⁻¹∫f(1-|x|²)^{-1/2}`. In the paper this is BBN; here it is proved, so Theorem 8 needs no hypothesis.
- **Theorem 8**: `IsSampling.liminfGE`; `IsInterpolating.limsupLE` with separation and Bessel in degree `k+1` for `μ_a`.
- `eq_ballEquilibrium`: `ballMeasure n (1/2)=volume.restrict (ball 0 1)`, `bergmanConvergence_ball`, `exists_sq_le`, `hBBN`; two finite measures with the same integrals of continuous functions with compact support are equal.
- `volume_frontier_distBall`: the frontier is in `{|y|=1}∪{h(x)h(y)=cos r-⟨x,y⟩}`, contained in the zeros of `(cos r-⟨x,y⟩)²-(1-|x|²)(1-|y|²)`, not identically zero: along `y=tv`, `v⊥x` or `v=x`, the coefficient of `t²` is `(1-|x|²)|v|²+⟨x,v⟩²>0` for `v=x≠0` or, if `x=0`, any `v≠0`. Zeros of a polynomial have measure zero (Mathlib `MvPolynomial` / sibling lemma). For `r≤0` or `r>π` trivial.
- `Main`: `hBBN` and `exists_sq_le` give `hlim`; `μeq≪volume` by `exists_limit_bounds`; spheres have measure zero. `theorem1` and `theorem8` use the route of the paper (`limsupLE_convex`, `limsupLE_ball`), the general versions use `IsInterpolating.limsupLE`. `theorem8_distBall`, sampling: the interior of the ball has the same measure.
- NOTEBOOK. Remark after Theorem 8: "any open set" is right for sampling; for interpolation the boundary must have measure zero (document I).

## Implementation notes
- `exists_diag_le_mul_diag_zero`: the case of large `η` is reduced to `η≤1/4` by the monotonicity of the diagonal in the degree (for both inequalities), so `β_k→∞` is not used. New public lemmas: `integral_ballMeasure_eq_integral_zero`, `ballMeasure_le_ballMeasure_zero`.
- `integrableOn_inv_sqrt_bdDist` needs only the lower bound of Theorem 3, not `isLocalized`.
- `exists_limit_bounds`: since `d^{-1/2} dV` is integrable, the integrals are Bochner integrals and the lower inequality uses dominated convergence instead of Fatou.
- `volume_frontier_distBall`: the quadric is nonzero for every `r`, so there is no case `r≤0` or `r>π`; its zeros are null by `MvPolynomial.volume_setOfPred_eval_eq_zero` (Tau Ceti).
- `Main`: the hypothesis `hn` of `theoremC_of_bergmanConvergence` is not used (`IsSampling.liminfGE`, `isAdmissible` and `LiminfGE.measure_le` do not need it); the statement is kept and the linter warns.
