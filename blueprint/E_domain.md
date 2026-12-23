# E. `Domain/{Geometry, Metric, Kernel, Carleson}`
Paper: Section 2.2, Theorem 3, Theorems 5 and 6. `d=bdDist Ω`, `ρ₀=modelDist Ω` (a distance on `ℝⁿ`: sum of `|x-y|` and a pseudodistance), `σ_B=scaledDist p r`.

## `Geometry`
From `/data/lean/papers-lean/MR3805019/RealSampling/Convex/DomainGeometry.lean`: interior ball of radius `r₀` (`exists_interior_ball`) and supporting half-space (`exists_support`): `x=b-d(x)ν`, `Ω⊂{⟨b-y,ν⟩>0}`; the inequality `d(y)≤⟨b-y,ν⟩` holds because the ball `B(y,d(y))⊂Ω` is in the half-space. `r≤r₀` below.

**`exists_frame`** collects what the other files use. `b(x)`, `ν(x)`: from `exists_support` (choice). *Tangent ball*: let `B(p,r)⊂Ω` be the ball of `exists_interior_ball`, `d(x)<r`, `d(x)≤r-|x-p|`. It is in the half-space, so `⟨b-p,ν⟩≥r`, and `|b-p|≤|b-x|+|x-p|≤r`: `p=b-rν`. If `d(x)≥r`, `B(b-rν,r)⊂B(x,d(x))⊂Ω`. The other three facts are (E1), the estimate of the normals and `exists_isAdaptedBall`, all proved below; the statements that follow are deduced from `exists_frame`.

**Notation at `x`, `d(x)<r`**: `p=b-rν`, `τ(y)=⟨b-y,ν⟩` (height), `s(y)` the component of `y-b` orthogonal to `ν`, `|s(y)|≤|y-x|`; `e(y)=r-|y-p|`, `|y-p|²=(r-τ)²+|s|²`. Then `e(x)=d(x)`; if `y∈B(p,r)`, `e(y)≤d(y)≤τ(y)`; and if `τ(y)≤r/2`, `τ(y)-e(y)=|s|²/(|y-p|+r-τ)≤2|s|²/r` (true also if `e<0`). **(E1)** So `√d(y)≤√τ(y)≤√(d(y))+C|x-y|` when `d(x)<r/4` and `|x-y|<r/4`.
- **`exists_isAdaptedBall`.** `exists_interior_ball` gives `p` with `min(r,d(x))≤r-|x-p|`; the other inequality holds because `B(p,r)⊂Ω`. (1) `σ_B(x,y)≃|x-y|+|√e(x)-√e(y)|` in `B(p,r)`: the height is `ψ(√(e/r))`, `ψ(s)=s√(2-s²)`, Lipschitz, `ψ'≥c` on `[0,1/2]`; if one of `e(x),e(y)` is `≥r/4` then `|√e(x)-√e(y)|≤C|x-y|`. (2) `d(x)≥r`: `p=x`, both distances are `≃|x-y|`, as `√d`, `√e` are Lipschitz near values `≥r`. (3) `d(x)<r`. `ρ₀≤C(…)`: if `d(y)≥d(x)`, `√d(y)≤√τ(y)≤√e(y)+C|x-y|` if `τ≤r/2`; if `τ(y)>r/2`, either `d(x)≥r/4` (Lipschitz) or `|x-y|≥r/4` (`d` is bounded). If `d(y)<d(x)`: `√d(x)-√d(y)≤√e(x)-√e(y)`. The converse: if `e(y)<d(x)`, `√e(y)≥√d(y)-C|x-y|`, same cases; if `e(y)≥d(x)`, `√e(y)-√e(x)≤√d(y)-√d(x)`.
  NOTEBOOK: the paper says that the distances in the tangent ball and in `Ω` are equivalent; this is true only from points of the axis.
- **`exists_mem_adaptedBall`** (repair of Theorem 5). Normals: for `b,b'∈∂Ω` with normals `ν,ν'` and tangent balls of radius `r`: `⟨b'-(b-rν),ν'⟩≥r`, `⟨b-(b'-rν'),ν⟩≥r`; adding, `r|ν-ν'|²≤⟨b'-b,ν'-ν⟩`, so `|ν-ν'|≤|b-b'|/r`. If `d(x)≤r/2`: `b-b'=x-y+d(x)ν-d(y)ν'`, so `|b-b'|≤4|x-y|`. Let `D=ρ₀(x,y)≤δ`. If `d(x)≥r/2`: `z=y` (`y∈B(p,r)` as `|x-p|≤r/2`). If `d(x)<r/2`: `z=y-ην'`, `η=9D²/r`. It is on the axis of `y`, in its ball. In the ball of `x`: `τ(z)≥d(y)+η/2≥η/2`, `|s(z)|≤|x-y|+η|ν-ν'|≤2D`, `τ(2r-τ)≥rη/2>4D²≥|s|²` (`D>0`; if `D=0`, `x=y`). `ρ₀(y,z)≤η+√η≤CD`, triangle inequality.
- **`exists_cube`**: orthonormal basis with `ν` in place `i₀`; `c` such that `L-(e(y)_{i₀}+c)=τ(y)`, the other coordinates of `x` are `0`; `L=diam Ω+1`; `0<d(y)≤τ(y)≤diam Ω`. The estimate `|√τ(y)-√d(x)|≤Cρ₀(x,y)`: (E1) if `d(x)<r/4`, `|x-y|<r/4`; if `d(x)≥r/4`, `τ(x)=d(x)` and `τ` is 1-Lipschitz; if `|x-y|≥r/4` all is bounded.

## `Metric`
- **Volumes**: lower: `{y∈B(p,r):σ_B(x,y)<ρ/C}⊂B_Ω(x,ρ)` and (3.8) for `a=1/2`, scaled; the height of `x` in the ball is `≃√min(r,d(x))≃√d(x)`. Upper: if `d(x)≥r/2` or `ρ≥c₀` use `|B(x,ρ)|≤Cρⁿ`. If not, the translation `y↦z=y-ην`, `η=9ρ²/r`, sends `B_Ω(x,ρ)` into `{z∈B(p,r):σ_B(x,z)<Cρ}`: `τ(z)≥η`, `|s(z)|≤ρ`; `|√d(z)-√d(y)|≤√η`. Then (3.8). (`n≥1`; for `n=1` there is no `s`.)
- `isLocalized`: `Q=n+1`, `q=1`; for `R/k>1` use `|Ω|<∞`.

## `Kernel`
- In `exists_abs_scaledKernel_le` and `…sub_le` replace `C₀` by `max C₀ 1`; for `γ<0` use `σ_B≤C₀ρ₀` instead of `σ_B≥cρ₀`.
- `setIntegral_scaledKernel_mul`: change of variables, `dμ_{1/2}=χ_𝔹dV`, sphere of measure zero.
- `exists_abs_scaledKernel_le`: Theorem A (4) in the ball, slow variation `V(y')≤V(x')(1+kσ_B)`, `V(x')≃domainSize`, `σ_B(x,y)≥cρ₀(x,y)`. `…sub_le`: Theorem A (5) with `(w,x,y):=(y',z',x')` and symmetry; `σ_B(x,z)≤Cρ₀(x,z)≤1/k`.
- **`exists_peak`** (proof of Theorem 6, Figure 2). `j=⌊k/(2n)⌋≥1`. In the cube, `ℓ_i(t)=L_j^{1/2}(x_i/L,t/L)` for dimension 1, `q=∏_iℓ_i(y_i)/(cV_i)`, `V_i=ballSize 1 (1/2) j (x_i/L)`, degree `≤2jn≤k`. `V_i≃j` for `i≠i₀`, `V_{i₀}≃j/(√d(x)+1/j)`. By (6) `ℓ_i≥cV_i` if the 1-dimensional distance of `x_i,y_i` is `≤ε/j`: true for `y∈B_Ω(x,ε'/k)` by `exists_cube`. `∫_Ωq²≤∏∫_{-L}^Lℓ_i²/(cV_i)²≤C∏V_i⁻¹≤C/domainSize`. `k<2n`: `q=1`. NOTEBOOK: the paper takes `L_k` in each variable, which gives degree `2kn`.
- **Theorem 3.** Upper: `∫_{B(p,r)}q²≤∫_Ωq²`, so `β_k(Ω,x)≤β_k(B(p,r),x)=r^{-n}β_k(μ_{1/2},x')≤CV`. Lower: `β_k≥q(x)²/∫q²` with the peak.

## `Carleson`
- `exists_abs_sub_le`: `z` from `exists_mem_adaptedBall`; `q(x)-q(z)=∫_{B(p,r)}(k_p(x,w)-k_p(z,w))q(w)dw`; Cauchy–Schwarz, `…sub_le`, Lemma B (`β=0`) give `Ckρ₀(x,z)V(x)^{1/2}‖q‖`; the same for `y,z` in the ball of `y`.
- **Theorem 5**: as for the ball, with `exists_abs_sub_le`; then `ρ≃ρ₀`. Disjointness with `ε/2`: triangle inequality for `ρ₀` (not for `ρ`): if `w` is in both balls, `ρ₀(x,y)≤ρ₀(x,w)+ρ₀(y,w)≤2Cε'/k`.
- **Theorem 6, necessity**: peak `q`: `ν_k(B_{ρ₀}(x,ε/k))≤∫q²dν_k≤C∫_Ωq²≤C/V`; change of radius `exists_measure_ball_le`; `B_ρ(x,1/k)⊂B_{ρ₀}(x,C/k)`, `|B_ρ(x,1/k)|≥|B_{ρ₀}(x,1/(Ck))|≥c/V`. **Sufficiency** (as in the paper): `q²∈P_{2k}` is reproduced by `L_{2k}` in the ball of `x`: `q(x)²=∫_{B(p,r)}k_{2k}(x,y)q(y)²dy≤C∫_ΩV_k(x)(1+kρ₀(x,y))^{-γ}q(y)²dy` (`setIntegral_scaledKernel_mul`, `exists_abs_scaledKernel_le` in degree `2k`, `V_{2k}≤2^{n+1}V_k`); `exists_lintegral_le_of_ball` (radius `1/(Ck)`).
- `exists_sum_le_succ`: as in the ball.

## Implementation notes (`Geometry`, `Metric`)
- `Domain/Frame.lean` (new) holds the sibling's interior ball and supporting half-space, the facts on heights and square roots, the coordinates of a tangent ball and the comparison `σ_B≃|x-y|+|√e(x)-√e(y)|` (`exists_ballDist_scaled_bounds`).
- `ψ(s)=s√(2-s²)`: the two bounds are obtained from `(ψs-ψt)(ψs+ψt)=(s-t)(s+t)(2-s²-t²)`, without derivatives.
- `exists_mem_adaptedBall`: `|s(z)|≤|z-x|≤|x-y|+η≤2D` (no estimate of the normals in this step); `δ=min(r/9, 1/(C+1))`.
- `abs_sqrt_bdDist_sub_le` (`|√d(x)-√d(y)|≤√|x-y|`) was added as a public lemma of `Geometry`, used also in `Metric`.
