# H. `Ball/Universality`, `Fuglede/{Bessel, Orthogonal}`, `Orthogonal/{Sampling, Basis}`
Paper: Section 3.4.

## `Universality`
- **Lubinsky's inequality**: `D=K-L` for fixed `x`. `∫(K(x,·)-L(x,·))²dμ=K(x,x)-2L(x,x)+∫L(x,·)²dμ≤K(x,x)-L(x,x)` (`μ≤ν`). By reproduction in `V` with `μ`: `(K-L)(x,y)²≤K(y,y)∫(K(x,·)-L(x,·))²dμ`. Exchange `x` and `y` (symmetry). `IsL2Space V μ` follows from `IsL2Space V ν`: `MemLp` by `μ≤ν`; if `f=0` μ-a.e., `f(x)=∫K(x,·)f dμ=0`.
- **`a=0`**: `K_k(x,y)=(2M_0)⁻¹(S_k(t_1)+S_k(t_{-1}))`, `t_{±1}=⟨x,y⟩±hh'`. With `kx→u`, `ky→v`: `2k²(1-t_1)→|u-v|²`, `t_{-1}→-1`. Mehler–Heine with `α+1=n/2`; the second term is `O(1/k)S_k(1)`.
- **`a>0`**: `μ_a≤μ_0`, so `β_k(μ_a)≥β_k(μ_0)`. Claim: `β_k(μ_a,y_k)/β_k(μ_0,y_k)→1` for `ky_k→v`. By `exists_diag_le_mul_diag_zero`, `β_k(μ_a,y_k)≤(1+2ε)β_{m_k}(μ_0,y_k)`, `m_k=k+2⌊ηk⌋`; by the case `a=0` with `x=y` along the degrees `m_k` (`m_ky_k→(1+2η)v`) `β_{m_k}(μ_0,y_k)/β_{m_k}(μ_0,0)→1`, the same for `k`, and `β_{m_k}(μ_0,0)/β_k(μ_0,0)→(1+2η)ⁿ`. Then `η,ε→0`. So `|K_k(μ_a)-K_k(μ_0)|²≤β_k(μ_a,x)(β_k(μ_a,y)-β_k(μ_0,y))=o(k^{2n})`.

## `Fuglede/Bessel`
- `integral_exp_inner_ball`: series of `exp`; odd moments vanish; for a unit vector `x` `exists_integral_mul_zonalKer` with `a=1/2`, `q=1`, `h(x)=0` gives `|𝔹|⁻¹∫⟨x,y⟩^{2i}dy=(1/2)_i/(n/2+1)_i`; `(2i)!=4^ii!(1/2)_i`; `|𝔹|=π^{n/2}/Γ(n/2+1)` (`EuclideanSpace.volume_ball`).
- `f=√rJ_ν(r)`: TauCeti `besselJ_ode`. `q(r)=(ν²-1/4)/r²`, `F=e^{-ir}(f'+if)`, `F'=e^{-ir}qf`, `|F'|≤|q||F|`. `|F(s)|≤|F(r)|e^{C/r}` for `s≥r` (Grönwall). At a zero `r`: `F(r)=e^{-ir}f'(r)`, `f'(r)≠0` (else, by Grönwall forwards and backwards, `F=0` on `(0,∞)`, `f=0`, and by continuity `J*_ν(0)=0`, but `J*_ν(0)>0`). Take `C>0` also for `ν=1/2`, where `q=0`.
- **`exists_abs_sin_sub_le`**: `e^{ir'}(F(r')-F(r))=f'(r')-f'(r)e^{i(r'-r)}` has modulus `≤C|f'(r)|(r'-r)/r²`; its imaginary part is `-f'(r)sin(r'-r)`.
- **`exists_sin_sub_ne_zero`**: if `sin(r'-r)=0`, `D'=r'-r≥π`, the imaginary part of the same identity gives `∫_r^{r'}q(s)f(s)sin(r'-s)ds=0`. `f(s)=f'(r)sin(s-r)+O(|f'(r)|/r²)` on `[r,r+D]`, `sin(r'-s)=∓sin(s-r)`. So `0=c∫q sin²(s-r)+O(r^{-4})`, but `∫q sin²≥c'(ν²-1/4)r^{-2}π/2`: contradiction for large `r`.

## `Fuglede/Orthogonal` (Theorem D; the paper quotes Fuglede [9])
`Λ` infinite; the distances are zeros of `J*`, `J*(0)>0`, so they are bounded below and `Λ` is unbounded. Fix `a∈Λ`; `λ_j∈Λ`, `y_j=λ_j-a`, `r_j=|y_j|→∞`, `y_j/r_j→ω`. For `b∈Λ`, `u=b-a`, `r'_j=|y_j-u|`, `t=-⟨ω,u⟩`: `r'_j-r_j→t`, by `exists_abs_sin_sub_le` `sin(r'_j-r_j)=O(r_j^{-2})`, so `sin t=0` and `r'_j-r_j-t=O(r_j^{-2})`. From `(r'_j-r_j)(r'_j+r_j)=|u|²-2⟨y_j,u⟩`: `2⟨y_j-r_jω,u⟩→|u|²-t²=|Pu|²`, `P` the projection on `ω^⊥`. Let `z_j=y_j-r_jω`. All `y_i` are differences `u`; on `V=span{y_i}` (contains `ω` and `z_j`) `⟨z_j,·⟩` converges, so `z_j→z`, `2⟨z,u⟩=|Pu|²`. `|z_j+r_jω|=r_j` gives `⟨z_j,ω⟩=-|z_j|²/(2r_j)→0`: `z⊥ω`. For `u=y_i`: `Py_i=Pz_i→z`, `2⟨z,Py_i⟩=|Py_i|²`; `i→∞`: `2|z|²=|z|²`, `z=0`, so `Pu=0` for all `u`: **`collinear`**. Then `|b-a|=|t|`: **`sin_dist`** (the argument for the pair `a,b`).
**`finite`**: `n≥2`, `ν=n/2>1/2`; `a≠b∈Λ`, `λ_j` in the line, `|λ_j|→∞`: the two distances to `a` and `b` are zeros that differ exactly by `|a-b|`, `sin|a-b|=0`, contradiction with `exists_sin_sub_ne_zero`.
`Main.theoremD`: `integral_exp_inner_ball` with `ξ=u-v`. `theoremD_bessel`: `besselJ_eq_rpow_mul_besselStar`, `u≠v`.

## `Orthogonal/Sampling`
- **Proposition 9.** `k₁=2`. `k<k₁`: `p=1` in (3.6) gives `Λ≠∅`, and `A/k>π`. `k≥k₁`: `j=⌊k/2⌋`, `p=L_j(x₀,·)∈P_k`. If no point is in `B(x₀,A/k)`: `ck^n≤β_j(x₀)≤CΣ_bp(b)²/β_k(b)≤CV_k(x₀)Σ_b(1+kρ(x₀,b))^{-2γ}`, and by separation the sum is `≤C∫_{ρ(x₀,y)≥(A-ε)/k}V_k(y)(1+kρ)^{-2γ}dμ_a≤C(1+A)^{-1}` (Lemma B, with one power taken out): contradiction for `A` large. The paper divides the sum at `|λ-x₀|=1/2` and uses (3.10); here Lemma B does both parts.
- **Proposition 10.** `ε≤1`. Upper: disjoint balls `B(b,ε/(2k))⊂B(0,(M+ε)/k)`, volumes. Lower: `N≥cMⁿ` disjoint Euclidean balls of radius `A/k` in `B(0,M/k)` (maximal `2A/k`-separated set in `B(0,(M-A)/k)`), each has a point by Proposition 9 (`|x-y|≤ρ(x,y)`). `ball 0 (M/k)` is Euclidean.

## `Orthogonal/Basis`
- `integral_mul_eq`: `K(b,·)`, `b∈Λ`, are nonzero, orthogonal, so independent: `Λ` finite. `p=Σ_bp(b)K(b,·)/K(b,b)`.
- **`exists_mem_ball…`**: `A≥1`, `k≥4A≥4`, `j=⌊(k-2)/2⌋≥1`, `g=L_j(x₀,·)`, `f=(1-k²|y-x₀|²/A²)g·g` with factors in `P_k`. If no `b∈Λ` is in `B(x₀,A/k)`, the quadrature gives `∫f≤0`. But `∫|y-x₀|²g²≤∫ρ²g²≤Cj^{-2}∫g²` ((2.4), Lemma B; `∫g²≥cV_j(x₀)`), so `∫f≥(1-C'/A²)∫g²>0`. REASON for the difference with the paper: the paper applies Proposition 9, whose proof needs `Λ⊂𝔹`; the points of a basis could be outside.
- **`not_forall_exists_le_ncard`** (Remark after Theorem 2; contains the proof of Theorem 2). Let `U` be a nonprincipal ultrafilter (`hyperfilter ℕ`), `X={u:∃x_j∈Λ_j` for `U`-almost all `j`, `κ_jx_j→u` along `U}`. For `u≠v∈X`: `x_j≠y_j` for `U`-almost all `j`, `K(x_j,y_j)=∫K(x_j,·)K(y_j,·)=0`, so `J*(|u-v|)=0` by `tendsto_kernel_div`. By the hypothesis, for every `N` there are `N` sequences of different points in `B(0,M/κ_j)`; the limits (compactness) are different, since `u=v` would give `J*(0)=0`. So `X` is infinite, against Theorem D. (The paper: weak limit of the sets `X_k`.)
- **Theorem 2**: if false, bases exist for degrees `κ_j→∞`; for each `N` choose `N` disjoint balls `B(z_i,A)`, all in `B(0,M)`; for `κ_j≥4M` each `B(z_i/κ_j,A/κ_j)` has a point.

## Implementation notes
- `Universality`: the argument for `a>0` holds verbatim for `a=0`, so there is no case split. `m_i=κ_i+2⌊ηκ_i⌋`, and `β_{m}(μ_0,0)/β_κ(μ_0,0)→(1+2η)ⁿ` is taken from `tendsto_diag_ball_zero` and `tendsto_dimPoly_div`.
