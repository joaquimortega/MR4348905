# C. `Ball/{Average, Distance, Kernel, Volume, Carleson}`
Paper: Section 2.2 (the ball), Proposition 4, Theorem A, Lemma B, Theorem 7, (3.8). `h(x)=√(1-|x|²)`, `ρ=ballDist`, `X=(x,h(x))` unit vector of `ℝⁿ×ℝ`, `α=a+n/2-1`, `M_a=μ_a(𝔹)`, `V_k=ballSize n a k`.

## `Average`
- `zonalKer_eq_zonalAvg`: binomial theorem; the odd moments of `τ_a` are zero; `h(x)²=1-|x|²`.
- `zonalKer_mem_polySpace`: `⟨x,·⟩^{m-2i}(1-|·|²)^i∈P_m`.
- `inner_add_mul_height_mem`: `|⟨X,(y,uh(y))⟩|≤1`.
- **`exists_integral_mul_zonalKer`, `a>0`.** (1) Lift: for `F` continuous, `∫_{B^{n+1}}F(Y)(1-|Y|²)^{a-1}dY=c∫_𝔹(1-|y|²)^{a-1/2}∫F(y,uh(y))dτ_a(u)dy`: Fubini and `v=uh(y)`, since `1-|y|²-v²=h(y)²(1-u²)` and `h^{2(a-1)}h=h^{2a-1}`. (2) So the left side is, up to `c`, `∫_{B^{n+1}}g(⟨X,Y⟩)q̃(Y)(1-|Y|²)^{a-1}dY`, `q̃(y,v)=q(y)`. (3) Change `Y=OZ`, `O` linear isometry with `Oe_{n+1}=X`: `⟨X,Y⟩=Z_{n+1}`. (4) Slices `Z=(√(1-s²)η,s)`, `η∈𝔹`: `1-|Z|²=(1-s²)(1-|η|²)`, `dZ=(1-s²)^{n/2}dηds`. The integral is `∫g(s)(1-s²)^{a-1+n/2}Q₀(s)ds`, `Q₀(s)=∫_𝔹q̃(O(√(1-s²)η,s))(1-|η|²)^{a-1}dη`. `q̃∘O` is a polynomial of degree `≤k` in `(ζ,s)`; the monomials with odd degree in `ζ` have integral zero, so `Q₀` is a polynomial in `s` of degree `≤k`; `Q₀(1)=q̃(X)∫(1-|η|²)^{a-1}=q(x)·const`. Normalize; the constants agree by the case `g=q=1`.
- **`a=0`**: limit `a→0⁺`. Prove first the case `a>0` as a private lemma that contains also `|Q|≤max_𝔹|q|` on `[-1,1]` (from the normalized formula for `Q₀`). `∫zonalKer a g x·q dμ_a→` the same for `a=0` (moments `∫u^{2i}dτ_a=(1/2)_i/(a+1/2)_i→1`; `(1-|y|²)^{a-1/2}≤(1-|y|²)^{-1/2}`, integrable); the measures `jacobiMeasure α_a` also converge. The polynomials `Q_a` have degree `≤k` and `|Q_a|≤max|q|` on `[-1,1]`: a sequence `a_j→0` has `Q_{a_j}→Q_0` (finite dimension), `Q_0(1)=q(x)`, `|Q_0|≤max|q|`.
- `isAdmissible_ballMeasure`: `∫_𝔹(1-|x|²)^{-1/2}<∞` (polar coordinates, or Fubini), `isAdmissible_of_absolutelyContinuous` with `U` the open ball.

## `Distance`
`ρ(x,y)` is `InnerProductGeometry.angle X Y` in `WithLp 2 (ℝⁿ×ℝ)`; triangle inequality `InnerProductGeometry.angle_le_angle_add_angle`; `|X-Y|²=2(1-cosρ)`, `(2/π)ρ≤|X-Y|=2sin(ρ/2)≤ρ`; `|h(x)-h(y)|≤|X-Y|`. `ballDist_le_mul_dist`: `|h(x)-h(y)|≤2|x-y|/(2√(1-r²))` for `0≤r<1` and `chord_bounds`; `r<0`: empty.

## `Kernel`
- `ballSize_le_mul`: `h(x)+1/k≤h(y)+ρ+1/k≤(h(y)+1/k)(1+kρ)`.
- `eq_zonalKer`: the right side is in `P_k` and reproduces at `x∈𝔹` (`exists_integral_mul_zonalKer`, `integral_zonalSum_mul`). Uniqueness for `x∈𝔹`; for fixed `y` both sides are polynomials in `x` (symmetry), so they agree on `ℝⁿ`. `integral_locKernel_mul` in the same way.
- **Decay (2.4).** `t_u=⟨x,y⟩+uh(x)h(y)`, `1-t_u=(1-cosρ)+(1-u)hh'`. By `exists_abs_eval_zonalSum_le` with `m=m₁+m₂`: `|L|≤Ck^{n+2a}(1+k²(1-cosρ))^{-m₁}∫(1+k²hh'(1-u))^{-m₂}dτ_a`. First factor `≤C(1+kρ)^{-2m₁}`. The integral is `≤C(1+k²hh')^{-a}`, `m₂>a` (`a>0`: on `u≥0` `∫_0^1v^{a-1}(1+Hv)^{-m₂}dv≤C min(1,H^{-a})`, on `u<0` it is `≤(1+H)^{-m₂}`; `a=0`: `≤1`). Finally `(1+kh)(1+kh')≤2(1+k²hh')(1+kρ)`: if `h≤h'`, `kh'≤kh+kρ` and `2kh≤1+k²h²≤1+k²hh'`. As `√(VV')=k^{n+2a}/((1+kh)(1+kh'))^a`, take `2m₁≥γ+a`.
- **Lipschitz (2.5).** `W=(w,uh(w))`, `t_x-t_y=⟨W,X-Y⟩=⟨W-Y,X-Y⟩-|X-Y|²/2`, `|W-Y|²≤2(1-t_y)`. So with `z=k√(1-t_y)`, `r=ρ(x,y)≤1/k`: `|t_x-t_y|≤r(√2z/k+1/(2k))`. For `ξ` between `t_x` and `t_y`: `1+k²(1-ξ)≥max(1,(z-1/√2)²)≥c(1+z²)`. Mean value theorem and the estimate of the derivative: `|g(t_x)-g(t_y)|≤Ckr·k^{n+2a}(1+z²)^{1/2-m}`; continue as for (2.4) with the points `w,y`.
- `diag_le_locKernel_le_diag`: `M_a⁻¹L_k(x,·)=Σφ(j/k)(K_j-K_{j-1})(x,·)` (`K_{-1}=0`), and `(K_j-K_{j-1})(x,x)≥0`. `diag_le_integral_locKernel_sq_le_diag`: `∫(K_i-K_{i-1})(x,·)(K_j-K_{j-1})(x,·)=δ_{ij}(K_j-K_{j-1})(x,x)`, so the square of the norm is `Σφ(j/k)²(K_j-K_{j-1})(x,x)`.
- **Proposition 4** (`exists_diag_bounds_ball`; the paper quotes [15], the Cauchy–Schwarz inequality and the extremal characterization). Upper: `β_k≤M_a⁻¹L_k(x,x)≤CV_k(x)`. Lower, `k≥4`: `j=⌊k/4⌋`, `G=zonalSum φ(·/j)`, `p=T_{G²}(x,·)≥0` on `𝔹`, degree `≤4j≤k`. `∫p dμ_a=C∫G²dJ≤Cj^{n+2a}` (`q=1`, `integral_zonalSum_sq`). `p(x)=∫G(1-(1-u)h²)²dτ_a≥cj^{2(n+2a)}τ_a{1-u≤δ/(j²h²)}≥cj^{2(n+2a)}(1+jh)^{-2a}`. `p(y)≤Cj^{2(n+2a)}(1+j²hh')^{-a}(1+jρ)^{-γ}≤Cp(x)` as in (2.4). So `β_k(x)≥p(x)²/∫p²≥p(x)²/(sup p∫p)≥cp(x)/j^{n+2a}≥cV_j(x)≥c'V_k(x)`. `k<4`: `β_k≥β_0=1/M_a`, `V_k≤4^{n+2a}`.
- **(6)**: `L_k(y,y)≥M_aβ_k(y)≥cV_k(y)`, and `|L_k(y,x)-L_k(y,y)|≤CkρV_k(y)` by (2.5) with `w=y`.

## `Volume`
- Upper bound in (3.8): by (6) `cV_k(x)²μ_a(B(x,ε/k))≤∫L_k(x,·)²≤M_a²β_{2k}(x)≤CV_k(x)`; `r≤ε`: `k=⌊ε/r⌋`; `r>ε`: total mass.
- Lower: `∫L_k(x,·)²≥M_a²β_k≥cV_k(x)`; by (2.4) and the upper bound on dyadic shells `∫_{ρ>R/k}L_k(x,·)²≤CV_k(x)/R≤(c/2)V_k(x)`; `L_k²≤CV_k(x)²`; so `μ_a(B(x,R/k))≥c'/V_k(x)`; `k=⌈R/r⌉`.
- `isLocalized_ball`: previous results; for `R/k>π` use the total mass; in `exists_le_measure` use the radius `min(ε,1)/k`; `r^n(h+r)^{2a}` with `r=R/k` is `≤R^{n+2a}/V_k(x)`.
(The paper quotes (3.8) from Dai–Xu, Lemma 11.3.6.)

## `Carleson`
- **Separation** (observation after Theorem 5). `b≠c∈Λ_k`, `ρ(b,c)≤1/k`. `exists_interpolant` with values `1` at `b`, `0` at the others: `p(b)=√β_k(b)`, `p(c)=0`, `‖p‖²≤C`. `√β_k(b)=|p(b)-p(c)|=M_a⁻¹|∫(L_k(b,y)-L_k(c,y))p(y)|≤C(∫|L_k(b,y)-L_k(c,y)|²)^{1/2}≤CkρV_k(b)^{1/2}` by (2.5), slow variation and Lemma B (`IsLocalized.exists_lintegral_le`).
- **Theorem 7, necessity.** `j=⌊k/2⌋≥1`, `p=L_j(x,·)∈P_k`: `cV_j(x)²ν_k(B(x,ε/j))≤∫p²dν_k≤C∫p²dμ_a≤CV_j(x)`; then `IsLocalized.exists_measure_ball_le` and the volume of the balls. `k=1`: `p=1`.
- **Sufficiency** (as in the proof of Theorem 6). `p²∈P_{2k}`: `p(x)²=M_a⁻¹∫L_{2k}(x,y)p(y)²dμ_a`, `|L_{2k}(x,y)|≤CV_k(x)(1+kρ)^{-γ}` (slow variation, `V_{2k}≤CV_k`); `exists_lintegral_le_of_ball` with `f=p²`, `g=p²`. NOTEBOOK: the paper says "the necessity follows" at this point; it is the sufficiency.
- `exists_sum_le_succ_ball`: `exists_sum_dirac_le` in degree `k+1` with `β=K_k(b,b)≥cV_{k+1}(b)`, `ε/k≥ε/(k+1)`; then the sufficiency argument in degree `k+1`.

## The theorems of `Main`
- `proposition4`: `V_k=k^{n+2a}(1+kh)^{-2a}`, `d≤h²≤2d` for `d=1-|x|`, `(1+kh)²≃max(1,k²d)`, so `V_k≃min(kⁿd^{-a},k^{n+2a})`. On the sphere `h=0` (separate statement: for `d=0`, `a>0` Lean gives `kⁿ/0^a=0`).
- `theoremA`: `L=locKernel a φ` with `exists_isCutoff`; `V_k` is replaced by `K_k` with `exists_diag_bounds_ball`; (1) and (3) by symmetry.
- `lemmaB`: `isLocalized_ball`, `exists_lintegral_le` with `β=α`; `V^{α-1}≃K^{α-1}` for both signs of `1-α`; from `∫⁻` to `∫` (continuous bounded integrand).
