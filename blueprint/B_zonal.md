# B. `Zonal/{Basic, Localized, MehlerHeine}`
One-variable part of Theorem A (Petrushev–Xu) and of the limit of Kroó and Lubinsky. `α≥-1/2`, `λ=α+1/2≥0`, `h_j=∫R_j²`, `M=` total mass, `m_j=M/h_j`. Numerical checks of all the identities: `scratch/numz.py`.

## `Basic`
- `eval_one_zonal`: `P_j(1)=(α+1)_j/j!>0` (`Polynomial.eval_one_jacobi`).
- `zonal_recurrence`: TauCeti `Jacobi/Recurrence` for `α=β`, divided by `P_j(1)`: `(2j+2α+1)XR_j=(j+2α+1)R_{j+1}+jR_{j-1}`.
- `derivative_zonal`: `derivative_jacobi`: `P_{j+1}^{(α,α)}'=(j+2α+2)/2·P_j^{(α+1,α+1)}` and the values at 1.
- `abs_eval_zonal_le_one`: ODE `(1-t²)f''-(2α+2)tf'+j(j+2α+1)f=0`. For `j≥1`, `N=j(j+2α+1)>0`, `E=f²+(1-t²)f'²/N`, `E'=(4α+2)t f'²/N`, which has the sign of `t`. So `E` is monotone on `[0,1]` and antitone on `[-1,0]`; `f(t)²≤E(t)≤E(±1)=1`.
- `zonalDim_one`: `h_1=∫X R_1`; integrate the recurrence for `j=0`: `(2α+3)h_1=M`.
- `zonalDim_succ`: `I=∫XR_{j+1}R_{j+2}`; by the recurrence `(2j+2α+3)I=(j+2α+2)h_{j+2}`, `(2j+2α+5)I=(j+2)h_{j+1}`. (Or from `jacobiNormSq`.)
- `exists_zonalDim_bounds`: `w_j=m_j/(j+α+1/2)` satisfies `w_{j+1}/w_j=(j+2α+1)/(j+1)` for `j≥1`. `α=-1/2`: `m_j=2`, `j≥1`. `α>-1/2`: with `s=2α+1>0`, `w_j=c·s(s+1)…(s+j-1)/j!`, and `Real.GammaSeq s j=j^s j!/(s…(s+j))→Γ(s)>0`; a positive sequence with positive limit has positive bounds (`j=0` apart: `GammaSeq s 0=0`).
- `derivative_zonalSum`: termwise, with `m^α_{j+1}(j+1)(j+2α+2)/(2α+2)=(2α+3)m_j^{α+1}` (induction on `j` with `zonalDim_succ`; base cases `j=0,1`).
- `integral_zonalSum_mul`: `q=Σ_{j≤k}c_jR_j` (`R_j` has degree exactly `j`), `∫S q=Σ_{j≤k}m_jc_jh_j=MΣc_j=Mq(1)`. `integral_zonalSum_sq`: orthogonality.

## `Localized`
- `one_sub_X_mul_zonalSum`: the coefficient of `R_j` in `X·Σb_jm_jR_j` is `b_{j-1}m_{j-1}(j+2α)/(2j+2α-1)+b_{j+1}m_{j+1}(j+1)/(2j+2α+3)`, which is `m_j(j b_{j-1}+(j+2α+1)b_{j+1})/(2j+2α+1)` for `j≥2` by `zonalDim_succ`; `j=0` and `j=1` apart (`XR_0=R_1`, `m_0=1`, `m_1=2α+3`; for `α=-1/2`, `j=1` the first coefficient is `0/0`).
- `exists_isCutoff`: `φ(t)=Real.smoothTransition (2-t)`.
- **Localization.** For `j≥1`, with `Δb_j=b_{j+1}-b_j`: `zonalDiff b j=-½Δ²b_{j-1}-(λ/2)(Δb_j+Δb_{j-1})/(j+λ)`.
  Say that a family `b=(b^k)_k` is a *symbol of order* `s` if there is `c` and for every `l` a constant `C_l` such that for **all** `k≥1`: `|Δ^lb^k_j|≤C_lk^{-s-l}` for all `j`; `Δb^k_j=0` for `j+c≤k`; `b^k_j=0` for `j≥2k+c`. If `s≥1`, also `b^k_j=0` for `j+c≤k`. (No common threshold `k₀` for all `l`: in (c) the threshold depends on `l`. For `k≤K(l)` the estimate is trivial: `|Δ^lb|≤2^l sup|b|`, `k^{-s-l}≥K^{-s-l}`. This also covers the shift `j↦j-1` at `j=0`, where the value is set to 0, and `W_0` for `λ=0`.)
  (a) `b^k_j=φ((j+i)/k)` is a symbol of order 0: `|Δ_h^lf|≤h^l sup|f^{(l)}|` by induction on `l` (mean value theorem applied to `Δ_h^lf`, whose derivative is `Δ_h^lf'`), `φ^{(l)}` is bounded for `l≥1` (support in `[1,2]`).
  (b) `Δb`, and shifts `j↦j±1`: orders `s+1`, `s`.
  (c) If `g` is of order `s` and zero for `j+c≤k`, then `W^{(r)}g`, `W^{(r)}_j=1/((j+λ)…(j+r+λ))`, satisfies `|Δ^l(W^{(r)}g)|≤Ck^{-s-l-r-1}`: induction on `l`, for all `r` and `g`, with `Δ(Wg)_j=W_jΔg_j+ΔW_jg_{j+1}`, `ΔW^{(r)}=-(r+1)W^{(r+1)}` (`c` grows by one at each step), and `j≥k/2` on the support for `k≥K(l)`.
  So `zonalDiff` maps symbols of order `s` to symbols of order `s+2` (the value at `j=0` is 0 for `k>c`).
  Then `(1-t)^m S[b]=S[D^mb]`, `|S[D^mb](t)|≤Σ_{j≤2k+c}|D^mb_j|m_j≤Ck^{-2m}k^{2α+2}` (`2α+1≥0`). With `m=0`: `(1+x)^m≤2^m(1+x^m)`, `x=k²(1-t)`.
- Derivative: `derivative_zonalSum` and the theorem for `α+1`, `i=1`, `N=2k-1`.
- Lower estimate: `S(1)=Σφ(j/k)m_j≥Σ_{j≤k}m_j≥ck^{2α+2}`; `|S(1)-S(t)|≤(1-t)Ck^{2α+4}≤Cδk^{2α+2}`.
The proof of Petrushev and Xu uses the pointwise asymptotics of Jacobi polynomials (Brown–Dai, Dai–Xu); this one, by difference operators, gives the same estimates.

## `MehlerHeine`
- `|S_k|≤S_k(1)`: `|R_j|≤1`, `m_j>0`.
- `(1-t)S_k`: `zonalDiff` of the characteristic function of `[0,k]` is `(k+2λ)/(2(k+λ))` at `k`, `-(k+1)/(2(k+1+λ))` at `k+1`, zero elsewhere (`k≥1`). So `(1-t)|S_k|≤m_k+m_{k+1}≤Ck^{2λ}`, `S_k(1)≥ck^{2λ+1}`.
- `eval_one_zonalSum_one`: induction with `zonalDim_succ` (`m_j=C(n+j,n)-C(n+j-2,n)`).
- `S_k=c_kP_k^{(α+1,α)}`: both satisfy `(1-X)S=aR_k+bR_{k+1}`: contiguous relation in TauCeti `Jacobi/Recurrence`. By `eval_one_add_two_mul_jacobi` (`P(1+2u)=Σ_ijacobiCoeff·u^i(1+u)^{k-i}`), with `u=-s`:
  `S_k(1-2s)/S_k(1)=Σ_{i≤k}[k!/(k-i)!]·(α+k-i+1)_i/((α+2)_ii!)·(-s)^i(1-s)^{k-i}`.
- Limit (along a filter `l`, degree `k=κ_i→∞`): `s_k=(1-t_k)/2`, `k²s_k→z²/4`; the term `i` tends to `(-1)^i(z²/4)^i/((α+2)_ii!)` (`(1-s_k)^{k-i}→1`) and is bounded by `e^{sup k|s_k|}B^i/i!`, `B=sup k(k+|α|+1)|s_k|`: `tendsto_tsum_of_dominated_convergence`. The sum is `J*_{α+1}(z)/J*_{α+1}(0)`.
- `besselStar`: Mathlib `Complex.besselJ`, `Complex.regularizedHGFun`, TauCeti `Bessel/J/Basic` (`hasSum_besselJ`, `besselJ_eq_cpow_mul_besselJEntire`).
