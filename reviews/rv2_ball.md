# Referee report rv2: one-variable part, ball, localized spaces
Scope: `Defs.lean` (ball part), `Zonal/*`, `Ball/{Average,Distance,Kernel,Volume,Carleson}`, `Localized/Basic`, documents B, C, D, and `proposition4`, `proposition4_sphere`, `theoremA`, `lemmaB`, `theorem7` of `Main.lean`. Paper checked on the page images (pp. 835–842).

## Verdicts
| File | Statements | Written proof |
|---|---|---|
| `Defs` (ball part) | correct, faithful | – |
| `Zonal/Basic` | correct; one unused hypothesis (F1) | complete; small edge cases (F5) |
| `Zonal/Localized` | correct | correct idea; the definition of "symbol" must be repaired (F2) |
| `Zonal/MehlerHeine` | correct; two unused hypotheses (F1) | one library theorem is misquoted (F3) |
| `Ball/Average` | correct; two unused hypotheses (F1) | correct; F6 |
| `Ball/Distance` | correct | complete up to F9 |
| `Ball/Kernel` | correct; three unused hypotheses (F1) | correct |
| `Ball/Volume` | correct | correct; F8 |
| `Ball/Carleson` | correct | correct; not the paper's argument for sufficiency (F4) |
| `Localized/Basic` | correct | correct |
| `Main`: the five theorems | correct, faithful | derivation not written (F7) |

No blocker. No false statement found. Major: F1, F2, F3 (all with a short fix).

## Findings
**F1 (major, before freezing): unused hypotheses.** `GUIDE_impl.md` tells the implementer to stop on them.
- `zonal_zero`: drop `hα` (`jacobi_zero`). Compiled.
- `ae_mem_latMeasure`: drop `ha` (`ae_mem_Ioo_jacobiMeasure` has no hypothesis). Compiled.
- `ae_mem_ball_ballMeasure`: drop `hn` (`Measure.addHaar_sphere_of_ne_zero`). Compiled.
- `hasSum_besselStar`, `continuous_besselStar`: drop `hν` (`hasSum_besselJEntire`, `analyticOnNhd_regularizedHGFun_zero` hold for all orders). Compiled.
- `integral_locKernel_mul`, `diag_le_locKernel_le_diag`, `diag_le_integral_locKernel_sq_le_diag`: drop `hk`. The proofs use only `φ(j/k)=1` for `j≤k`, true for `k=0` as `j/0=0` (this lemma compiled), and `0≤φ≤1`. Checked by hand, theorems not compiled.
The compiled proofs are in `scratch/rv2/hyp.lean`.

**F2 (major, proof): `exists_abs_eval_zonalSum_le`, definition of a symbol.** The definition asks for one `k₀` for all `l`. In step (c), the induction on `l` replaces `g` by `Δg` and by a shift, so `c` grows by one each time; the condition `k≥2c+2` that gives `j≥k/2` on the support then depends on `l`. As written, the induction does not give the stated conclusion. *Fix:* drop `k₀`, and require for every `l` a `C_l` with `|Δ^l b^k_j|≤C_l k^{-s-l}` for **all** `k≥1`, and the vanishing conditions with `c` (empty for `k<c`). For `k≤K(l)` the estimate follows from `|Δ^l b|≤2^l sup|b|` and `k^{-l}≥K^{-l}`; for `k>K(l)` the written argument holds. The same remark settles two points not mentioned:
  - the shift `j↦j-1` at `j=0` (set the value 0 there; `Δ^l` near 0 sees the edge only if `k≤l+c`);
  - `W_0` when `λ=0` (`1/0`), harmless because `g` is zero there for large `k`, and for small `k` it is a bounded number of terms.
The separate case `k<k₀` at the end is then not needed.

**F3 (major, proof): `tendsto_eval_zonalSum_one`.** `Polynomial.eval_one_add_two_mul_jacobi` does not give the hypergeometric sum. It gives `P(1+2u)=Σ_i jacobiCoeff·u^i(1+u)^{k-i}`. The hypergeometric form is behind `Jacobi/PolynomialCase.lean`, which is not compiled in the store. *Fix:* use the library form directly. With `u=-s`,
`S_k(1-2s)/S_k(1)=Σ_{i≤k} [k!/(k-i)!]·(α+k-i+1)_i/((α+2)_i i!)·(-s)^i(1-s)^{k-i}`.
The term `i` tends to the same limit, since `(1-s_k)^{k-i}→1` when `k²s_k` converges. It is bounded by `e^{sup k|s_k|}·B^i/i!`, `B=sup k(k+|α|+1)|s_k|`. (Alternative: Taylor expansion at 1 with `iterate_derivative_jacobi`.) Both forms agree with `S_k` numerically to 1e-15.

**F4 (minor, rule of the guide): Theorem 7, sufficiency.** The paper reproduces `p²∈P_{2k}` with `L_{2k}` (p. 841): `p(x)²≤M_a⁻¹∫|L_{2k}(x,y)|p(y)²dμ_a`. The document uses `L_k` and Cauchy–Schwarz, without a reason. Both are correct. *Fix:* use the argument of the paper; it is shorter (no first factor, no Lemma B with `β=0`), and `V_{2k}≤2^{n+2a}V_k`, `(1+2kρ)^{-γ}≤(1+kρ)^{-γ}`. The same change applies to `exists_sum_le_succ_ball` and probably to document E.

**F5 (minor): edge cases in B.**
- `one_sub_X_mul_zonalSum`: the case `j=1` must also be separate: the coefficient `(j+2α)/(2j+2α-1)` is `0/0` for `α=-1/2`, and `zonalDim_succ` starts at `m_2/m_1`. Use `X·R_0=R_1`, `m_0=1`, `m_1=2α+3`.
- `derivative_zonalSum`: the induction has two base cases, `j=0` and `j=1`, for the same reason.
- `exists_zonalDim_bounds`: `GammaSeq s 0=0`; treat `j=0` apart.
- `exists_isCutoff` has no proof in the document: `φ(t)=Real.smoothTransition (2-t)`.

**F6 (minor): `exists_integral_mul_zonalKer`, `a=0`.** The limit uses `|Q_a|≤max|q|` on `[-1,1]`, which the statement does not contain. Say that the case `a>0` is proved first as a private lemma with this bound (from the formula for `Q₀`, normalized).

**F7 (minor): the theorems of `Main` have no written derivation.** Add to C:
- `proposition4`: `V_k=k^{n+2a}(1+kh)^{-2a}`, `d≤h²≤2d` with `d=1-|x|`, and `(1+kh)²≃max(1,k²d)`, so `V_k≃min(kⁿd^{-a},k^{n+2a})`. On the sphere `h=0`. The split into two theorems is right: with `d=0` Lean gives `kⁿ/0^a=0` for `a>0`.
- `theoremA`: `L=locKernel a φ`; replace `V_k` by `K_k` with `exists_diag_bounds_ball`; (1) and (3) by symmetry.
- `lemmaB`: `isLocalized_ball`, `exists_lintegral_le` with `β=α`, `V^{α-1}≃1/K^{1-α}` for both signs of `1-α`, and passage from `∫⁻` to `∫`.

**F8 (minor): `isLocalized_ball`, `exists_le_measure`.** For large `ε` the radius `ε/k` can exceed `π`, outside (3.8). Use `min(ε,1)/k`.

**F9 (minor): `ballDist_le_mul_dist`** has no proof in C. `|h(x)-h(y)|≤2|x-y|/(2√(1-r²))` for `0≤r<1`, then `chord_bounds`; for `r<0` the balls are empty.

**F10 (minor): remarks on the paper.**
- C says that the paper "says that [Proposition 4] can be deduced from Theorem A". It does not: it cites [15, Prop 4.5 and 5.6], the Cauchy–Schwarz inequality and the extremal characterization (p. 835). Correct the sentence.
- Add a NOTEBOOK entry: in Theorem A the paper defines `L_k=Σâ(j/k)P_j` with the projections for `μ_a`, but (2.3) has the factor `1/μ_a(𝔹)`; both hold only if `P_j` is taken for the normalized measure. The docstring of `locKernel` does this correctly.
- The existing NOTEBOOK entry on Theorem 7 ("the necessity follows", p. 842) is right: what precedes is the necessity, what is omitted is the sufficiency.

## What was checked
**By hand**, every step of B, C, D: recurrence and its two integrals, `m_{j+2}/m_{j+1}`, Gamma sequence, `E'=(4α+2)t f'²/N`, formula of `zonalDiff` in `λ`, `ΔW^{(r)}=-(r+1)W^{(r+1)}`; lift, exponents `2a-1` and `a-1+n/2`, parity and `Q₀(1)`; limit `a→0`; `(1+kh)(1+kh')≤2(1+k²hh')(1+kρ)`; `t_x-t_y` and `1+k²(1-ξ)≥(z-1/√2)²`; the polynomial `p=T_{G²}` and `k<4`; the two halves of (3.8) (no circularity: they use only `Kernel`); shells, covering, Tonelli without assumptions on `ν`; `k=1` in Theorem 7; separation; degree `k+1`. The cases `a=0`, `α=-1/2`, `n=1`, and points on the sphere are covered, up to F5.

**Numerically** (`scratch/rv2/t1.py`, `t2.py`, `t3.py`; random points include the sphere and pairs at distance about `1/k`):
| Test | Range | Result |
|---|---|---|
| multiplication by `1-t`, derivative formula | `α=-1/2,…,1.3` | multiplication: error ≤1e-14; derivative: ≤3e-7 (finite differences) |
| localization, `m≤3`, shifts `0,1,3`; `sup|D^m b|k^{2m}` | `k=1..64` | bounded in `k` |
| reproducing property of `K_k` and `L_k` | `n=1,2`, `a=0,.25,.5,1.7`, `|x|=0,.3,.99,1`, `k=5` | error ≤3e-13 |
| (2.4), (2.5) with `γ=3`; Proposition 4 | same `n,a`, `k=1..32` | ratios bounded, settling as `k` grows |
| slow variation and the two pointwise inequalities of (2.5) | same | no violation |
| `sup_y p(y)/p(x)`, `p(x)` against `j^{2(n+2a)}(1+jh)^{-2a}` | `j=1..16`, `a=0,.25,1.7` | sup ≤1.95; ratios bounded |
| (3.8) | `n=1,2,3`, `r=1e-3..π` | ratios bounded above and below |
| Lemma B, exponents `.3,1,2` | `n=1,2,3`, `k=1..256` | bounded |

Not checked by computer: the theorems themselves in Lean (all are `sorry`), the limit `a→0`, and dimension `n≥3` for the kernels.
