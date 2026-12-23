# A. `Hilbert/{Kernel, Transport, PolySpace, Density}`
Paper: Section 1 (definitions, moment problem, (1.1)–(1.3)), proof of Theorem 1 (Hilbert space part), Theorem C, reference [2].
`Kernel.lean`, `Transport.lean` are copied, with proofs, from MR3805019 (`RealSampling/Hilbert/`). Do not change them except for new lemmas.

## `PolySpace`
Copy the proofs from `/data/lean/papers-lean/MR3805019/RealSampling/Algebra/PolySpace.lean` and `Convex/Domain.lean` (`dimPoly_univ`), there for polynomials on a set `M`; here `M=ℝⁿ`.
- `mem_polySpace_iff`: `restrictTotalDegree`, `mem_map`. Finite dimension: image of a finite-dimensional space (TauCeti `RingTheory.MvPolynomial.Finrank`).
- `comp_affine_mem_polySpace`: `p(Lx+c)` is `MvPolynomial.bind₁` with polynomials of degree ≤1 (`TauCeti.Algebra.MvPolynomial.Degrees`), or by induction on monomials with `mul_mem_polySpace`. `polynomial_comp_mem_polySpace`: sum of powers `f^i∈P_{di}`, `i≤k`.
- `dimPoly_eq`: `polyFun n` is injective (`MvPolynomial.funext`, ℝ infinite), `TauCeti.finrank_restrictTotalDegree`. `exists_dimPoly_bounds`: `(k/n)ⁿ≤C(k+n,n)`, more precisely `kⁿ/n!≤C(k+n,n)≤(k+n)ⁿ/n!≤((n+1)k)ⁿ/n!`.
- `dimPoly_succ_sub`: `C(j+1+n,n)-C(j+n,n)=C(j+n,n-1)=n/(j+1+n)·C(j+1+n,n)` (`n=0`: both sides 0).
- `tendsto_dimPoly_div`: `C(m+n,n)=∏_{i=1}^n(m+i)/i`; each factor `(j_k+i)/(k+i)→c`.
- `IsAdmissible.isL2Space`: see `IsL2Space` in `Kernel.lean`; functions of `P_k` are continuous, bounded on the compact `S`, `μ(Sᶜ)=0`, `μ` finite; injectivity is `eq_zero`.
- `isAdmissible_of_absolutelyContinuous`: if `p=0` μ-a.e. then `p=0` a.e. on `U` for Lebesgue measure, hence on `U` by continuity, hence `p=0` (polynomial zero on a nonempty open set: `MvPolynomial.funext_set` or analytic continuation; the sibling has this lemma).
- `exists_isPolyKernel`: existence and uniqueness from `Kernel.lean`. `diag_pos`: `K(x,x)=∫K(x,·)²≥0`; if zero then `K(x,·)=0` and `1=∫K(x,·)·1=0`. `diag_mono`: `IsKernel.diag_le_mul` with `C=1`, `P_j⊂P_k`.

## `Density`
Adapt the files `OffDiagonal.lean`, `Interpolation.lean`, `Sampling.lean` of the sibling: there `M` is a set with a weight `φ`, here `M=ℝⁿ`, `φ=0`, `μ` admissible. The sibling's document is `/data/lean/papers-lean/MR3805019/blueprint/M03_OffDiagonal.md`, `M04`, `M05`.

**`exists_integral_dist_sq_mul_sq_le`** ([2, Theorem 17], used in the paper on p. 843). For each coordinate `i`: `T_iF(x)=∫(x_i-y_i)K_k(x,y)…`; the Hilbert–Schmidt norm: `∬(x_i-y_i)²K_k(x,y)²=2(∬ x_i² K² -∬x_iy_iK²)=2(Σ_j‖x_ie_j‖²-Σ_{j,l}⟨x_ie_j,e_l⟩²)=2Σ_j dist(x_ie_j,P_k)²`. Choose the orthonormal basis `e_j` adapted to `P_{k-1}⊂P_k`: `x_ie_j∈P_k` if `e_j∈P_{k-1}`, so only `dim P_k-dim P_{k-1}≤n dim P_k/k` terms are left, each at most `sup_S|x_i|²`.

**`exists_interpolant`, `isRieszFischer_of_interpolant`** (moment problem, p. 832). Let `v_a=κ_{k,a}`, so that `⟨p,v_a⟩=p(a)/√K(a,a)`. If `C⁻¹Σc²≤‖Σc_av_a‖²` there is a dual basis `g_a∈span` with `⟨v_b,g_a⟩=δ`; `p=Σv_ag_a=Σ_ad_av_a`, `‖p‖²=Σ_ad_a⟨v_a,p⟩=Σd_av_a≤|d||v|≤√C‖p‖|v|`, so `‖p‖²≤C|v|²`. Conversely for `c` take `p` with `⟨p,v_a⟩=c_a`: `Σc²=⟨p,Σc_av_a⟩≤‖p‖‖Σc_av_a‖≤√C|c|‖Σc_av_a‖`.

**`bessel_iff`**: the operator `c↦Σc_av_a` and its adjoint `p↦(⟨p,v_a⟩)_a` have the same norm (two applications of Cauchy–Schwarz; if `f` is `Σc_av_a`, `‖f‖²=Σc_a⟨f,v_a⟩≤|c|√C‖f‖`).

**`IsInterpolating.limsupLE`** (proof of Theorem 1). `F_k=span{κ_{k,a}}⊂P_k`, `g_a` dual basis in `F_k`, `𝒦_k(x,y)=Σ_aκ_a(x)g_a(y)` is the kernel of `F_k`, `0≤𝒦_k(x,x)≤K_k(x,x)`. The transport plan `ρ_k=(dim P_k)⁻¹Σ_aδ_a(y)κ_a(x)g_a(x)dμ(x)` has marginals `σ_k` and `(dim P_k)⁻¹𝒦_k(x,x)dμ`. For `f` Lipschitz the difference of the integrals is at most `L(dim P_k)⁻¹Σ_a∫|x-a||κ_a||g_a|≤L((dim P_k)⁻¹Σ_a∫|x-a|²K_k(a,x)²/K_k(a,a)dμ(x))^{1/2}·√C`. The functions `y↦(x_i-y_i)K_k(y,x)` belong to `P_{k+1}` as functions of `y`: the hypothesis `hB` (the Bessel inequality in degree `k+1`, Plancherel–Pólya in the paper) bounds the sum by `C(dim P_k)⁻¹∬|x-y|²K_k(x,y)²≤C/k`. Then `limsupLE_of_abs_le`. This is the argument of the paper (`limsupLE_of_bessel`); `limsupLE_of_abs_le` is in the sibling's `Interpolation.lean` (copy it). It is for bounded Lipschitz `f`; as `BergmanConvergence` tests compact support, use `fη`, `η=1` on the support of `μ`. NOTEBOOK: the paper writes the denominator `K_k(x,x)` instead of `K_k(λ,λ)`.

**`IsInterpolating.limsupLE`** (simplification, sibling `IsInterpolating.exists_abs_le`). `κ_a=α_a+β_a`, `α_a=K_{k-1}(a,·)/√K_k(a,a)`. `(a_i-x_i)K_{k-1}(a,x)` has degree `≤k` in `a`: the Bessel inequality in degree `k` is enough for `α_a`; `Σ_a‖β_a‖²≤C(dim P_k-dim P_{k-1})≤C'dim P_k/k`, and for `β_a` use `|f(a)-f(x)|≤2sup|f|`. NOTEBOOK: the step that the paper calls "problematic" can be avoided.
**`IsSampling.liminfGE`**: [2, Theorem 1], sibling `Sampling.lean` and its document `M04_Sampling.md`. There is no Bessel inequality in degree `k+1`, so one uses `P_k` with the points of `Λ_{k+1}`, `v_a=K_k(a,·)/√K_{k+1}(a,a)`, the dual frame in `P_k`, and at the end a shift of the index.
**`card_le`**: Riesz–Fischer implies linear independence in `P_k`.
