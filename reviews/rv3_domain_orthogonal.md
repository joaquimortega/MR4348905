# Referee report rv3: convex domains, orthogonal bases, examples

Scope: `Domain/{Geometry,Metric,Kernel,Carleson,Riemannian}`, `Ball/Universality`, `Fuglede/{Bessel,Orthogonal}`, `Orthogonal/{Sampling,Basis}`, `Examples/{Line,Sparse}`, the convex-domain part of `Defs.lean`, documents E, F, H, I.
Method: every written step redone by hand; numerics in `scratch/rv3/*.py`; proposed statements elaborated in `scratch/rv3/{Stmts,Frame}.lean`. The PDF was read as page images (pp. 836, 839, 840, 842, 844–848).

**Result: no blocker, no false statement found. Two major findings, both on interfaces between files. The three claims about the paper are correct.**

## Verdict per file

| File | Statements | Written proof |
|---|---|---|
| `Defs.lean` (convex domains) | correct, faithful | – |
| `Domain/Geometry` | correct; two unused `hn` (m1) | correct; facts needed by other files are not exported (M2) |
| `Domain/Metric` | correct | correct; needs M2 |
| `Domain/Kernel` | correct | correct |
| `Domain/Carleson` | correct, faithful | correct; one step to be made explicit (m3) |
| `Domain/Riemannian` | correct, faithful | correct; needs M2; one wrong library name (m4), one loose sentence (m5) |
| `Ball/Universality` | correct | the main step does not follow from the lemma it uses (M1); see also m6, m7 |
| `Fuglede/Bessel` | correct | correct (m8) |
| `Fuglede/Orthogonal` | correct, faithful | correct and complete |
| `Orthogonal/Sampling` | correct, faithful | correct (m9) |
| `Orthogonal/Basis` | correct; hypotheses stronger than necessary (m2) | correct, including the ultrafilter argument |
| `Examples/Line` | correct | correct |
| `Examples/Sparse` | correct | correct |

## Major

**M1. `tendsto_eval_zonalSum_one` (`Zonal/MehlerHeine`) is too weak for `tendsto_kernel_div`.** The lemma is for one sequence `t : ℕ → ℝ`, where the index is the degree. `tendsto_kernel_div` has a filter `l` on `ι` and degrees `κ i`, possibly with repetitions and with different points for the same degree; `Orthogonal/Basis` uses it with an ultrafilter. Document H says only "Mehler–Heine". The case `a > 0` needs it again, with degrees `κ i + 2j_i`. A literal implementer is stuck, or needs an extraction argument that is not written.
Fix: state the lemma for a filter (this elaborates):
```lean
theorem tendsto_eval_zonalSum_one (hα : -1 / 2 ≤ α) {ι : Type*} {l : Filter ι} {κ : ι → ℕ}
    (hκ : Tendsto κ l atTop) {t : ι → ℝ} {z : ℝ}
    (ht : Tendsto (fun i ↦ 2 * (κ i : ℝ) ^ 2 * (1 - t i)) l (𝓝 (z ^ 2))) :
    Tendsto (fun i ↦ (zonalSum α (fun _ ↦ 1) (κ i)).eval (t i) /
      (zonalSum α (fun _ ↦ 1) (κ i)).eval 1) l
      (𝓝 (besselStar (α + 1) z / besselStar (α + 1) 0))
```
The proof in document B does not change: Mathlib's `tendsto_tsum_of_dominated_convergence` is for an arbitrary filter. No other file uses the lemma.

**M2. `Domain/Geometry` does not export the facts that `Metric` and `Riemannian` use.** Documents E and F use outside `Geometry`: (i) the ball is `p = b - rν` with the same `b, ν` as the supporting half-space (volumes, upper bound); (ii) (E1) (upper bound for `gluedDist`); (iii) `|ν_x - ν_y| ≤ C|x - y|` (continuity of `fderiv d`). The public statements give `p` and `(b, ν)` separately, and (E1) and (iii) only appear inside proofs. The implementers of three files would prove them three times.
Fix: add to `Geometry` (this elaborates), and deduce `exists_isAdaptedBall` and `exists_mem_adaptedBall` from it:
```lean
theorem IsSmoothConvexDomain.exists_frame (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ (r C : ℝ) (b ν : Rn n → Rn n), 0 < r ∧ 0 < C ∧
      (∀ x ∈ Ω, ‖ν x‖ = 1 ∧ b x ∈ frontier Ω ∧ x = b x - bdDist Ω x • ν x ∧
        ball (b x - r • ν x) r ⊆ Ω ∧ ∀ y ∈ Ω, bdDist Ω y ≤ ⟪b x - y, ν x⟫) ∧
      (∀ x ∈ Ω, IsAdaptedBall Ω r C x (if bdDist Ω x < r then b x - r • ν x else x)) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, bdDist Ω x ≤ r / 2 → ‖ν x - ν y‖ ≤ C * dist x y) ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, bdDist Ω x < r / 4 → dist x y < r / 4 →
        √⟪b x - y, ν x⟫ ≤ √(bdDist Ω y) + C * dist x y
```
Add to document E why `p = b - rν` when `d(x) < r` (the ball `B(p,r)` of `exists_interior_ball` is only known to satisfy `d(x) ≤ r - |x-p|`): `B(p,r) ⊂ Ω` is in the half-space, so `⟨b-p,ν⟩ ≥ r`, and `|b-p| ≤ |b-x| + |x-p| ≤ r`; hence `b - p = rν`. If `d(x) ≥ r`, then `B(b-rν,r) ⊂ B(x,d(x)) ⊂ Ω`.

## Minor

- **m1. Unused hypotheses.** `isSmoothConvexDomain_ball` and `IsSmoothConvexDomain.bdDist_eq` do not need `hn`; for the second one `IsOpen Ω` is enough. Both are proved without `hn` in `scratch/rv3/Stmts.lean`. `IsSmoothConvexDomain.isAdmissible` should not need it either: the sibling's `isWeightedMeasure` has no `hn`. Remove `hn` from the three, or the linter of unused variables will complain after the freeze.
- **m2. `exists_mem_ball_of_isOrthogonalKernelBasis`.** `1 ≤ k` follows from `0 < A` and `4 * A ≤ k`: delete it. The proof uses only `x₀ ∈ closedBall 0 1`, not `‖x₀‖ ≤ 1/4`. Proposed: `∀ (k : ℕ) (Λ : Set (Rn n)), IsOrthogonalKernelBasis … → 4 * A ≤ k → ∀ x₀ ∈ closedBall (0 : Rn n) 1, ∃ b ∈ Λ, dist b x₀ < A / k` (elaborates).
- **m3. Theorem 6, sufficiency (document E).** The text does not say how the bound for `q(x)²` is obtained. The paper reproduces `p² ∈ P_{2k}` with `L_{2k}`: use `setIntegral_scaledKernel_mul` and `exists_abs_scaledKernel_le` with `2k`, `domainSize Ω (2k) ≤ 2^{n+1} domainSize Ω k` and `1 + 2kρ₀ ≥ 1 + kρ₀`. This is the argument of the paper and is shorter than Cauchy–Schwarz (document C). Write it.
- **m4. Wrong name (document F).** `image_norm_le_of_liminf_right_slope_norm_le_deriv_boundary` does not exist. Mathlib has `image_norm_le_of_liminf_right_slope_norm_lt_deriv_boundary` and `image_norm_le_of_norm_deriv_right_le_deriv_boundary`. In document I, `tendsto_measure_biInter` is `tendsto_measure_biInter_gt`.
- **m5. `isAnisotropicDist_gluedDist`, upper bound.** "otherwise `√d` is Lipschitz on the segment" is false when `d(x) ≥ r/4` and `y` is near `∂Ω`. What is needed is true: at a maximum point `m` of `u`, `d(m) ≥ d(x) ≥ r/4`, so `u(m) - max(u(0),u(1)) ≤ √d(m) - √d(x) ≤ |m-x|/√r ≤ C|x-y|`.
- **m6. `tendsto_kernel_div`, `a > 0`.** "Proof of `tendsto_diag_ball` with `x` replaced by `y_k`" also needs `β_{κ+2j}(μ_0,y)/β_κ(μ_0,y) → (1+2η)ⁿ` at moving points. It follows from the case `a = 0` with `x = y`, degrees `m_i = κ_i + 2j_i` and `m_i y_i → (1+2η)v` (so M1 is used again). Write this line. The estimate common to both proofs should be one public lemma in `Ball/Asymptotics`.
- **m7. `IsKernel.sq_sub_le`.** `IsKernel.symm` and `IsKernel.sq_le` ask for `IsL2Space V μ`, and only `IsL2Space V ν` is given. Say that it follows: `MemLp` by `μ ≤ ν`, and if `f = 0` `μ`-a.e. then `f(x) = ∫K(x,·)f dμ = 0`.
- **m8. `f'(r) ≠ 0` at a zero (`Bessel`).** The text uses that `J*_ν` is zero everywhere if it is zero on an interval; no analyticity of `besselStar` is stated. Simpler: Grönwall also holds backwards on `(0, r]`, so `F(r) = 0` gives `f = 0` on `(0,∞)`, and `continuous_besselStar` gives `J*_ν(0) = 0`, against `besselStar_zero_pos`. Also, `C` must be taken positive for `ν = 1/2`, where `q = 0`.
- **m9. Proposition 9.** Say `k₁ = 2`. In Proposition 10 take `ε ≤ 1` (the volume estimate is for radii `≤ π`) and the maximal separated set in `B(0,(M-A)/k)`, so that the balls are in `B(0,M/k)`.
- **m10. `exists_abs_scaledKernel_le`, `…sub_le`.** `C₀` has no sign and `γ` can be negative. Say: replace `C₀` by `max C₀ 1` (both distances are `≥ 0`); for `γ < 0` use the other comparison `σ_B ≤ C₀ρ₀`.

## Steps checked (no objection)

- **Definitions.** `{σ = 0} = ∂Ω` because the gradient is not zero there. `gluedMetric` is the pullback of the metric of the sphere: `|v|² + ⟨x-p,v⟩²/(r²-|x-p|²)` with `|x-p| = r-d`. The integrand in `gluedDist` is continuous on `[0,1]`, so there are no junk integrals; the set of lengths is not empty (segment).
- **Tangent balls.** `e(x) = d(x)`, `e ≤ d ≤ τ`, `τ - e ≤ 2|s|²/r`, (E1), the comparison of `σ_B` and `ρ₀` from `x` in the three cases, the estimate of the normals, the point `z = y - ην'`: correct, with constants that depend only on `r` and `diam Ω`. For `n = 1` there is no `s` and all remains true.
- **Volumes, `isLocalized`, cube, peak, Theorems 3, 5, 6, `exists_sum_le_succ`**: correct, also for `k < 2n`, `R/k > 1` and infinite measures `ν k`.
- **Bessel zeros and Theorem D**: the identities for `F`, the order of `R` and `D`, `z_j → z`, `2|z|² = |z|²`, the case `ν > 1/2`: correct. For `n = 1` the zeros are the multiples of `π`, so `2 ≤ n` is necessary in `finite_of_besselStar_eq_zero`.
- **Ultrafilter argument**: correct. The limits of the `N` sequences are different because the kernel quotient is 0 and would tend to 1. Points outside the ball do no harm: `κ_j x_j` is bounded, so `x_j` is in the ball eventually.
- **Quadrature**: `f = (1-k²|y-x₀|²/A²)g·g` has both factors in `P_k`, and the signs are right for points `b` anywhere in `ℝⁿ`.
- **Examples**: the Schur argument, `φ²` as a cut-off, the constant `c'` independent of `U`: correct.

Numerical tests:

| Test | Result |
|---|---|
| ellipse 2:1, `r = 0.4`, 39147 pairs: `σ_B/ρ₀` from the axis | between 1.22 and 3.32 |
| same, constant of `exists_cube` | 1.00 |
| `z` of `exists_mem_adaptedBall`, 24485 close pairs (2839 with each point outside the ball of the other) | never fails; ratio of distances ≤ 5.9 |
| normals, sup of `‖ν-ν'‖ / dist x y` | 2.5 (bound in the text: `4/r = 10`) |
| volume divided by `rⁿ(√d+r)`, `n = 2` | between 0.52 and 3.84 |
| sup of `abs(sin(r'-r)) r²/(r'-r)` over zeros, `ν = 0,…,5` | at most `abs(ν²-1/4)/2`; positive infimum for `ν ≠ 1/2` |
| Fourier transform of the ball, `n = 1,2,3` | agrees to 12 digits or more |
| kernel quotient at `k = 300`, five pairs `(n,a)` | within 4% of the Bessel limit, error decreasing in `k` |

## Claims about the paper (NOTEBOOK), checked in the PDF

- **(a) Theorem 5: confirmed.** Page 839: "Suppose that there is another point λ′ ∈ Λ_k ∩ 𝔹 such that ρ(λ,λ′) < 1/k", with 𝔹 the tangent ball of `λ`. Points outside 𝔹 are not treated, and exchanging `λ` and `λ′` does not help. Example (ellipse 2:1, `r = 0.4`): two points at depth `10⁻³(0.01/k)²` with `kρ₀ = 0.01` are each outside the ball of the other, for `k = 10, 100, 1000`. The gap only concerns points at distance `O(k⁻²)` from `∂Ω`. The theorem is true; `exists_mem_adaptedBall` repairs the proof.
- **The sentence on equivalent distances (document E): confirmed.** Page 839 says that the distance in 𝔹 is equivalent to that in `Ω`. This is false for two points off the axis: in the ellipse the quotient is 2.2, 15.6, 155 at depths `10⁻²`, `10⁻⁴`, `10⁻⁶` in the ball. It holds from points of the axis, which is what the proof uses.
- **(b) Theorem 6, necessity: confirmed.** Page 840 takes `Q = ∏ L_k^{1/2}(x_i,y_i)` "of degree at most kn" and tests (3.2), which is for `P_k`. By Theorem A (1) each factor has degree `2k`, so the degree is `2kn`. NOTEBOOK should give both facts: the printed degree `kn` is also wrong. In Theorem 7 the paper uses `μ_{2k}` in (3.5), so there the degree is right (it gives the even indices). Repair with `⌊k/(2n)⌋`: correct.
- **(c) Theorem 2: confirmed.** Theorem 2 does not restrict the points, and page 832 defines the kernels for all `x ∈ ℝⁿ`. The proof (p. 848) uses the separation in `ρ`, defined only in the ball, and Proposition 10, which rests on Proposition 9 with `Λ_k ⊂ 𝔹` (p. 845). The case is not empty in dimension 1: for Lebesgue measure on `[-1,1]` and `k = 6` there is an orthogonal basis of reproducing kernels with a node at `1.05` (Gram matrix diagonal up to `3·10⁻¹⁵`). The quadrature argument covers all points.
- **Remark after Theorem 8 (document I): confirmed.** Page 844 says "any open set" for Theorems 1, C and 8. It is false for interpolation, by `exists_isOpen_lt_limsup`, and right for sampling.

## Where a literal implementer would be stuck
1. `Universality`: M1, then m6.
2. `Metric` and `Riemannian`: M2.
3. `Riemannian`: m4, m5.
4. `Universality`, first lemma: m7. `Bessel`: m8.
