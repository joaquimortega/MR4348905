# Notebook: corrections, clarifications and simplifications

Paper: J. Antezana, J. Marzo, J. Ortega-Cerdà, *Necessary conditions for interpolation by multivariate polynomials*, Comput. Methods Funct. Theory 21 (2021) 831–849.
Page numbers are those of the journal. The theorems of the paper are correct. The proof of Theorem 5 has a gap, which is repaired; the Remark after Theorem 8 is not correct for interpolating sequences and arbitrary open sets; the proof of Theorem 2 assumes that the points of the basis are in the ball.

## Corrections

**1. Proof of Theorem 5 (p. 839).** For `λ` near `∂Ω`, `𝔹` is the ball tangent to `∂Ω` at the point nearest to `λ`. (a) The anisotropic distances of `𝔹` and `Ω` are not equivalent in all of `𝔹`: near a point of `∂𝔹` inside `Ω` they are very different. They are equivalent from the point `λ`, which is on the axis; this is what the proof needs. (b) The proof takes `λ' ∈ Λ_k ∩ 𝔹`, but a point `λ'` with `ρ(λ,λ') < 1/k` may be outside `𝔹`: if `λ, λ'` are at distance much smaller than `1/k²` from `∂Ω` and `|λ-λ'| ≃ 1/k`, then `λ'` can be between `𝔹` and `∂Ω` (`n ≥ 2`). In an ellipse one finds pairs with `kρ(λ,λ')` as small as we want such that each point is outside the ball of the other.
Repair: there is a point `z` in the balls of `λ` and of `λ'` with `ρ(λ,z) + ρ(z,λ') ≲ ρ(λ,λ')` (`λ'` moved inwards along its normal), and the argument of the paper is applied to the pairs `λ, z` and `z, λ'`. Formalized: `IsSmoothConvexDomain.exists_mem_adaptedBall`, `theorem5`.

**2. Remark after Theorem 8 (p. 844): "any open set".** For sampling sequences the inequality is true for all open sets. For interpolating sequences it is true for sets whose boundary has measure zero, in particular for the balls of the anisotropic distance, but not for all open sets: a sequence with separation `A/k`, `A` large, is interpolating and has `≃ kⁿ` points, and the union `U` of very small balls centred at all the points of all the `Λ_k` is open, contains all the points, and has equilibrium measure as small as we want. Formalized: `exists_isOpen_lt_limsup`, `theorem8_distBall`.

**3. Proof of Theorem 2 (pp. 847–848).** Propositions 9 and 10 are used, which assume `Λ_k ⊂ 𝔹`; but in the statement the points of the basis can be anywhere in `ℝⁿ`, and the kernels `K_k(λ,·)` are defined for all of them. In dimension 1 there are orthogonal bases with points outside `𝔹` (for Lebesgue measure in `[-1,1]` and `k = 6` there is one with a point at `1.05`). The theorem is true for all points: an orthogonal basis of reproducing kernels gives the quadrature formula `∫pq dμ_a = Σ p(λ)q(λ)/K_k(λ,λ)` in `P_k`, and with `q = L_j(x₀,·)`, `p = (1 - k²|y-x₀|²/A²)q` one sees that there are points of `Λ_k` in `𝔹(x₀,A/k)`. The separation of the points near the centre follows from the limit of Kroó and Lubinsky, since `J*_{n/2}(0) ≠ 0`. Formalized: `theorem2`, `exists_mem_ball_of_isOrthogonalKernelBasis`. Propositions 9 and 10 are formalized as in the paper.

**4. Proof of Theorem 6, necessity (p. 840).** `L_k^{1/2}` has degree `2k`, so `Q_k^x` has degree `2kn`, not `kn` as printed, and the Carleson condition is assumed for polynomials of degree `k`. One takes `L_j^{1/2}` with `j = [k/(2n)]`. By property (6) the lower estimate holds in `B(x,ε/k)`, not in `B(x,1/k)`; the balls of radius `1/k` are covered by a bounded number of balls of radius `ε/k`. Formalized: `IsSmoothConvexDomain.exists_peak`, `theorem6`.

**5. Proof of Theorem 7 (p. 842).** (3.5) uses the measures `μ_{2k}`, so it gives (3.4) only for even degrees; with `L_j^a`, `j = [k/2]`, one has all degrees `k ≥ 2`. In the last sentence "the necessity follows" must be "the sufficiency follows". Formalized: `theorem7`.

**6. Proof of Theorem 1 (p. 843), last display.** The denominator must be `K_k(λ,λ)`, not `K_k(x,x)`, and the right side needs a constant.

**7. Normalization of the kernels (pp. 837–838, 842, 846).** (2.3) has the factor `1/μ_a(𝔹)`. So `P_j` must be the kernels for the normalized measure `μ_a/μ_a(𝔹)`, `K_k = μ_a(𝔹)⁻¹ Σ_{j≤k} P_j`, `β_k ≤ μ_a(𝔹)⁻¹ L_k^a(x,x) ≤ β_{2k}` and `β_k ≤ μ_a(𝔹)⁻² ‖L_k^a(x,·)‖² ≤ β_{2k}`. Formalized: `theoremA`, `diag_le_locKernel_le_diag`, `diag_le_integral_locKernel_sq_le_diag`.

**8. Proof of Proposition 10 (p. 847).** The factor `1/2` in `N V(𝔹(0,A/k)) > ½ V(𝔹(0,M/k))` is not possible in all dimensions: for large `M/A` the quotient is at most the density of the best packing by equal balls, which is `π⁴/384 = 0.25…` for `n = 8` (Viazovska). A constant that depends on `n` is enough (`2^{-n}`-type, from a maximal separated set). Formalized: `IsSampling.exists_ncard_bounds`.

**9. The degree `k = 0` and the boundary.** (3.3) and (3.4) have no meaning for `k = 0`: `k ≥ 1`. In (2.2), for `|x| = 1`, the minimum has to be read as `k^{n+2a}`. Formalized: `proposition4`, `proposition4_sphere`.

**10. Misprints.** p. 833, moment problem: the last member of `‖p‖² ≤ CΣ|v_λ|² = Σ|p(λ)|²/β_k(λ)` needs the constant `C`. p. 837: `supp â ⊂ [0,2]` and `â = 1` on `[0,1]` contradict the continuity at `0`; only `t ≥ 0` matters. p. 840: in `V(B(x,1/k))` the function `√(1-|x|²)` is `√d(x,∂Ω)`. p. 848: `M^d` is `Mⁿ` (twice), and "balls of radius `r/n`" is `r/k`.

## Clarifications

- **Anisotropic distances.** The metric of Section 2.2 depends on a radius and a partition of unity. The theorems are proved for every `ρ` comparable to `|x-y| + |√d(x,∂Ω) - √d(y,∂Ω)|`; the distances of Section 2.2 have this property (`IsSmoothConvexDomain.isAnisotropicDist_gluedDist`), and so has `ρ` in the ball.
- **Separation needs only the Riesz–Fischer inequality** (as the paper says in the Introduction).
- **The equilibrium measure** enters Theorems 1 and C only as the limit of `(dim P_k)⁻¹β_k dV`. This limit is the theorem of Berman, Boucksom and Witt Nyström [1], a hypothesis of `theorem1` and `theoremC`; `theorem1_of_bergmanConvergence` has no such hypothesis. For the ball the limit is proved, with the explicit measure `(1-|x|²)^{-1/2}dV` normalized, so Theorem 8 has no hypothesis.
- **Limits.** `#(Λ_k ∩ A)/dim P_k` is considered in `[0,∞]`.
- **Not formalized**: the existence of sequences with density close to the critical one (Remark after Theorem 8, stated without proof), and the comment on spherical designs.

## Proofs of quoted results, simplifications

- **Theorem A** (Petrushev–Xu). The proof given here does not use the asymptotics of Jacobi polynomials. For normalized Gegenbauer polynomials, `(1-t)Σb_jm_jR_j` is a sum of the same type, whose coefficients are second differences of `b_j`; by iteration `|Σâ(j/k)m_jR_j(t)| ≤ C k^{2α+2}(1+k²(1-t))^{-m}`. The kernels of the ball are averages of zonal functions; this formula is proved by a lift to the ball of `ℝⁿ⁺¹` and a rotation.
- **Proof of Theorem 1.** The step that the paper calls "problematic" (p. 844), the Bessel inequality in degree `k+1`, can be avoided with the splitting `K_k = K_{k-1} + (K_k - K_{k-1})`; then Theorems 5 and 6 are not needed and the points can be anywhere in `ℝⁿ`. Formalized: `IsInterpolating.limsupLE`; `theorem1` follows the paper (`limsupLE_of_bessel`).
- **(3.8)** (Dai–Xu) and **Lemma B** are deduced from the estimates of the kernels.
- **Asymptotics of the Christoffel function of the ball** (Bos). For `a = 0` it is explicit; for `a > 0` it follows by comparison with the factors `(1-|y-x|²/4)^m`.
- **The limit of Kroó and Lubinsky** for `μ_a` at the centre of the ball: formula of Mehler and Heine for `a = 0`, and Lubinsky's inequality.
- **Theorem D** (Fuglede). If `r < r'` are large zeros of `J_ν` then `|sin(r'-r)| ≤ C(r'-r)/r²`; an infinite set of points with distances in the zeros of `J_{n/2}` must be in a line, and this is impossible for `n > 1`.
- **Theorem 6, sufficiency**: the division of the integral in the regions `ρ(x,y) < 1` and `ρ(x,y) > 1` is not needed. **Proposition 9**: Lemma B replaces the division at `|λ-x₀| = 1/2`.

## Implementation notes

The notes of the implementation are at the end of the documents in `blueprint/`.
