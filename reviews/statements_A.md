# Statements of Defs, Hessian, Piola, Mass, Gram (referee A)

25 Dec 2026, Opus 5.6, helper of w1; not the author of the statements. Text reviewed: commit `d1c8952` (route A'), files of 15:49-15:51, with their sections of `BLUEPRINT.md`. The first version (`38f1aa2`) was also read; its two lemmas `mul_trace_adjugate_le` and `norm_trace_adjugate_mul_le`, now removed, were true.

**Result: no false statement, no necessary correction.** One optional change (section 2). The blueprint proofs are complete, with the precisions of section 3. Two pieces are already proved in Lean without `sorry`: `trace_adjugate_mul_le_det_add` (whole) and the Piola identity for a general matrix field (section 4).

How each statement was checked:
- **H**: proof written out by hand from the Lean text, with junk values, n = 0, k = 0.
- **N**: numerical or exact test, `scratch/refA/t*.py`.
- **L**: compiled in `scratch/refA/T*.lean` (the remark says what). `T.lean` and `T6.lean` print definitions and statements with their casts: all are as intended.

## 1. Verdicts

### Defs
| Definition | Verdict | Remark |
|---|---|---|
| `Rn`, `Cn`, `toCn`, `polyEval` | correct (H, L) | `volume` on `Cn n` is `measureSpaceOfInnerProductSpace` (`rfl`). Unit ball πⁿ/n! for n ≥ 1, the point has volume 1 for n = 0 (both L) |
| `complexHessian` | correct (H, N, L) | entry (i,j) = ∂ᵢ∂̄ⱼu = ∂̄ⱼ∂ᵢu. It is the conjugate of `TauCeti.leviForm u z eᵢ eⱼ` for every u, and `leviForm u z eⱼ eᵢ` for C² (L) |
| `logWeight`, `IsSmoothPsh`, `maDensity` | correct (H) | n = 0: `maDensity u = 1` for every u |
| `HasLogGrowth L u` | correct (H) | u ≤ Lℓ + C. Nothing asks L ≥ 0; the theorems have `hL` |
| `IsSubmean` | correct (H) | not integrable on a circle: mean 0; no effect with continuous u |
| `IsGoodWeight φ ε L` | correct (H) | the two constants C are different, as they should. ε > 0 is not in the structure; the theorems of `Bergman.lean` have `hε` |
| `IsCompetitor`, `polyEnvelope` | correct (H) | junk 0 if the set is empty or not bounded; `HasGrowthBound` excludes it (other referee) |
| `Idx`, `monom` | correct (H, N) | n = 0 or k = 0: one element |
| `polyInner`, `IsPolyONB`, `bergmanFun` | correct (H, N) | linear in p, conjugate linear in q |
| `gram`, `logGram` | correct (H, N) | `gram s t = ∫ zᵗ conj(zˢ)e^{-kφ}`, so x*Gx = ∫\|Σ xₛzˢ\|²e^{-kφ}: right for Mathlib's `PosSemidef` (`star xi * M i j * xj`) and the convention of `Matrix.gram`. k = 0: `logGram = 0` |
| `IsAdmissible` | correct (H) | contains the measurability of e^{-kφ} (p = 1) |

### Hessian
| Statement | Verdict | How, remark |
|---|---|---|
| `sum_mul_complexHessian` | true | H, N exact n = 1, 2, 3. `hu` is needed (symmetry). With v̄ᵢvⱼ in place of vᵢv̄ⱼ it is false (n = 2, 3) |
| `isHermitian_complexHessian` | true | H, N |
| `posSemidef_complexHessian_iff` | true | H |
| `complexHessian_add`, `_const_mul`, `_add_const`, `_congr` | true | H |
| `contDiff_complexHessian_apply`, `contDiff_det_complexHessian`, `complexHessian_eq_zero_of_notMem_tsupport` | true | H |
| `maDensity_nonneg`, `continuous_maDensity`, `add_const`, `combo` | true | H |
| `IsSubmean.isSmoothPsh`, `IsSmoothPsh.regularizedMax` | true | H; not tested numerically |
| `isSmoothPsh_logWeight` | true | H, N (the matrix of the blueprint, exact at a rational point, n = 1, 2, 3) |
| `exists_smul_one_le_complexHessian_logWeight` | true | H, N: the smallest eigenvalue is (1+\|z\|²)⁻². R < 0 is vacuous |
| `det_complexHessian_logWeight` | true | H, N exact n = 1, 2, 3; n = 0: 1 = 1 |
| `integrable_`, `integral_maDensity_logWeight` | true | H, N symbolic n = 1, 2, 3; n = 0 (L) |

### Piola
| Statement | Verdict | How, remark |
|---|---|---|
| `complexHessian_eq_wirt`, `_wirtBar` | true | H, N exact |
| `sum_wirt_adjugate`, `sum_wirtBar_adjugate` | true | H, N exact n = 1, 2, 3, L in general form. The indices are right: with `adjugate i j` in the first one it is false for n = 2, 3 |
| `integral_mul_wirt`, `integral_mul_wirtBar` | true | H, N exact n = 1, 2 |
| `integral_mul_trace_adjugate`, `integral_mul_det_sub` | true | H, N exact n = 1, 2, values ≠ 0 |
| `det_sub_det_eq_integral` | true | H, N. Empty ι: 0 = 0 |
| `integral_det_sub_eq_zero` | true | H |

The integral tests use polynomial × Gaussian instead of compact support; n = 3 was not tested.

### Mass
| Statement | Verdict | How, remark |
|---|---|---|
| `exists_smooth_convex_pos_part` | true | H, N. The new part max(s,0) ≤ θ(s) follows from the other five (L, `max_le_of_theta`) |
| `exists_glue` | true | H; not tested numerically. R ≤ 0: g = v. n = 0, R > 0: the sphere is empty (L), `h2` is vacuous, g = v + θ(w-v) is still right |
| `setIntegral_maDensity_eq_of_eqOn` | true | H. Only smoothness is used, not psh. R ≤ 0: 0 = 0 |
| `integral_maDensity_le` | true | H, N for one radial u per n ≤ 3 (mass of a ball, and Lⁿ attained with L = 2). L = 0: n ≥ 1 gives ≤ 0 (u is constant), n = 0 gives 1 ≤ 0⁰ = 1 |
| `exists_le_setIntegral_maDensity` | true | H, N for the worst radial u, n = 1, several C, ε₀, R. C < 0 is vacuous; n = 0: any R > 0. R does not depend on u |
| `trace_adjugate_mul_le_det_add` | true | H, N (60 000 pairs, n ≤ 4, singular ones included), **L: complete proof** |
| `exists_abs_integral_maDensity_sub_le` | **true with remark** | H; not tested numerically. C depends on f, L, n only: C = (b/a)(L+1)ⁿ. See section 2 |

### Gram
| Statement | Verdict | How, remark |
|---|---|---|
| `card_idx` | true | H, N, **L: complete proof** |
| `tendsto_pow_div_card_idx` | true | H, N |
| `exists_isPolyONB` | true | H |
| `of_isPolyONB` | true | H. `h` follows from `he` |
| `bergmanFun_nonneg`, `continuous_polyEval` | true | H |
| `integral_bergmanFun` | true | H, N. `h` follows from `he` (an integral equal to 1 is not junk) |
| `sq_norm_le` | true | H, N |
| `bergmanFun_le` | true | H. `hM` follows from p = 1 |
| `det_gram_pos` | true | H, N |
| `logGram_le_add` (G1) | true | H, N with 50 digits and the best c. `hk` is not needed |
| `logGram_sub_le` (G2), new form | true | H, N: discrete ν with n ≤ 3, 50 digits, and ν = Lebesgue with φ' - φ unbounded, n = 1. L: the step for one polynomial, with exactly these hypotheses (`v3_step`) |

**(G2) in detail.** Jensen works with exactly `h`, `h'`, `hint`. With w = |f|²e^{-kφ}, ∫w = 1, g = -k(φ'-φ): gw is integrable by `hint`, e^g w = |f|²e^{-kφ'} by `h'`. No boundedness and no measurability of φ'-φ is needed.
All the hypotheses are now necessary or harmless:
- `hint` is **necessary**: n = 1, k = 2, ν = dV, φ = 2ℓ, φ' = |z|²+1 are both admissible, but (φ'-φ)B₂ is not integrable, so the right side is 0 in Lean, and the left side is 0.913.
- `h'` is now necessary (with the old bound B it was redundant).
- `hk` is necessary: k = 0, φ' = φ-1 gives 0 ≤ -1.

The redundant hypotheses of the other statements do no harm; I would leave them.

## 2. Corrections
Necessary: **none**.

**Optional, `exists_abs_integral_maDensity_sub_le`.** δ may be negative. If f = 0 the condition on δ is empty, so the inequality must hold for δ = -1, and the only possible constant is C = 0 (L, using the `sorry` of `isSmoothPsh_logWeight`). The statement is true, because C comes after f, but a proof that takes b from an existence lemma ("there is b with ‖H(f)‖ ≤ b") fails in this case. Take b = the supremum itself, or treat f = 0 apart, or write
```lean
theorem exists_abs_integral_maDensity_sub_le {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : Cn n → ℝ, IsSmoothPsh u → HasLogGrowth L u → IsSmoothPsh v →
      HasLogGrowth L v → ∀ δ : ℝ, 0 ≤ δ → (∀ z ∈ tsupport f, |u z - v z| ≤ δ) →
        |∫ z, f z * (maDensity u z - maDensity v z)| ≤ C * δ := by
```
In A' it is used with δ = ε(1+max ℓ) + t max|h| + sup|V-u_i| ≥ 0, so this form is enough.

**Docstring of Piola.lean**, more precise: "the rows of the adjugate have ∂-divergence zero and its columns ∂̄-divergence zero".

## 3. Blueprint proofs: complete, with these precisions
1. **Weak continuity** passes from ±H(f) ≤ (b/a)H(ℓ) to |tr(adj H(w_s)H(f))| ≤ (b/a)tr(adj H(w_s)H(ℓ)). This uses tr(adj A · X) ≥ 0 for A, X ≥ 0, which `trace_adjugate_mul_le_det_add` does not give and the blueprint does not mention. I did not find it in Mathlib or Tau Ceti; proof in `T3.lean` (`adj_psd`, `trace_adj_mul_nonneg`). It also uses that the trace is real (both matrices Hermitian).
2. **Piola** needs that `wirt i` and `wirt k` commute on smooth functions (symmetry of the third derivatives). Auxiliary lemmas not listed: this one, the product rule, smoothness and compact support of `wirt i f`.
3. `sum_wirtBar_adjugate` from `sum_wirt_adjugate`: H is Hermitian, so conj(adjⱼᵢ) = adjᵢⱼ, and ∂̄ⱼF = conj(∂ⱼ conj F).
4. `integral_det_sub_eq_zero` does not follow from the statement of `integral_mul_det_sub` with f = 1 (no compact support); the blueprint repeats the Fubini argument, which is correct. Shorter: `integral_mul_det_sub` with f of compact support, f = 1 near the support of u - v; then H(f) = 0 where u - v ≠ 0.
5. **Gluing** for the total mass and the lower bound: take also R' > R (`hrR`). For n = 0 the sphere is empty, so no separate case is needed there.
6. `setIntegral_maDensity_eq_of_eqOn`: `Measure.addHaar_sphere` asks for `[Nontrivial E]`, `addHaar_sphere_of_ne_zero` for r ≠ 0. If R ≤ 0 the ball is empty.
7. `integral_maDensity_logWeight`: `integral_fun_norm_addHaar` asks for `[Nontrivial E]`, so n = 0 is apart, as the blueprint says.
8. **θ without the symmetry θ'(s)+θ'(-s) = 1**: G(t) = ∫₀ᵗ `Real.smoothTransition`, θ(s) = G(s+1-G(1)). Since 0 ≤ G(1) ≤ 1 and G(t) = t-1+G(1) for t ≥ 1, all the properties hold.
9. **(G2)** without `withDensity`: integrate e^g ≥ e^m(1+g-m), m = ∫gw, against w (`exp_integral_mul_le` in `T5.lean`, 20 lines). It replaces `ConvexOn.map_integral_le`.

## 4. What exists already
**Compiled here, standard axioms, can be copied** (`scratch/refA/`)
- `T6.lean`, `trace_adj`: det A + tr(adj A·B) ≤ det(A+B); it gives `trace_adjugate_mul_le_det_add` (the `example` after it).
- `T4.lean`, `sum_wirt_adjugate_of_comm`: the Piola identity for a matrix field with ∂ᵢAₖₗ = ∂ₖAᵢₗ. Only precision 2 is missing for `sum_wirt_adjugate`. It adapts `Matrix.sum_fderiv_adjugate_eq_zero_of_comm` (Tau Ceti `Analysis/Calculus/FDeriv/Adjugate`), which cannot be applied directly because there the entries are in the field of differentiation.
- `T5.lean`: `exp_integral_mul_le`, `v3_step`, `max_le_of_theta`. `T3.lean`: `adj_psd`, `trace_adj_mul_nonneg`, volume of the point. `T2.lean`: `complexHessian` against `leviForm`, `card_idx`, volume of the ball.

**Tau Ceti, with `.olean` in the store**
- `Analysis/Complex/LeviForm/Basic`: `TauCeti.leviForm_apply_self`, `isSymm_leviForm`, `leviForm_add`, `leviForm_smul`, `leviForm_congr_of_eventuallyEq`, `leviForm_scalar_comp_apply`, `le_re_leviForm_scalar_comp_apply_self` (for `regularizedMax`).
- `Analysis/Complex/QuadraticLeviForm`: `TauCeti.leviForm_norm_sq`. `Analysis/Complex/NegLogOneSubNormSq`: `leviForm_neg_log_one_sub_norm_sq_apply`, `det_toMatrix₂_leviForm_neg_log_one_sub_norm_sq`, the same computation for -log(1-|z|²): a model for `det_complexHessian_logWeight`.
- `Analysis/Calculus/SecondDerivative`: `TauCeti.fderiv_fderiv_add`, `fderiv_fderiv_const_smul`, `fderiv_fderiv_scalar_comp_apply`, `fderiv_fderiv_of_notMem_tsupport`.
- `Analysis/Calculus/FDeriv/Det/Basic`: `Matrix.contDiff_det`, `Matrix.differentiable_det`, `Matrix.fderiv_det_apply_adjugate` (Jacobi, singular matrices included).
- `Matrix.PosSemidef.det_le_det` (needs `open scoped MatrixOrder`), `Matrix.PosSemidef.one_add_re_trace_le_re_det_one_add`, `Matrix.adjugate_eq_det_smul_of_mul_eq_one`, `TauCeti.det_one_sub_vecMulVec`, `TauCeti.ncard_setOf_sum_le`, `TauCeti.finrank_restrictTotalDegree`.

**Tau Ceti, without `.olean`** (copy, or build the module): `TauCeti.smoothTransitionIntegral` (the G of precision 8, with its properties), `TauCeti.basisRestrictTotalDegree`.

**Mathlib**: `InnerProductSpace.volume_ball_of_dim_even`, `integral_fun_norm_addHaar`, `integrable_fun_norm_addHaar`, `integral_Ioi_of_hasDerivAt_of_nonneg`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` (complex values allowed), `intervalIntegral_integral_swap`, `exists_contDiff_zero_iff_one_iff_of_isClosed` (cutoff), `aecover_ball`, `AECover.integrable_of_integral_bounded_of_nonneg_ae`, `AECover.integral_eq_of_tendsto_of_nonneg_ae`, `isEquivalent_choose`, `Matrix.posDef_gram_of_linearIndependent`, `Matrix.PosDef.det_pos`, `Matrix.posSemidef_iff_eq_conjTranspose_mul_self`.

**MR3805019**: `levi_nonneg_of_submean` (`Extremal/LeviForm.lean`), same `Cn` and hypothesis as `IsSubmean.isSmoothPsh`; it uses `le_circle_integral` of `Extremal/Hormander/Levi.lean`.

Suggestion for Gram, not compiled: work in L²(ν) with the classes of p e^{-kφ/2}; then `gram` is `Matrix.gram` of the monomials, and the basis comes from `stdOrthonormalBasis`.

## 5. Not checked, and notes on the tests
- The other modules, and the proof of A' as a whole (`reviews/optionA_check.md`). I read section 11 of `bbwn_plan_check.md` only to see how these statements are used.
- Only `card_idx` and `trace_adjugate_mul_le_det_add` have a complete Lean proof here. The rest is "true" by a proof on paper.
- Not compiled: precisions 2, 3, 4, 5 and 8 of section 3.
- `t3_mat.py` reports 8 violations of the two removed matrix lemmas in double precision; all are cases of equality, and with 60 digits there is none (`t5_viol.py`). In `t10_variants.py` the line φ' = r², k = 2 is not a valid test: `hint` fails there and the printed 154.95 has no meaning.
