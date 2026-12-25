# Quality pass (Tau Ceti filters)

Four passes by agents that had not written the code (`GUIDE_quality.md`), and a final one on the whole project.

**Results**
* `#lint in PolyInterp`: 0 errors in 741 declarations with 14 linters. The build has no warning with the Mathlib standard linter set. No linter is suppressed.
* No proof is longer than 100 lines and no file longer than 1500. The linter finds no public declaration without a docstring.
* 38 main theorems, axioms `propext`, `Classical.choice`, `Quot.sound` only.

**Duplicates removed.** The files were written at the same time, so some facts were proved more than once. Now there is one copy: `jacobiMeasure_real_univ_pos`, `eval_one_jacobi_pos` (`Zonal/Basic`), `besselStar_eq_re_besselJEntire` (`Zonal/MehlerHeine`), `IsAdmissible.exists_ae_norm_le`, `prod_mem_polySpace` (`Hilbert/PolySpace`),
`height_nonneg`, `height_sq`, `restrict_closedBall_ballMeasure` (`Ball/Average`), `ballSize_le_rpow_mul`, `continuous_locKernel_right` (`Ball/Kernel`), the facts on the model distance and on the distance to the boundary (`Domain/Frame`, `Domain/Geometry`), `ballMeasure_one_half` (`Domain/Kernel`).

**Replaced by library results.** Maximal separated sets, disjoint balls and counting in balls (AnalysisToolkit, `Sequences/Separated`); a.e. equality of the open and the closed ball, inequalities for square roots, the bound of `(1+x)^m - 1` (Tau Ceti); `Convex.addHaar_frontier` (Mathlib). The libraries were searched by name and keyword; `exact?` was not used systematically.

**Hypotheses removed** after the statements were frozen, because no proof uses them: `0 ≤ ν` in `exists_hasDerivAt_sqrt_mul_bessel`; `1 ≤ n` in `collinear_of_besselStar_eq_zero`, `sin_dist_eq_zero_of_besselStar_eq_zero` and `theoremC_of_bergmanConvergence`; `Λ ⊆ S` in `IsLocalized.exists_card_le` and `IsLocalized.exists_sum_dirac_le`; `1 ≤ k` in `setIntegral_scaledKernel_mul`. These are all the changes of the reviewed statements.

**Left as they are.** `exists_sum_le_succ` (`Domain/Carleson`) and `exists_sum_le_succ_ball` (`Ball/Carleson`) have the same argument; a lemma for localized spaces could give both.

## Pluripotential/ and PolyInterp/Equilibrium/ (25 December 2026)

Three passes by agents that had not written the code, and a last one on the duplicates between their files.

* `#lint`: 0 errors in 279 declarations of `Pluripotential` and 759 of `PolyInterp`. `NatBinders`: in the new statements the variables in `ℕ` are only dimensions, degrees and indices.
* No proof is longer than 100 lines (before: nine, the longest of 194) and every declaration has a docstring. The module docstrings describe the proofs.
* **Replaced by library results**: the calculus of the Wirtinger derivatives (Tau Ceti, `wirtingerDeriv`), the derivative of the determinant (`Matrix.fderiv_det_apply_adjugate`), the second derivative test (`TauCeti.deriv_deriv_nonneg_of_isLocalMin`), the volume of `ℂⁿ` as a product, the degree of a polynomial after a substitution (`totalDegree_aeval_le`).
* **Duplicates removed**: `bergmanFun_eq`, `cast_card_idx_pos`, `continuous_weighted`, `integrable_of_compl_null` (`Gram`), `exists_polynomial_line`, `exists_translate` (`Envelope`), `continuous_toCn`, `reCn`, `imCn` (`Equilibrium`).
* **Hypotheses removed after the review**: `1 ≤ n`, compactness and support conditions that the referee found superfluous (`reviews/statements_B.md`), and the smoothness in `complexHessian_const_mul`. In the paper: `theorem1`, `theoremC` and `eq_ballEquilibrium` lost the hypothesis on the theorem of Berman, Boucksom and Witt Nyström. Also corrected after the review: parentheses in two statements, and `IsSubmean.exists_antitone` gives in addition `u i ≤ P + 1`; at the end the second conclusion of `IsGoodWeight.exists_majorant`, which nothing uses, was removed. No other public statement changed.
* **Existence of the equilibrium measure** (added later: `Localization`, both `Existence` files): the same rules, no proof longer than 100 lines; `#lint` now has 0 errors in 294 declarations of `Pluripotential` and 764 of `PolyInterp`.
* **Left as it is**: the invariance of an integral under `z ↦ e^{iθ}z` is used twice, in `Smoothing` on `ℂⁿ` and in `Bergman` on a ball; `toCn` and `complexHessian` are defined in both libraries, because `Pluripotential/` does not import the paper.

