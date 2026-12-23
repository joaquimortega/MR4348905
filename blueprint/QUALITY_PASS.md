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
