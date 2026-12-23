/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Fuglede.Bessel

/-!
# Orthogonal exponentials in the ball

Theorem D of the paper (Fuglede): in dimension `n > 1` there is no infinite set of exponentials
pairwise orthogonal in `L²(𝔹)`. See `blueprint/H_orthogonal.md`.

The theorem is proved here in terms of `J*_{n/2}`: a set whose mutual distances are zeros of
`J*_{n/2}` is finite.

## Implementation notes

An infinite such set is unbounded. From the asymptotics of the zeros of `J_{n/2}`
(`exists_abs_sin_sub_le`), taken along a sequence of points going to infinity in a direction `η`,
the set lies on a line of direction `η` and its distances are multiples of `π`. Then
`exists_sin_sub_ne_zero`, which needs `n ≥ 2`, excludes this.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ}

/-- A set whose distances are zeros of `J*_{n/2}` is unbounded if it is infinite. -/
private lemma exists_lt_norm_sub {Λ : Set (Rn n)} (hΛ : Λ.Infinite)
    (h : Λ.Pairwise fun a b ↦ besselStar (n / 2) ‖a - b‖ = 0) (a : Rn n) (M : ℝ) :
    ∃ b ∈ Λ, M < ‖b - a‖ := by
  have hpos := besselStar_zero_pos (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    ((continuous_besselStar ((n : ℝ) / 2)).continuousAt.eventually_ne hpos.ne')
  by_contra! hM
  have hsub : Λ ⊆ closedBall a M := fun b hb ↦ by
    rw [mem_closedBall, dist_eq_norm]; exact hM b hb
  obtain ⟨x, -, hx⟩ := hΛ.exists_accPt_of_subset_isCompact (isCompact_closedBall a M) hsub
  rw [accPt_iff_frequently_nhdsNE] at hx
  have hinf : (Λ ∩ ball x (δ / 2)).Infinite := by
    intro hfin
    have h1 : ∀ᶠ y in 𝓝[≠] x, y ∉ Λ := by
      have h2 : ((Λ ∩ ball x (δ / 2)) \ {x})ᶜ ∈ 𝓝 x :=
        (hfin.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds h2, nhdsWithin_le_nhds (ball_mem_nhds x (half_pos hδ)),
        self_mem_nhdsWithin] with y hy hy' hne hyΛ
      exact hy ⟨⟨hyΛ, hy'⟩, hne⟩
    exact hx h1
  obtain ⟨p, hp, q, hq, hpq⟩ := hinf.nontrivial
  refine hδ' ?_ (h hp.1 hq.1 hpq)
  rw [Real.dist_eq, sub_zero, abs_norm, ← dist_eq_norm]
  have h1 := mem_ball.1 hp.2
  have h2 := mem_ball'.1 hq.2
  linarith [dist_triangle p x q]

/-- The asymptotics of the distances from the points of a sequence going to infinity in the
direction `η` to two points: the difference of the distances is `-⟨η, u⟩ + o(1 / r)`. -/
private lemma tendsto_mul_sub_of_abs_sin_le {r x : ℕ → ℝ} {t C : ℝ}
    (hr : Tendsto r atTop atTop) (hx : Tendsto x atTop (𝓝 t))
    (hsin : ∀ᶠ j in atTop, |Real.sin (x j)| ≤ C * |x j| / (r j + min (x j) 0) ^ 2) :
    Real.sin t = 0 ∧ Tendsto (fun j ↦ r j * (x j - t)) atTop (𝓝 0) := by
  have hm : Tendsto (fun j ↦ min (x j) 0) atTop (𝓝 (min t 0)) := hx.min tendsto_const_nhds
  have hρ : Tendsto (fun j ↦ r j + min (x j) 0) atTop atTop := hr.atTop_add hm
  have h1 : Tendsto (fun j ↦ (r j + min (x j) 0)⁻¹) atTop (𝓝 0) := hρ.inv_tendsto_atTop
  have h2 : Tendsto (fun j ↦ r j / (r j + min (x j) 0)) atTop (𝓝 1) := by
    have h := (hm.mul h1).const_sub 1
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hρ.eventually_gt_atTop 0] with j hj
    field_simp
    ring
  have h3 : Tendsto (fun j ↦ C * |x j| / (r j + min (x j) 0) ^ 2) atTop (𝓝 0) := by
    have h := ((hx.abs.const_mul C).mul (h1.mul h1))
    rw [mul_zero, mul_zero] at h
    exact h.congr fun j ↦ by rw [div_eq_mul_inv, ← inv_pow, sq]
  have ht : Real.sin t = 0 := by
    have h4 : Tendsto (fun j ↦ Real.sin (x j)) atTop (𝓝 0) :=
      squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hsin) h3
    exact tendsto_nhds_unique ((Real.continuous_sin.tendsto t).comp hx) h4
  refine ⟨ht, ?_⟩
  have h5 : Tendsto (fun j ↦ 2 * C * |x j| * (r j / (r j + min (x j) 0)) *
      (r j + min (x j) 0)⁻¹) atTop (𝓝 0) := by
    have h := (((hx.abs.const_mul (2 * C)).mul h2).mul h1)
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ h5
  have h6 : ∀ᶠ j in atTop, |x j - t| ≤ 1 := by
    filter_upwards [hx.eventually (closedBall_mem_nhds t one_pos)] with j hj
    rw [← Real.dist_eq]
    exact hj
  filter_upwards [hsin, h6, hr.eventually_ge_atTop 0] with j hj hj1 hj0
  have h7 : |x j - t| / 2 ≤ |Real.sin (x j)| := by
    have e : |Real.sin (x j)| = |Real.sin (x j - t)| := by
      have hc : |Real.cos t| = 1 := by
        rw [Real.abs_cos_eq_sqrt_one_sub_sin_sq, ht]; simp
      rw [Real.sin_sub, ht, mul_zero, sub_zero, abs_mul, hc, mul_one]
    have hπ : |x j - t| ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have h8 := Real.mul_abs_le_abs_sin hπ
    rw [e]
    refine le_trans ?_ h8
    rw [div_eq_inv_mul]
    gcongr
    rw [inv_eq_one_div, div_le_div_iff₀ two_pos Real.pi_pos]
    linarith [Real.pi_le_four]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hj0]
  calc r j * |x j - t| ≤ r j * (2 * (C * |x j| / (r j + min (x j) 0) ^ 2)) := by
        gcongr; linarith
    _ = 2 * C * |x j| * (r j / (r j + min (x j) 0)) * (r j + min (x j) 0)⁻¹ := by
        generalize r j + min (x j) 0 = m
        ring

/-- The difference of the distances to `0` and `u` of points going to infinity in the direction
`η`. -/
private lemma tendsto_norm_sub_sub_norm {y : ℕ → Rn n} {η u : Rn n}
    (hr : Tendsto (fun j ↦ ‖y j‖) atTop atTop)
    (hη : Tendsto (fun j ↦ ‖y j‖⁻¹ • y j) atTop (𝓝 η)) :
    Tendsto (fun j ↦ ‖y j - u‖ - ‖y j‖) atTop (𝓝 (-⟪η, u⟫)) := by
  have h1 : Tendsto (fun j ↦ ‖y j‖⁻¹) atTop (𝓝 0) := hr.inv_tendsto_atTop
  have h2 : Tendsto (fun j ↦ ‖y j - u‖ / ‖y j‖) atTop (𝓝 1) := by
    have h := (hη.sub (h1.smul_const u)).norm
    rw [zero_smul, sub_zero] at h
    have hη1 : ‖η‖ = 1 := by
      refine tendsto_nhds_unique hη.norm (tendsto_const_nhds.congr' ?_)
      filter_upwards [hr.eventually_gt_atTop 0] with j hj
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hj.ne']
    rw [hη1] at h
    refine h.congr fun j ↦ ?_
    rw [← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  have h3 : Tendsto (fun j ↦ (‖u‖ ^ 2 * ‖y j‖⁻¹ - 2 * ⟪‖y j‖⁻¹ • y j, u⟫) /
      (‖y j - u‖ / ‖y j‖ + 1)) atTop (𝓝 ((‖u‖ ^ 2 * 0 - 2 * ⟪η, u⟫) / (1 + 1))) :=
    ((h1.const_mul _).sub ((hη.inner tendsto_const_nhds).const_mul _)).div (h2.add_const 1)
      (by norm_num)
  rw [show (‖u‖ ^ 2 * 0 - 2 * ⟪η, u⟫) / (1 + 1) = -⟪η, u⟫ by ring] at h3
  refine h3.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with j hj
  have e := norm_sub_sq_real (y j) u
  have h4 : 0 < ‖y j - u‖ / ‖y j‖ + 1 := by positivity
  rw [div_eq_iff h4.ne', real_inner_smul_left]
  field_simp
  linear_combination -e

/-- Vectors whose scalar products with the elements of a set converge, and which are in the span of
the set, converge. -/
private lemma exists_tendsto_of_tendsto_inner {S : Set (Rn n)} {z : ℕ → Rn n}
    (hz : ∀ j, z j ∈ Submodule.span ℝ S)
    (h : ∀ u ∈ S, ∃ l : ℝ, Tendsto (fun j ↦ ⟪z j, u⟫) atTop (𝓝 l)) :
    ∃ z₀ : Rn n, Tendsto z atTop (𝓝 z₀) := by
  have hV : ∀ v ∈ Submodule.span ℝ S, ∃ l : ℝ, Tendsto (fun j ↦ ⟪z j, v⟫) atTop (𝓝 l) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem u hu => exact h u hu
    | zero => exact ⟨0, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨l, hl⟩ := hv
      obtain ⟨m, hm⟩ := hw
      exact ⟨l + m, by simpa only [inner_add_right] using hl.add hm⟩
    | smul c v _ hv =>
      obtain ⟨l, hl⟩ := hv
      exact ⟨c * l, by simpa only [real_inner_smul_right] using hl.const_mul c⟩
  set V := Submodule.span ℝ S
  set e := stdOrthonormalBasis ℝ V
  choose l hl using fun i ↦ hV (e i : Rn n) (e i).property
  refine ⟨∑ i, l i • (e i : Rn n), ?_⟩
  have hrepr : ∀ j, z j = ∑ i, ⟪z j, (e i : Rn n)⟫ • (e i : Rn n) := by
    intro j
    have h1 := congrArg (Subtype.val : V → Rn n) (e.sum_repr' ⟨z j, hz j⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Submodule.coe_inner] at h1
    conv_lhs => rw [← h1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
  refine (tendsto_finsetSum _ fun i _ ↦ (hl i).smul_const (e i : Rn n)).congr fun j ↦ ?_
  exact (hrepr j).symm

/-- The limit argument: if `y j` goes to infinity in the direction `η` and, for all `u` in a set
`S` containing the `y j`, the vectors `z j = y j - |y j| η` satisfy
`2 ⟨z j, u⟩ → |u|² - ⟨η, u⟩²`, then `S` is contained in the line of `η`. -/
private lemma eq_inner_smul_of_tendsto {S : Set (Rn n)} {y : ℕ → Rn n} {η : Rn n}
    (hyS : ∀ j, y j ∈ S) (hr : Tendsto (fun j ↦ ‖y j‖) atTop atTop)
    (hη : Tendsto (fun j ↦ ‖y j‖⁻¹ • y j) atTop (𝓝 η)) (hη1 : ‖η‖ = 1)
    (hS : ∀ u ∈ S, Tendsto (fun j ↦ 2 * ⟪y j - ‖y j‖ • η, u⟫) atTop (𝓝 (‖u‖ ^ 2 - ⟪η, u⟫ ^ 2))) :
    ∀ u ∈ S, u = ⟪η, u⟫ • η := by
  set z : ℕ → Rn n := fun j ↦ y j - ‖y j‖ • η with hz
  have hyV : ∀ j, y j ∈ Submodule.span ℝ S := fun j ↦ Submodule.subset_span (hyS j)
  have hηV : η ∈ Submodule.span ℝ S :=
    (Submodule.span ℝ S).isClosed_of_finiteDimensional.mem_of_tendsto hη
      (Eventually.of_forall fun j ↦ Submodule.smul_mem _ _ (hyV j))
  obtain ⟨z₀, hz₀⟩ := exists_tendsto_of_tendsto_inner (S := S) (z := z)
    (fun j ↦ sub_mem (hyV j) (Submodule.smul_mem _ _ hηV)) fun u hu ↦ by
      refine ⟨(‖u‖ ^ 2 - ⟪η, u⟫ ^ 2) / 2, ?_⟩
      exact ((hS u hu).div_const 2).congr fun j ↦ by simp only [hz]; ring
  have hz₀u : ∀ u ∈ S, 2 * ⟪z₀, u⟫ = ‖u‖ ^ 2 - ⟪η, u⟫ ^ 2 := fun u hu ↦
    tendsto_nhds_unique ((hz₀.inner tendsto_const_nhds).const_mul 2) (hS u hu)
  have hηη : ⟪η, η⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hη1, one_pow]
  have hperp : ⟪z₀, η⟫ = 0 := by
    have h1 : Tendsto (fun j ↦ -‖z j‖ ^ 2 / 2 * ‖y j‖⁻¹) atTop (𝓝 0) := by
      have h := ((hz₀.norm.pow 2).neg.div_const 2).mul hr.inv_tendsto_atTop
      rwa [mul_zero] at h
    refine tendsto_nhds_unique (hz₀.inner tendsto_const_nhds) (h1.congr' ?_)
    filter_upwards [hr.eventually_gt_atTop 0] with j hj
    have e : ‖z j + ‖y j‖ • η‖ = ‖y j‖ := by simp [hz]
    have e2 := norm_add_sq_real (z j) (‖y j‖ • η)
    rw [e, real_inner_smul_right, norm_smul, norm_norm, hη1, mul_one] at e2
    field_simp
    linear_combination e2
  have hPz : ∀ j, ‖y j‖ ^ 2 - ⟪η, y j⟫ ^ 2 = ‖z j - ⟪η, z j⟫ • η‖ ^ 2 := by
    intro j
    have e : z j - ⟪η, z j⟫ • η = y j - ⟪η, y j⟫ • η := by
      simp only [hz, inner_sub_right, real_inner_smul_right, hηη, mul_one]
      module
    rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, hη1, mul_one, Real.norm_eq_abs,
      sq_abs, real_inner_comm]
    ring
  have hz₀0 : z₀ = 0 := by
    have h1 : Tendsto (fun j ↦ ‖z j - ⟪η, z j⟫ • η‖ ^ 2) atTop (𝓝 (‖z₀‖ ^ 2)) := by
      have h := ((hz₀.sub
        (((tendsto_const_nhds (x := η)).inner (𝕜 := ℝ) hz₀).smul_const η)).norm).pow 2
      rwa [real_inner_comm, hperp, zero_smul, sub_zero] at h
    have h2 : Tendsto (fun j ↦ 2 * ⟪z₀, y j⟫) atTop (𝓝 (2 * ‖z₀‖ ^ 2)) := by
      have h := (((tendsto_const_nhds (x := z₀)).inner (𝕜 := ℝ) hz₀).const_mul 2)
      rw [real_inner_self_eq_norm_sq] at h
      refine h.congr fun j ↦ ?_
      simp [hz, inner_sub_right, real_inner_smul_right, hperp]
    have h3 : 2 * ‖z₀‖ ^ 2 = ‖z₀‖ ^ 2 :=
      tendsto_nhds_unique h2 (h1.congr fun j ↦ by rw [← hPz, hz₀u _ (hyS j)])
    have h4 : ‖z₀‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  intro u hu
  have h := hz₀u u hu
  rw [hz₀0, inner_zero_left, mul_zero] at h
  have h1 : ‖u - ⟪η, u⟫ • η‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hη1, mul_one, Real.norm_eq_abs,
      sq_abs, real_inner_comm η u]
    linear_combination -h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))

/-- **The structure of an infinite set whose distances are zeros of `J_{n/2}`**: seen from one of
its points `a`, it is in a line with direction `η`, and the coordinates are multiples of `π`. -/
private lemma exists_direction {Λ : Set (Rn n)} (hΛ : Λ.Infinite)
    (h : Λ.Pairwise fun a b ↦ besselStar (n / 2) ‖a - b‖ = 0) {a : Rn n} (ha : a ∈ Λ) :
    ∃ η : Rn n, ‖η‖ = 1 ∧ ∀ b ∈ Λ, b - a = ⟪η, b - a⟫ • η ∧ Real.sin ⟪η, b - a⟫ = 0 := by
  have hν : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  choose lam hlam hfar using fun j : ℕ ↦ exists_lt_norm_sub hΛ h a j
  have hdir : ∀ j, ‖lam j - a‖⁻¹ • (lam j - a) ∈ sphere (0 : Rn n) 1 := fun j ↦ by
    have h0 : lam j - a ≠ 0 :=
      norm_pos_iff.1 (lt_of_le_of_lt j.cast_nonneg (hfar j))
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm h0
  obtain ⟨η, hη1, φ, hφ, hη⟩ := (isCompact_sphere (0 : Rn n) 1).tendsto_subseq hdir
  rw [mem_sphere_zero_iff_norm] at hη1
  set y : ℕ → Rn n := fun j ↦ lam (φ j) - a with hy
  have hr : Tendsto (fun j ↦ ‖y j‖) atTop atTop := by
    refine tendsto_atTop_mono (fun j ↦ ?_) tendsto_natCast_atTop_atTop
    exact (Nat.cast_le.2 (hφ.id_le j)).trans (hfar (φ j)).le
  have hη' : Tendsto (fun j ↦ ‖y j‖⁻¹ • y j) atTop (𝓝 η) := hη
  obtain ⟨C, R, _, _, hsin⟩ := exists_abs_sin_sub_le hν
  have key : ∀ u ∈ (fun b ↦ b - a) '' Λ, Real.sin (-⟪η, u⟫) = 0 ∧
      Tendsto (fun j ↦ 2 * ⟪y j - ‖y j‖ • η, u⟫) atTop (𝓝 (‖u‖ ^ 2 - ⟪η, u⟫ ^ 2)) := by
    rintro u ⟨b, hb, rfl⟩
    set u := b - a with hu
    set x : ℕ → ℝ := fun j ↦ ‖y j - u‖ - ‖y j‖ with hx
    have hxt : Tendsto x atTop (𝓝 (-⟪η, u⟫)) := tendsto_norm_sub_sub_norm hr hη'
    have hev : ∀ᶠ j in atTop, |Real.sin (x j)| ≤ C * |x j| / (‖y j‖ + min (x j) 0) ^ 2 := by
      have h1 : Tendsto (fun j ↦ ‖y j - u‖) atTop atTop :=
        (hr.atTop_add hxt).congr fun j ↦ by simp [hx]
      filter_upwards [hr.eventually_ge_atTop R, h1.eventually_ge_atTop R,
        hr.eventually_gt_atTop ‖u‖] with j h2 h3 h4
      have hne_a : lam (φ j) ≠ a := by
        intro e
        have : ‖y j‖ = 0 := by simp [hy, e]
        linarith [norm_nonneg u]
      have hne_b : lam (φ j) ≠ b := by
        intro e
        have : y j = u := by simp [hy, hu, e]
        rw [this] at h4
        exact lt_irrefl _ h4
      have z1 : besselStar (n / 2) ‖y j‖ = 0 := h (hlam _) ha hne_a
      have z2 : besselStar (n / 2) ‖y j - u‖ = 0 := by
        rw [show y j - u = lam (φ j) - b by simp only [hy, hu]; abel]
        exact h (hlam _) hb hne_b
      rcases le_total ‖y j‖ ‖y j - u‖ with hle | hle
      · have h0 : 0 ≤ x j := sub_nonneg.2 hle
        rw [min_eq_right h0, add_zero, abs_of_nonneg h0]
        exact hsin _ _ h2 hle z1 z2
      · have h0 : x j ≤ 0 := sub_nonpos.2 hle
        rw [min_eq_left h0, show ‖y j‖ + x j = ‖y j - u‖ by simp [hx], abs_of_nonpos h0,
          ← abs_neg, ← Real.sin_neg, show -x j = ‖y j‖ - ‖y j - u‖ by simp [hx]]
        exact hsin _ _ h3 hle z2 z1
    obtain ⟨ht, hrx⟩ := tendsto_mul_sub_of_abs_sin_le hr hxt hev
    refine ⟨ht, ?_⟩
    have hlim := (((hxt.pow 2).const_sub (‖u‖ ^ 2)).sub (hrx.const_mul 2))
    rw [neg_sq, mul_zero, sub_zero] at hlim
    refine hlim.congr fun j ↦ ?_
    have e := norm_sub_sq_real (y j) u
    have e2 : ‖y j - u‖ = ‖y j‖ + x j := by simp [hx]
    rw [e2] at e
    rw [inner_sub_left, real_inner_smul_left]
    linear_combination -e
  have hline := eq_inner_smul_of_tendsto (S := (fun b ↦ b - a) '' Λ) (y := y)
    (fun j ↦ ⟨_, hlam _, rfl⟩) hr hη' hη1 fun u hu ↦ (key u hu).2
  refine ⟨η, hη1, fun b hb ↦ ⟨hline _ ⟨b, hb, rfl⟩, ?_⟩⟩
  have := (key _ ⟨b, hb, rfl⟩).1
  rwa [Real.sin_neg, neg_eq_zero] at this

/-- An infinite set whose distances are zeros of `J_{n/2}` is in a line. -/
theorem collinear_of_besselStar_eq_zero {Λ : Set (Rn n)} (hΛ : Λ.Infinite)
    (h : Λ.Pairwise fun a b ↦ besselStar (n / 2) ‖a - b‖ = 0) : Collinear ℝ Λ := by
  obtain ⟨a, ha⟩ := hΛ.nonempty
  obtain ⟨η, -, hη⟩ := exists_direction hΛ h ha
  refine (collinear_iff_of_mem ha).2 ⟨η, fun b hb ↦ ⟨⟪η, b - a⟫, ?_⟩⟩
  rw [vadd_eq_add, ← (hη b hb).1, sub_add_cancel]

/-- The distances of an infinite set, if they are zeros of `J_{n/2}`, are multiples of `π`. -/
theorem sin_dist_eq_zero_of_besselStar_eq_zero {Λ : Set (Rn n)} (hΛ : Λ.Infinite)
    (h : Λ.Pairwise fun a b ↦ besselStar (n / 2) ‖a - b‖ = 0) {a b : Rn n} (ha : a ∈ Λ)
    (hb : b ∈ Λ) : Real.sin ‖a - b‖ = 0 := by
  obtain ⟨η, hη1, hη⟩ := exists_direction hΛ h ha
  have e : ‖a - b‖ = |⟪η, b - a⟫| := by
    rw [norm_sub_rev]
    conv_lhs => rw [(hη b hb).1]
    rw [norm_smul, hη1, mul_one, Real.norm_eq_abs]
  rw [e]
  rcases abs_choice ⟪η, b - a⟫ with h1 | h1 <;> rw [h1]
  · exact (hη b hb).2
  · rw [Real.sin_neg, (hη b hb).2, neg_zero]

/-- **Theorem D** for the function `J*_{n/2}`. -/
theorem finite_of_besselStar_eq_zero (hn : 2 ≤ n) {Λ : Set (Rn n)}
    (h : Λ.Pairwise fun a b ↦ besselStar (n / 2) ‖a - b‖ = 0) : Λ.Finite := by
  by_contra hΛ
  change Λ.Infinite at hΛ
  obtain ⟨a, ha, b, hb, hab⟩ := hΛ.nontrivial
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ‖a - b‖ := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hsinD : Real.sin D = 0 := hD ▸ sin_dist_eq_zero_of_besselStar_eq_zero hΛ h ha hb
  have hν : (1 : ℝ) / 2 < (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨R, hR, hne⟩ := exists_sin_sub_ne_zero hν D
  obtain ⟨c, hc, hfar⟩ := exists_lt_norm_sub hΛ h a (R + D)
  obtain ⟨η, hη1, hη⟩ := exists_direction hΛ h ha
  have hnorm : ∀ t : ℝ, ‖t • η‖ = |t| := fun t ↦ by
    rw [norm_smul, hη1, mul_one, Real.norm_eq_abs]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, c - a = s • η := ⟨_, (hη c hc).1⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, b - a = t • η := ⟨_, (hη b hb).1⟩
  have htD : |t| = D := by rw [hD, norm_sub_rev, ht, hnorm]
  rw [hs, hnorm] at hfar
  have hcb : ‖c - b‖ = |s - t| := by
    rw [← hnorm, sub_smul, ← hs, ← ht, sub_sub_sub_cancel_right]
  have hca : ‖c - a‖ = |s| := by rw [hs, hnorm]
  have hdiff : |s - t| = |s| + D ∨ |s - t| = |s| - D := by
    rw [← htD] at hfar ⊢
    rcases abs_cases s with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases t with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (s - t) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
      first
        | (left; linarith)
        | (right; linarith)
  have hac : c ≠ a := by
    intro e
    rw [e, sub_self, norm_zero] at hca
    linarith
  have hbc : c ≠ b := by
    intro e
    have : |s| = D := by rw [← hca, e, hD, norm_sub_rev]
    linarith
  have z1 : besselStar (n / 2) |s| = 0 := hca ▸ h hc ha hac
  have z2 : besselStar (n / 2) |s - t| = 0 := hcb ▸ h hc hb hbc
  rcases hdiff with e | e
  · refine hne |s| |s - t| (by linarith) (by linarith) (by linarith) z1 z2 ?_
    rw [e, add_sub_cancel_left, hsinD]
  · refine hne |s - t| |s| (by linarith) (by linarith) (by linarith) z2 z1 ?_
    rw [e, sub_sub_cancel, hsinD]

end PolyInterp
