/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Distance
public import TauCeti.Analysis.Real.Sqrt

/-!
# Tangent balls of a smooth convex domain

The geometry used in `PolyInterp/Domain/Geometry.lean`: the interior ball of fixed radius and the
supporting half-space (adapted from `RealSampling/Convex/DomainGeometry.lean` of the project
MR3805019), elementary facts on the distance to the boundary and on square roots, the coordinates
with respect to a tangent ball, and the comparison of the anisotropic distance of a ball with
`|x - y| + |√e x - √e y|`, `e` the distance to the sphere.
See `blueprint/E_domain.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)}

/-! ## The interior ball and the supporting half-space

Adapted from `RealSampling/Convex/DomainGeometry.lean` (project MR3805019). -/

/-- A smooth convex domain is open. -/
theorem IsSmoothConvexDomain.isOpen (hΩ : IsSmoothConvexDomain Ω) : IsOpen Ω := by
  obtain ⟨σ, hσ, hΩσ, -⟩ := hΩ.exists_defining
  exact hΩσ ▸ isOpen_lt hσ.continuous continuous_const

/-- A point of an open set has a nearest point in the complement, which is in the closure of the
set. -/
private lemma exists_nearest_compl {x : Rn n} (hΩ : IsOpen Ω) (hne : Ωᶜ.Nonempty) (hx : x ∈ Ω) :
    ∃ b : Rn n, b ∉ Ω ∧ b ∈ closure Ω ∧ infDist x Ωᶜ = dist x b ∧ 0 < dist x b := by
  obtain ⟨b, hbc, hbd⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist hne x
  have hd0 : 0 < dist x b := dist_pos.2 fun h ↦ hbc (h ▸ hx)
  refine ⟨b, hbc, ?_, hbd, hd0⟩
  refine closure_mono (ball_infDist_compl_subset : ball x (infDist x Ωᶜ) ⊆ Ω) ?_
  rw [closure_ball x (hbd ▸ hd0.ne'), mem_closedBall, dist_comm, ← hbd]

/-- A second order Taylor bound for a smooth function near the points of a compact set. -/
private lemma exists_taylor_bound {ρ : Rn n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (B : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ b z : Rn n, ‖b‖ ≤ B → ‖z‖ ≤ 1 →
      |ρ (b + z) - ρ b - fderiv ℝ ρ b z| ≤ A * ‖z‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (WithTop.coe_le_coe.2 le_top)
  obtain ⟨A, hA⟩ := h1.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Rn n) (B + 1)) (isCompact_closedBall _ _)
  refine ⟨max (A : ℝ) 1, le_max_right _ _, fun b z hb hz ↦ ?_⟩
  have hb' : b ∈ closedBall (0 : Rn n) (B + 1) := by
    rw [mem_closedBall_zero_iff]
    linarith
  have hsub : closedBall b ‖z‖ ⊆ closedBall (0 : Rn n) (B + 1) := by
    intro y hy
    rw [mem_closedBall_iff_norm] at hy
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' y b
    linarith
  have hlip : ∀ y ∈ closedBall b ‖z‖, ‖fderiv ℝ ρ y - fderiv ℝ ρ b‖ ≤ max (A : ℝ) 1 * ‖z‖ := by
    intro y hy
    have h2 := hA.norm_sub_le (hsub hy) hb'
    refine h2.trans (mul_le_mul (le_max_left _ _) ?_ (norm_nonneg _)
      (le_trans zero_le_one (le_max_right _ _)))
    rwa [← mem_closedBall_iff_norm]
  have := (convex_closedBall b ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (φ := fderiv ℝ ρ b) (f := ρ)
    (fun w _ ↦ (hρ.differentiable (by simp)).differentiableAt) hlip
    (mem_closedBall_self (norm_nonneg z)) (y := b + z) (by simp)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at this
  rwa [pow_two, ← mul_assoc]

/-- If the ball of centre `x` and radius `dist x b` is in `{ρ < 0}` and `ρ b = 0`, then `x` is on
the inner normal at `b`: otherwise some direction enters the ball and increases `ρ`. -/
private lemma eq_sub_smul_of_ball_subset {ρ : Rn n → ℝ} {A B W : ℝ} (hA0 : 0 < A)
    (hA : ∀ b z : Rn n, ‖b‖ ≤ B → ‖z‖ ≤ 1 → |ρ (b + z) - ρ b - fderiv ℝ ρ b z| ≤ A * ‖z‖ ^ 2)
    {x b ν : Rn n} (hbB : ‖b‖ ≤ B) (hρb : ρ b = 0) (hW : 0 < W) (hν1 : ‖ν‖ = 1)
    (hDν : ∀ z, fderiv ℝ ρ b z = W * inner ℝ ν z) {d : ℝ} (hbd : d = dist x b) (hd0 : 0 < d)
    (hsub : ball x d ⊆ {y | ρ y < 0}) : x = b - d • ν := by
  set u : Rn n := d⁻¹ • (b - x) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hd0, ← dist_eq_norm,
      dist_comm, ← hbd, inv_mul_cancel₀ hd0.ne']
  have hdu : d • u = b - x := by rw [hu, smul_inv_smul₀ hd0.ne']
  suffices h : ν = u by
    rw [h, hdu, sub_sub_cancel]
  by_contra hne
  have h1 : inner ℝ ν u < (1 : ℝ) := (inner_lt_one_iff_real_of_norm_eq_one hν1 hu1).2 hne
  set v : Rn n := ν - u with hv
  set η : ℝ := 1 - inner ℝ ν u with hη
  have : 0 < η := by linarith
  have hνv : inner ℝ ν v = η := by
    rw [hv, inner_sub_right, real_inner_self_eq_norm_sq, hν1, one_pow]
  have huv : inner ℝ u v = -η := by
    rw [hv, inner_sub_right, real_inner_self_eq_norm_sq, hu1, one_pow, real_inner_comm, hη]
    ring
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set t : ℝ := min (min (1 / ‖v‖) (d * η / ‖v‖ ^ 2)) (W * η / (2 * A * ‖v‖ ^ 2))
  have ht0 : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have ht1 : t * ‖v‖ ≤ 1 := (le_div_iff₀ hv0).1 ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t * ‖v‖ ^ 2 ≤ d * η :=
    (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t * (2 * A * ‖v‖ ^ 2) ≤ W * η :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have htv : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hmem : b + t • v ∈ ball x d := by
    rw [mem_ball_iff_norm, show b + t • v - x = d • u + t • v by rw [hdu]; abel]
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hd0.le two_ne_zero).1 ?_
    rw [norm_add_sq_real, norm_smul, htv, real_inner_smul_left, real_inner_smul_right, huv,
      hu1, Real.norm_eq_abs, abs_of_pos hd0]
    have h2 : t * (t * ‖v‖ ^ 2) ≤ t * (d * η) := mul_le_mul_of_nonneg_left ht2 ht0.le
    have h3 : 0 < t * (d * η) := by positivity
    nlinarith
  have hneg : ρ (b + t • v) < 0 := hsub hmem
  have h4 := (abs_le.1 (hA b (t • v) hbB (htv ▸ ht1))).1
  rw [hρb, sub_zero, htv, hDν, real_inner_smul_right, hνv] at h4
  have h5 : t * (t * (2 * A * ‖v‖ ^ 2)) ≤ t * (W * η) := mul_le_mul_of_nonneg_left ht3 ht0.le
  have h6 : 0 < t * (W * η) := by positivity
  nlinarith

/-- The tangent ball of small radius at a point `b` of `{ρ = 0}`, on the side of the inner normal,
is in `{ρ < 0}`. -/
private lemma ball_sub_smul_subset {ρ : Rn n → ℝ} {A B W c r : ℝ} (hA0 : 0 < A)
    (hA : ∀ b z : Rn n, ‖b‖ ≤ B → ‖z‖ ≤ 1 → |ρ (b + z) - ρ b - fderiv ℝ ρ b z| ≤ A * ‖z‖ ^ 2)
    {b ν : Rn n} (hbB : ‖b‖ ≤ B) (hρb : ρ b = 0) (hW : 0 < W) (hcW : c ≤ W) (hν1 : ‖ν‖ = 1)
    (hDν : ∀ z, fderiv ℝ ρ b z = W * inner ℝ ν z) (hr0 : 0 < r) (hr2 : r ≤ 1 / 2)
    (hr4 : r * (4 * A) ≤ c) : ball (b - r • ν) r ⊆ {y | ρ y < 0} := by
  intro y hy
  set z := y - b with hz
  have hy' : ‖z + r • ν‖ < r := by
    rw [mem_ball_iff_norm] at hy
    rwa [show z + r • ν = y - (b - r • ν) by rw [hz]; abel]
  have h1 : ‖z‖ ^ 2 + 2 * r * inner ℝ ν z < 0 := by
    have h2 := pow_lt_pow_left₀ hy' (norm_nonneg _) two_ne_zero
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hν1, mul_one, Real.norm_eq_abs,
      abs_of_pos hr0, real_inner_comm] at h2
    linarith
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero, inner_zero_right] at h1
    norm_num at h1
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  have hz1 : ‖z‖ ≤ 1 := by
    have h2 := norm_le_add_norm_add z (r • ν)
    rw [norm_smul, hν1, mul_one, Real.norm_eq_abs, abs_of_pos hr0] at h2
    linarith
  have h3 := (abs_le.1 (hA b z hbB hz1)).2
  rw [hρb, sub_zero, hDν, show b + z = y by rw [hz]; abel] at h3
  have h5 : W * (‖z‖ ^ 2 + 2 * r * inner ℝ ν z) < 0 := mul_neg_of_pos_of_neg hW h1
  have h6 : r * (4 * A) * ‖z‖ ^ 2 ≤ W * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hr4.trans hcW) hz2.le
  have h7 : 0 < r * A * ‖z‖ ^ 2 := by positivity
  have h8 : ρ y < 0 := by
    refine lt_of_mul_lt_mul_left (a := 2 * r) ?_ (by positivity)
    have h9 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * r)
    nlinarith
  exact h8

/-- A domain with smooth boundary contains, at each boundary point, a tangent ball of fixed
radius. -/
theorem IsSmoothConvexDomain.exists_interior_ball (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ω, ∃ a : Rn n, ball a r ⊆ Ω ∧ x ∈ ball a r ∧
      min r (infDist x Ωᶜ) ≤ r - dist x a := by
  obtain ⟨ρ, hρ, hΩρ, hgrad⟩ := hΩ.exists_defining
  have hρc : Continuous ρ := hρ.continuous
  have hΩo : IsOpen Ω := hΩ.isOpen
  -- the boundary is compact and the gradient does not vanish on it
  set S : Set (Rn n) := closure Ω ∩ {x | ρ x = 0}
  have hSc : IsCompact S :=
    hΩ.isBounded.isCompact_closure.inter_right (isClosed_eq hρc continuous_const)
  have hDc : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by simp)
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ b ∈ S, c ≤ ‖fderiv ℝ ρ b‖ := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨b, hb, hmin⟩ := hSc.exists_isMinOn h hDc.norm.continuousOn
    exact ⟨‖fderiv ℝ ρ b‖, norm_pos_iff.2 (hgrad b hb.2), fun x hx ↦ hmin hx⟩
  obtain ⟨B, hB⟩ := hΩ.isBounded.closure.exists_norm_le
  obtain ⟨A, hA1, hA⟩ := exists_taylor_bound hρ B
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA1
  set r : ℝ := min (1 / 2) (c / (4 * A))
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  refine ⟨r, hr0, fun x hx ↦ ?_⟩
  rcases Ωᶜ.eq_empty_or_nonempty with hcompl | hcompl
  · refine ⟨x, ?_, mem_ball_self hr0, ?_⟩
    · rw [compl_empty_iff.1 hcompl]
      exact subset_univ _
    · rw [dist_self, sub_zero]
      exact min_le_left _ _
  set d := infDist x Ωᶜ with hd
  rcases le_or_gt r d with hrd | hrd
  · refine ⟨x, (ball_subset_ball hrd).trans ball_infDist_compl_subset, mem_ball_self hr0, ?_⟩
    rw [dist_self, sub_zero]
    exact min_le_left _ _
  obtain ⟨b, hbc, hbcl, hbd, hb0⟩ := exists_nearest_compl hΩo hcompl hx
  rw [← hd] at hbd
  have hd0 : 0 < d := hbd ▸ hb0
  have hρb : ρ b = 0 := by
    refine le_antisymm ?_ ?_
    · have : closure Ω ⊆ {y | ρ y ≤ 0} :=
        closure_minimal (by rw [hΩρ]; exact fun y hy ↦ (show ρ y < 0 from hy).le)
          (isClosed_le hρc continuous_const)
      exact this hbcl
    · rw [hΩρ] at hbc
      exact not_lt.1 hbc
  have hbS : b ∈ S := ⟨hbcl, hρb⟩
  -- the outer normal at `b`
  set w : Rn n := (InnerProductSpace.toDual ℝ (Rn n)).symm (fderiv ℝ ρ b) with hw
  have hwD : ∀ z, fderiv ℝ ρ b z = inner ℝ w z := fun z ↦ by
    rw [hw, InnerProductSpace.toDual_symm_apply]
  have hwn : ‖w‖ = ‖fderiv ℝ ρ b‖ := LinearIsometryEquiv.norm_map _ _
  have hcw : c ≤ ‖w‖ := hwn ▸ hc b hbS
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hc0 hcw
  set ν : Rn n := ‖w‖⁻¹ • w with hν
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have hwν : w = ‖w‖ • ν := by rw [hν, smul_inv_smul₀ hw0.ne']
  have hDν : ∀ z, fderiv ℝ ρ b z = ‖w‖ * inner ℝ ν z := fun z ↦ by
    conv_lhs => rw [hwD, hwν]
    rw [real_inner_smul_left]
  have hbB : ‖b‖ ≤ B := hB b hbcl
  have hxb : x = b - d • ν := eq_sub_smul_of_ball_subset hA0 hA hbB hρb hw0 hν1 hDν hbd hd0
    (hΩρ ▸ ball_infDist_compl_subset)
  -- the tangent ball of radius `r`
  have hdist : dist x (b - r • ν) = r - d := by
    rw [dist_eq_norm, hxb, show b - d • ν - (b - r • ν) = (r - d) • ν by
      rw [sub_smul]; abel, norm_smul, hν1, mul_one, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hrd)]
  refine ⟨b - r • ν, ?_, ?_, ?_⟩
  · have hr4 : r * (4 * A) ≤ c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    exact (ball_sub_smul_subset hA0 hA hbB hρb hw0 hcw hν1 hDν hr0 (min_le_left _ _) hr4).trans
      hΩρ.ge
  · rw [mem_ball, hdist]
    linarith
  · rw [hdist]
    exact (min_le_right _ _).trans (by linarith)

/-- The complement of the domain is not empty. -/
theorem IsSmoothConvexDomain.compl_nonempty (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    Ωᶜ.Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [nonempty_compl]
  rintro rfl
  exact NormedSpace.unbounded_univ ℝ (Rn n) hΩ.isBounded

/-! ## The supporting half-space -/

/-- At the nearest boundary point of `x` the domain has a supporting hyperplane, orthogonal to the
segment from `x`. -/
private lemma exists_halfSpace (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {x : Rn n} (hx : x ∈ Ω) : ∃ b ν : Rn n, ‖ν‖ = 1 ∧ b ∈ closure Ω ∧ b ∉ Ω ∧
      x = b - infDist x Ωᶜ • ν ∧ ∀ y ∈ Ω, inner ℝ (y - b) ν ≤ (0 : ℝ) := by
  have hΩo := hΩ.isOpen
  have hne := hΩ.compl_nonempty hn
  have hd0 : 0 < infDist x Ωᶜ :=
    (hΩo.isClosed_compl.notMem_iff_infDist_pos hne).1 (not_not.2 hx)
  obtain ⟨b, hbc, hbcl, hbd, -⟩ := exists_nearest_compl hΩo hne hx
  set d := infDist x Ωᶜ
  have hball : ball x d ⊆ Ω := ball_infDist_compl_subset
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hΩ.convex hΩo hbc
  set w : Rn n := (InnerProductSpace.toDual ℝ (Rn n)).symm f
  have hw : ∀ z, f z = inner ℝ w z := fun z ↦ (InnerProductSpace.toDual_symm_apply ..).symm
  have hw0 : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun h ↦ ?_
    have := hf x hx
    rw [hw, hw, h, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  have hnorm : ‖b - x‖ = d := by rw [← dist_eq_norm, dist_comm, ← hbd]
  have hge : d * ‖w‖ ≤ inner ℝ w (b - x) := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    set t := max (a / ‖w‖) 0
    have htd : t < d := max_lt ((div_lt_iff₀ hw0).2 ha) hd0
    have ht0 : 0 ≤ t := le_max_right _ _
    have hy : x + t • ‖w‖⁻¹ • w ∈ Ω := by
      refine hball ?_
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hw0.ne', mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact htd
    have h1 := hf _ hy
    rw [hw, hw, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, pow_two, inv_mul_cancel_left₀ hw0.ne'] at h1
    have h2 : a ≤ t * ‖w‖ := (div_le_iff₀ hw0).1 (le_max_left _ _)
    rw [inner_sub_right]
    linarith
  have heq : inner ℝ w (b - x) = ‖w‖ * ‖b - x‖ :=
    le_antisymm (real_inner_le_norm _ _) (by rw [hnorm, mul_comm]; exact hge)
  rw [inner_eq_norm_mul_iff_real, hnorm] at heq
  set ν : Rn n := ‖w‖⁻¹ • w with hν
  have hbx : b - x = d • ν := by
    rw [hν, smul_comm, heq, inv_smul_smul₀ hw0.ne']
  refine ⟨b, ν, ?_, hbcl, hbc, ?_, fun y hy ↦ ?_⟩
  · rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  · rw [← hbx, sub_sub_cancel]
  · rw [hν, real_inner_smul_right, real_inner_comm, inner_sub_right, ← hw, ← hw]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (hf y hy).le)

/-- At a nearest boundary point of `x` the domain has a supporting half-space, orthogonal to the
segment from `x`, and the distance to the complement is at most the distance to the hyperplane. -/
theorem IsSmoothConvexDomain.exists_support_compl (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    {x : Rn n} (hx : x ∈ Ω) : ∃ b ν : Rn n, ‖ν‖ = 1 ∧ b ∈ frontier Ω ∧
      x = b - infDist x Ωᶜ • ν ∧ ∀ y ∈ Ω, infDist y Ωᶜ ≤ ⟪b - y, ν⟫ := by
  obtain ⟨b, ν, hν, hbcl, hbc, hxb, hhalf⟩ := exists_halfSpace hn hΩ hx
  refine ⟨b, ν, hν, ?_, hxb, fun y hy ↦ ?_⟩
  · rw [(hΩ.isOpen).frontier_eq]
    exact ⟨hbcl, hbc⟩
  have h0 : 0 ≤ ⟪b - y, ν⟫ := by
    have := hhalf y hy
    rw [← neg_sub, inner_neg_left] at this
    linarith
  refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
  rcases le_or_gt t 0 with ht0 | ht0
  · exact ht0.trans h0
  have hmem : y + t • ν ∈ Ω := by
    refine ball_infDist_compl_subset (x := y) (s := Ω) ?_
    rwa [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs,
      abs_of_pos ht0]
  have h1 := hhalf _ hmem
  rw [show y + t • ν - b = t • ν - (b - y) by abel, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hν] at h1
  linarith

/-- For the points of the domain, the distance to the boundary is the distance to the complement. -/
theorem IsSmoothConvexDomain.bdDist_eq (hΩ : IsSmoothConvexDomain Ω) {x : Rn n}
    (hx : x ∈ Ω) : bdDist Ω x = infDist x Ωᶜ := by
  rcases Ωᶜ.eq_empty_or_nonempty with h | h
  · rw [bdDist, h, compl_empty_iff.1 h, frontier_univ]
  obtain ⟨b, hb, hbcl, hbd, -⟩ := exists_nearest_compl hΩ.isOpen h hx
  have hsub : frontier Ω ⊆ Ωᶜ := by
    rw [hΩ.isOpen.frontier_eq]
    exact fun y hy ↦ hy.2
  have hbf : b ∈ frontier Ω := by
    rw [hΩ.isOpen.frontier_eq]
    exact ⟨hbcl, hb⟩
  refine le_antisymm ?_ (infDist_le_infDist_of_subset hsub ⟨b, hbf⟩)
  exact hbd ▸ infDist_le_dist_of_mem hbf

/-! ## Square roots -/

/-- The square root is Lipschitz away from zero. -/
theorem abs_sqrt_sub_sqrt_le_div {a b c : ℝ} (hc : 0 < c) (hca : c ≤ a) (hb : 0 ≤ b) :
    |√a - √b| ≤ |a - b| / √c := by
  have ha : 0 ≤ a := hc.le.trans hca
  rw [le_div_iff₀ (Real.sqrt_pos.2 hc), ← Real.abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt a b ha hb]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_le_of_nonneg (Real.sqrt_le_sqrt hca) (Real.sqrt_nonneg b)) (abs_nonneg _)

/-- If `a ≤ b + c²`, then `√a ≤ √b + c`. -/
theorem sqrt_le_sqrt_add {a b c : ℝ} (hc : 0 ≤ c) (h : a ≤ b + c ^ 2) : √a ≤ √b + c :=
  (Real.sqrt_le_sqrt h).trans <|
    (Real.sqrt_add_le_add_sqrt _ _).trans_eq (by rw [Real.sqrt_sq hc])

/-- The square root of a quarter. -/
private lemma sqrt_div_four {r : ℝ} (hr : 0 ≤ r) : √(r / 4) = √r / 2 := by
  rw [Real.sqrt_div hr, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-! ## Coordinates of a tangent ball

`b` is a boundary point, `ν` the exterior normal and `⟪b - y, ν⟫` the height of `y`. -/

/-- The distance from `y` to the centre of the tangent ball of radius `r`. -/
theorem sq_norm_sub_center (b y : Rn n) {ν : Rn n} (hν : ‖ν‖ = 1) (r : ℝ) :
    ‖y - (b - r • ν)‖ ^ 2 = (r - ⟪b - y, ν⟫) ^ 2 + (‖b - y‖ ^ 2 - ⟪b - y, ν⟫ ^ 2) := by
  rw [show y - (b - r • ν) = r • ν - (b - y) by abel, norm_sub_sq_real, norm_smul, hν,
    real_inner_smul_left, real_inner_comm, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- The distance from `y` to the point of the inner normal at depth `d`: it is at least the
component of `b - y` orthogonal to `ν`. -/
theorem sq_tangent_le_sq_norm (b y : Rn n) {ν : Rn n} (hν : ‖ν‖ = 1) (d : ℝ) :
    ‖b - y‖ ^ 2 - ⟪b - y, ν⟫ ^ 2 ≤ ‖y - (b - d • ν)‖ ^ 2 := by
  rw [sq_norm_sub_center b y hν]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Below half of the radius, the height exceeds the distance to the sphere at most by a quadratic
term in the distance to the normal. -/
theorem height_sub_le {b y ν : Rn n} (hν : ‖ν‖ = 1) {r d : ℝ} (hr : 0 < r)
    (hτ : ⟪b - y, ν⟫ ≤ r / 2) :
    ⟪b - y, ν⟫ - (r - ‖y - (b - r • ν)‖) ≤ 2 * ‖y - (b - d • ν)‖ ^ 2 / r := by
  have h1 := sq_norm_sub_center b y hν r
  have h2 := sq_tangent_le_sq_norm b y hν d
  set τ := ⟪b - y, ν⟫
  set m := ‖y - (b - r • ν)‖
  have hm : r - τ ≤ m := by
    refine (sq_le_sq₀ (by linarith) (norm_nonneg _)).1 ?_
    have h3 : 0 ≤ ‖b - y‖ ^ 2 - τ ^ 2 := by
      have h4 := abs_real_inner_le_norm (b - y) ν
      rw [hν, mul_one] at h4
      exact sub_nonneg.2 (sq_le_sq.2 (h4.trans_eq (abs_norm _).symm))
    linarith
  rw [le_div_iff₀ hr]
  have h5 : (m - (r - τ)) * r ≤ (m - (r - τ)) * (2 * (m + (r - τ))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- A point belongs to the tangent ball of radius `r` if and only if the square of its distance to
the normal line is less than `τ (2 r - τ)`, where `τ` is its height. -/
theorem mem_ball_sub_smul_iff {b z ν : Rn n} (hν : ‖ν‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    z ∈ ball (b - r • ν) r ↔
      ‖b - z‖ ^ 2 - ⟪b - z, ν⟫ ^ 2 < ⟪b - z, ν⟫ * (2 * r - ⟪b - z, ν⟫) := by
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr, sq_norm_sub_center b z hν r]
  constructor <;> intro h <;> nlinarith

/-! ## Heights -/

/-- The height of the point of the inner normal at depth `d` is `d`. -/
theorem inner_sub_of_eq {b ν x : Rn n} {d : ℝ} (hν : ‖ν‖ = 1) (hx : x = b - d • ν) :
    ⟪b - x, ν⟫ = d := by
  rw [hx, sub_sub_cancel, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
  ring

/-- The height is a Lipschitz function. -/
theorem inner_sub_le_add_dist {b ν : Rn n} (hν : ‖ν‖ = 1) (x y : Rn n) :
    ⟪b - y, ν⟫ ≤ ⟪b - x, ν⟫ + dist x y := by
  have h := real_inner_le_norm (x - y) ν
  rw [hν, mul_one, ← dist_eq_norm] at h
  rw [show b - y = (b - x) + (x - y) by abel, inner_add_left]
  linarith

/-- The square root is Lipschitz above a quarter of the radius. -/
theorem abs_sqrt_sub_sqrt_le_of_quarter {r u v δ : ℝ} (hr : 0 < r) (hu : r / 4 ≤ u) (hv : 0 ≤ v)
    (h : |u - v| ≤ δ) : |√u - √v| ≤ 2 / √r * δ := by
  have h1 := abs_sqrt_sub_sqrt_le_div (by positivity : (0 : ℝ) < r / 4) hu hv
  rw [sqrt_div_four hr.le, div_div_eq_mul_div] at h1
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, mul_comm 2]
  gcongr

/-- A bounded quantity is bounded by a multiple of a distance which is bounded from below. -/
theorem le_mul_of_quarter_le {r M δ : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (h : r / 4 ≤ δ) :
    M ≤ 4 * M / r * δ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  nlinarith

/-! ## The distance of a ball in terms of the distance to the sphere -/

/-- The function `s √(2 - s²)`, which is the height of the sphere as a function of the square root
`s` of the distance to the boundary of the unit ball, is `2`-Lipschitz on `[0, 1]`; on `[0, 1/2]`
it also increases distances. -/
theorem abs_mul_sqrt_two_sub_sq_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs1 : s ≤ 1)
    (ht1 : t ≤ 1) :
    |s * √(2 - s ^ 2) - t * √(2 - t ^ 2)| ≤ 2 * |s - t| ∧
      (s ≤ 1 / 2 → t ≤ 1 / 2 → |s - t| ≤ |s * √(2 - s ^ 2) - t * √(2 - t ^ 2)|) := by
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs hs1
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht ht1
  set u := √(2 - s ^ 2)
  set v := √(2 - t ^ 2)
  have hu : u ^ 2 = 2 - s ^ 2 := Real.sq_sqrt (by linarith)
  have hv : v ^ 2 = 2 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hu1 : 1 ≤ u := Real.le_sqrt_of_sq_le (by linarith)
  have hv1 : 1 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have hu2 : u ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have hv2 : v ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have key : |s * u - t * v| * (s * u + t * v) = |s - t| * ((s + t) * (2 - s ^ 2 - t ^ 2)) := by
    have h0 : (s * u - t * v) * (s * u + t * v) = (s - t) * ((s + t) * (2 - s ^ 2 - t ^ 2)) := by
      linear_combination s ^ 2 * hu - t ^ 2 * hv
    have h1 : 0 ≤ s * u + t * v := by positivity
    have h2 : 0 ≤ (s + t) * (2 - s ^ 2 - t ^ 2) := mul_nonneg (by linarith) (by linarith)
    have := congrArg abs h0
    rwa [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2] at this
  rcases (add_nonneg hs ht).eq_or_lt with h | h
  · obtain rfl : s = 0 := by linarith
    obtain rfl : t = 0 := by linarith
    simp
  have hlow : s + t ≤ s * u + t * v :=
    add_le_add (le_mul_of_one_le_right hs hu1) (le_mul_of_one_le_right ht hv1)
  have hpos : 0 < s * u + t * v := h.trans_le hlow
  constructor
  · refine le_of_mul_le_mul_right ?_ hpos
    rw [key]
    have h3 : (s + t) * (2 - s ^ 2 - t ^ 2) ≤ (s * u + t * v) * 2 :=
      mul_le_mul hlow (by linarith [sq_nonneg s, sq_nonneg t]) (by linarith) hpos.le
    have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (s - t))
    linarith
  · intro hsh hth
    refine le_of_mul_le_mul_right ?_ hpos
    rw [key]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h3 : s * u + t * v ≤ (s + t) * (3 / 2) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu2 hs) (mul_le_mul_of_nonneg_left hv2 ht)
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ h.le)
    nlinarith

/-- The height of the point of the sphere over the point of the unit ball that corresponds to `x`,
and its variation. -/
private lemma height_scaled_bounds {p x y : Rn n} {r : ℝ} (hr : 0 < r) (hx : x ∈ closedBall p r)
    (hy : y ∈ closedBall p r) :
    |height (r⁻¹ • (x - p)) - height (r⁻¹ • (y - p))| ≤
        2 / √r * |√(r - dist x p) - √(r - dist y p)| ∧
      |√(r - dist x p) - √(r - dist y p)| ≤
        2 / √r * dist x y + √r * |height (r⁻¹ • (x - p)) - height (r⁻¹ • (y - p))| := by
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  have key : ∀ z ∈ closedBall p r, height (r⁻¹ • (z - p)) =
      √(r - dist z p) / √r * √(2 - (√(r - dist z p) / √r) ^ 2) ∧
      √(r - dist z p) / √r ≤ 1 := by
    intro z hz
    rw [mem_closedBall] at hz
    have he : 0 ≤ r - dist z p := sub_nonneg.2 hz
    have hsq : (√(r - dist z p) / √r) ^ 2 = (r - dist z p) / r := by
      rw [div_pow, Real.sq_sqrt he, Real.sq_sqrt hr.le]
    have h1 : √(r - dist z p) / √r ≤ 1 :=
      (div_le_one hsr).2 (Real.sqrt_le_sqrt (by linarith [dist_nonneg (x := z) (y := p)]))
    refine ⟨?_, h1⟩
    rw [hsq, ← Real.sqrt_div he, ← Real.sqrt_mul (div_nonneg he hr.le), height, norm_smul,
      norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm]
    congr 1
    field_simp
    ring
  obtain ⟨hX, hX1⟩ := key x hx
  obtain ⟨hY, hY1⟩ := key y hy
  obtain ⟨h1, h2⟩ := abs_mul_sqrt_two_sub_sq_sub_le (by positivity) (by positivity) hX1 hY1
  rw [← hX, ← hY] at h1 h2
  have hdiff : |√(r - dist x p) / √r - √(r - dist y p) / √r| =
      |√(r - dist x p) - √(r - dist y p)| / √r := by
    rw [← sub_div, abs_div, abs_of_pos hsr]
  rw [hdiff] at h1 h2
  refine ⟨h1.trans_eq (by ring), ?_⟩
  rw [mem_closedBall] at hx hy
  have hlip : |(r - dist x p) - (r - dist y p)| ≤ dist x y := by
    rw [sub_sub_sub_cancel_left, dist_comm x y]
    exact abs_dist_sub_le y x p
  by_cases h : r - dist x p ≤ r / 4 ∧ r - dist y p ≤ r / 4
  · have hhalf : ∀ e : ℝ, e ≤ r / 4 → √e / √r ≤ 1 / 2 := fun e he ↦ by
      rw [div_le_iff₀ hsr]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hr.le]
      linarith
    have h3 := h2 (hhalf _ h.1) (hhalf _ h.2)
    rw [div_le_iff₀ hsr, mul_comm] at h3
    exact h3.trans (le_add_of_nonneg_left (by positivity))
  · have h3 : |√(r - dist x p) - √(r - dist y p)| ≤ dist x y / √(r / 4) := by
      rcases not_and_or.1 h with h | h
      · refine (abs_sqrt_sub_sqrt_le_div (by positivity) (not_le.1 h).le
          (sub_nonneg.2 hy)).trans ?_
        gcongr
      · rw [abs_sub_comm]
        refine (abs_sqrt_sub_sqrt_le_div (by positivity) (not_le.1 h).le
          (sub_nonneg.2 hx)).trans ?_
        rw [abs_sub_comm]
        gcongr
    rw [sqrt_div_four hr.le, div_div_eq_mul_div] at h3
    refine h3.trans (le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity))

/-- The affine map that sends the ball of centre `p` and radius `r` to the unit ball. -/
theorem inv_smul_sub_mem_closedBall {p y : Rn n} {r : ℝ} (hr : 0 < r) (hy : y ∈ closedBall p r) :
    r⁻¹ • (y - p) ∈ closedBall (0 : Rn n) 1 := by
  rw [mem_closedBall_iff_norm] at hy
  rwa [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_one₀ hr]

/-- In the ball of centre `p` and radius `r` the anisotropic distance is comparable to
`|x - y| + |√e x - √e y|`, where `e z = r - |z - p|` is the distance to the sphere. -/
theorem exists_ballDist_scaled_bounds {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ p x y : Rn n, x ∈ closedBall p r → y ∈ closedBall p r →
      ballDist (r⁻¹ • (x - p)) (r⁻¹ • (y - p)) ≤
          C * (dist x y + |√(r - dist x p) - √(r - dist y p)|) ∧
        dist x y + |√(r - dist x p) - √(r - dist y p)| ≤
          C * ballDist (r⁻¹ • (x - p)) (r⁻¹ • (y - p)) := by
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  refine ⟨2 / r + 4 / √r + r + 3 * √r, by positivity, fun p x y hx hy ↦ ?_⟩
  have hx' := inv_smul_sub_mem_closedBall hr hx
  have hy' := inv_smul_sub_mem_closedBall hr hy
  obtain ⟨h1, h2⟩ := height_scaled_bounds hr hx hy
  have hd : dist (r⁻¹ • (x - p)) (r⁻¹ • (y - p)) = dist x y / r := by
    rw [dist_smul₀, dist_sub_right, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_eq_div]
  have hA := dist_le_ballDist hx' hy'
  have hB := abs_height_sub_le hx' hy'
  have hc := (chord_bounds hx' hy').1
  rw [hd] at hA hc
  set σ := ballDist (r⁻¹ • (x - p)) (r⁻¹ • (y - p))
  set h := |height (r⁻¹ • (x - p)) - height (r⁻¹ • (y - p))| with hh
  set m := |√(r - dist x p) - √(r - dist y p)|
  have hσ : 0 ≤ σ := (ballDist_mem_Icc _ _).1
  have hD : 0 ≤ dist x y := dist_nonneg
  have hm : 0 ≤ m := abs_nonneg _
  have hh0 : 0 ≤ h := abs_nonneg _
  constructor
  · have h3 : 2 / Real.pi * σ ≤ dist x y / r + h := by
      refine (sq_le_sq₀ (mul_nonneg (by positivity) hσ) (by positivity)).1 (hc.trans ?_)
      rw [← sq_abs (height _ - height _), ← hh]
      have := mul_nonneg (div_nonneg hD hr.le) hh0
      nlinarith
    have h4 : σ ≤ 2 * (dist x y / r + h) := by
      have h5 : σ = Real.pi / 2 * (2 / Real.pi * σ) := by field_simp
      rw [h5]
      exact mul_le_mul (by linarith [Real.pi_le_four]) h3
        (mul_nonneg (by positivity) hσ) zero_le_two
    calc σ ≤ 2 * (dist x y / r + 2 / √r * m) := h4.trans (by gcongr)
      _ = 2 / r * dist x y + 4 / √r * m := by ring
      _ ≤ (2 / r + 4 / √r + r + 3 * √r) * dist x y +
          (2 / r + 4 / √r + r + 3 * √r) * m := by
        gcongr
        · linarith [show 0 ≤ 4 / √r by positivity]
        · linarith [show 0 ≤ 2 / r by positivity]
      _ = _ := by ring
  · have h3 : dist x y ≤ r * σ := by
      rw [div_le_iff₀ hr] at hA
      linarith
    have h4 : m ≤ 3 * √r * σ := by
      have h5 : 2 / √r * dist x y ≤ 2 * √r * σ := by
        refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
        field_simp
        rw [Real.sq_sqrt hr.le]
      have h6 : √r * h ≤ √r * σ := mul_le_mul_of_nonneg_left hB hsr.le
      linarith
    calc dist x y + m ≤ (r + 3 * √r) * σ := by linarith
      _ ≤ _ := by
        gcongr
        linarith [show 0 ≤ 2 / r + 4 / √r by positivity]

end PolyInterp
