/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Domain.Frame

/-!
# The geometry of a smooth convex domain

The model distance `|x - y| + |√d(x) - √d(y)|` of a smooth bounded convex domain, the adapted
balls in which it is comparable to the anisotropic distance of a ball, and the frame of nearest
boundary points and normals (Section 2.2 of the paper). The interior balls and the supporting
half-spaces are in `PolyInterp/Domain/Frame.lean`. See `blueprint/E_domain.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)}

/-- The distance from a point of the domain to the boundary is positive. -/
theorem IsSmoothConvexDomain.bdDist_pos (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) {x : Rn n}
    (hx : x ∈ Ω) : 0 < bdDist Ω x := by
  rw [hΩ.bdDist_eq hx]
  exact (hΩ.isOpen.isClosed_compl.notMem_iff_infDist_pos (hΩ.compl_nonempty hn)).1 (not_not.2 hx)

/-- The distance to the boundary is a Lipschitz function. -/
theorem abs_bdDist_sub_le (Ω : Set (Rn n)) (x y : Rn n) :
    |bdDist Ω x - bdDist Ω y| ≤ dist x y := by
  rw [← Real.dist_eq]
  simpa [bdDist] using (lipschitz_infDist_pt (frontier Ω)).dist_le_mul x y

/-- The square root of the distance to the boundary is Hölder continuous. -/
theorem abs_sqrt_bdDist_sub_le (Ω : Set (Rn n)) (x y : Rn n) :
    |√(bdDist Ω x) - √(bdDist Ω y)| ≤ √(dist x y) :=
  (Real.abs_sqrt_sub_sqrt_le _ _).trans (Real.sqrt_le_sqrt (abs_bdDist_sub_le Ω x y))

/-- The distance to the boundary is a continuous function. -/
theorem continuous_bdDist (Ω : Set (Rn n)) : Continuous (bdDist Ω) := continuous_infDist_pt _

/-- The boundary of the domain is not empty. -/
theorem IsSmoothConvexDomain.frontier_nonempty (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    (frontier Ω).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact nonempty_frontier_iff.2
    ⟨hΩ.nonempty, fun h ↦ NormedSpace.unbounded_univ ℝ (Rn n) (h ▸ hΩ.isBounded)⟩

/-- The distance to the boundary is bounded on the domain by the diameter of the domain. -/
theorem IsSmoothConvexDomain.bdDist_le_diam (hΩ : IsSmoothConvexDomain Ω) {x : Rn n}
    (hx : x ∈ Ω) : bdDist Ω x ≤ diam (closure Ω) := by
  rcases (frontier Ω).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · rw [bdDist, h, infDist_empty]
    exact diam_nonneg
  exact (infDist_le_dist_of_mem hb).trans
    (dist_le_diam_of_mem hΩ.isBounded.closure (subset_closure hx) (frontier_subset_closure hb))

/-- A ball contained in an open set bounds the distance to the boundary from below. -/
theorem sub_dist_le_bdDist (ho : IsOpen Ω) (hf : (frontier Ω).Nonempty) {p : Rn n}
    {R : ℝ} (hball : ball p R ⊆ Ω) (y : Rn n) : R - dist y p ≤ bdDist Ω y := by
  refine (le_infDist hf).2 fun z hz ↦ ?_
  rw [ho.frontier_eq] at hz
  have hz' : R ≤ dist z p := not_lt.1 fun h ↦ hz.2 (hball h)
  linarith [dist_triangle z y p, dist_comm y z]

/-! ### The model distance -/

/-- The model distance is nonnegative. -/
theorem modelDist_nonneg (Ω : Set (Rn n)) (x y : Rn n) : 0 ≤ modelDist Ω x y :=
  add_nonneg dist_nonneg (abs_nonneg _)

/-- The Euclidean distance is at most the model distance. -/
theorem dist_le_modelDist (Ω : Set (Rn n)) (x y : Rn n) : dist x y ≤ modelDist Ω x y :=
  le_add_of_nonneg_right (abs_nonneg _)

/-- The model distance from a point to itself is zero. -/
theorem modelDist_self (Ω : Set (Rn n)) (x : Rn n) : modelDist Ω x x = 0 := by
  simp [modelDist]

/-- The model distance is symmetric. -/
theorem modelDist_comm (Ω : Set (Rn n)) (x y : Rn n) : modelDist Ω x y = modelDist Ω y x := by
  rw [modelDist, modelDist, dist_comm, abs_sub_comm]

/-- The triangle inequality of the model distance. -/
theorem modelDist_triangle (Ω : Set (Rn n)) (x y z : Rn n) :
    modelDist Ω x z ≤ modelDist Ω x y + modelDist Ω y z := by
  simp only [modelDist]
  linarith [dist_triangle x y z,
    abs_sub_le (√(bdDist Ω x)) (√(bdDist Ω y)) (√(bdDist Ω z))]

/-- The model distance is a continuous function. -/
theorem continuous_modelDist (Ω : Set (Rn n)) :
    Continuous fun p : Rn n × Rn n ↦ modelDist Ω p.1 p.2 :=
  continuous_dist.add (((continuous_bdDist Ω).comp continuous_fst).sqrt.sub
    ((continuous_bdDist Ω).comp continuous_snd).sqrt).abs

/-- The model distance is an anisotropic distance. -/
theorem isAnisotropicDist_modelDist (Ω : Set (Rn n)) : IsAnisotropicDist Ω (modelDist Ω) :=
  ⟨1, one_pos, fun x _ y _ ↦ by simp⟩

/-- The supporting half-space at a boundary point nearest to `x`. -/
theorem IsSmoothConvexDomain.exists_support (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) {x : Rn n}
    (hx : x ∈ Ω) : ∃ b ν : Rn n, ‖ν‖ = 1 ∧ b ∈ frontier Ω ∧ x = b - bdDist Ω x • ν ∧
      ∀ y ∈ Ω, bdDist Ω y ≤ ⟪b - y, ν⟫ := by
  obtain ⟨b, ν, hν, hb, hxb, h⟩ := hΩ.exists_support_compl hn hx
  refine ⟨b, ν, hν, hb, ?_, fun y hy ↦ ?_⟩
  · rwa [hΩ.bdDist_eq hx]
  · rw [hΩ.bdDist_eq hy]
    exact h y hy

/-- Lebesgue measure on a smooth convex domain is admissible. -/
theorem IsSmoothConvexDomain.isAdmissible (hΩ : IsSmoothConvexDomain Ω) :
    IsAdmissible (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne
  refine isAdmissible_of_absolutelyContinuous (S := closure Ω) hΩ.isBounded.isCompact_closure
    ?_ hΩ.isOpen hΩ.nonempty Measure.AbsolutelyContinuous.rfl
  rw [Measure.restrict_apply isClosed_closure.measurableSet.compl]
  have : (closure Ω)ᶜ ∩ Ω = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hy.1 (subset_closure hy.2)
  rw [this, measure_empty]

/-- The open unit ball is a smooth convex domain. -/
theorem isSmoothConvexDomain_ball (n : ℕ) : IsSmoothConvexDomain (ball (0 : Rn n) 1) := by
  refine ⟨convex_ball _ _, isBounded_ball, ⟨0, mem_ball_self one_pos⟩,
    fun x ↦ ‖x‖ ^ 2 - 1, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, fun x hx ↦ ?_⟩
  · ext x
    rw [mem_ball_zero_iff, mem_ofPred_eq, sub_neg, sq_lt_one_iff₀ (norm_nonneg x)]
  · have hx1 : ‖x‖ ^ 2 = 1 := by linarith
    rw [fderiv_sub_const, fderiv_norm_sq_apply]
    intro h
    have := DFunLike.congr_fun h x
    simp [hx1] at this

/-- The anisotropic distance of the ball of centre `p` and radius `r`. -/
def scaledDist (p : Rn n) (r : ℝ) (x y : Rn n) : ℝ := ballDist (r⁻¹ • (x - p)) (r⁻¹ • (y - p))

/-- The scaled distance is nonnegative. -/
theorem scaledDist_nonneg (p : Rn n) (r : ℝ) (x y : Rn n) : 0 ≤ scaledDist p r x y :=
  (ballDist_mem_Icc _ _).1

/-- The ball of centre `p` and radius `r` in `Ω` is adapted to the point `x`: the distance from `x`
to its boundary is `min (r, d(x, ∂Ω))`, and in this ball the distances from `x`
for the anisotropic distances of the ball and of `Ω` are comparable, with constant `C`. When `x` is
near `∂Ω` the ball is tangent to `∂Ω` at the point nearest to `x`; the point `x` is on the axis. -/
structure IsAdaptedBall (Ω : Set (Rn n)) (r C : ℝ) (x p : Rn n) : Prop where
  subset : ball p r ⊆ Ω
  sub_dist_eq : r - dist x p = min r (bdDist Ω x)
  modelDist_le : ∀ y ∈ ball p r, modelDist Ω x y ≤ C * scaledDist p r x y
  scaledDist_le : ∀ y ∈ ball p r, scaledDist p r x y ≤ C * modelDist Ω x y

/-- A ball which is in the domain is at distance at least its radius from a supporting
hyperplane, measured from its centre. -/
private lemma le_inner_of_ball_subset {b ν c : Rn n} {r : ℝ} (hr : 0 < r) (hν : ‖ν‖ = 1)
    (h : ∀ y ∈ Ω, 0 ≤ ⟪b - y, ν⟫) (hball : ball c r ⊆ Ω) : r ≤ ⟪b - c, ν⟫ := by
  refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
  rcases le_or_gt t 0 with ht0 | ht0
  · exact ht0.trans (h c (hball (mem_ball_self hr)))
  have hmem : c + t • ν ∈ Ω := by
    refine hball ?_
    rwa [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs,
      abs_of_pos ht0]
  have h1 := h _ hmem
  rw [← sub_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν] at h1
  linarith

/-- The distance to the boundary of the centre of a ball in the domain is at least its radius. -/
private lemma le_bdDist_of_ball_subset (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) {y : Rn n}
    {e : ℝ} (h : ball y e ⊆ Ω) : e ≤ bdDist Ω y := by
  simpa using sub_dist_le_bdDist hΩ.isOpen (hΩ.frontier_nonempty hn) h y

/-- The distance from the point of the inner normal at depth `d` to the centre of the tangent
ball. -/
private lemma dist_tangent_center {b ν x : Rn n} {d r : ℝ} (hν : ‖ν‖ = 1) (hx : x = b - d • ν)
    (h : d ≤ r) : dist x (b - r • ν) = r - d := by
  rw [dist_eq_norm, hx, show b - d • ν - (b - r • ν) = (r - d) • ν by rw [sub_smul]; abel,
    norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h)]

/-- The criterion for adapted balls: it suffices to compare `√d` and `√e`, where `e` is the
distance to the boundary of the ball. -/
private lemma isAdaptedBall_of_bounds {r K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) {x p : Rn n}
    (hsub : ball p r ⊆ Ω) (heq : r - dist x p = min r (bdDist Ω x))
    (hσ : ∀ y ∈ ball p r,
      scaledDist p r x y ≤ K * (dist x y + |√(r - dist x p) - √(r - dist y p)|) ∧
        dist x y + |√(r - dist x p) - √(r - dist y p)| ≤ K * scaledDist p r x y)
    (h1 : ∀ y ∈ ball p r, |√(bdDist Ω x) - √(bdDist Ω y)| ≤
      A * (dist x y + |√(r - dist x p) - √(r - dist y p)|))
    (h2 : ∀ y ∈ ball p r, |√(r - dist x p) - √(r - dist y p)| ≤ A * modelDist Ω x y) :
    IsAdaptedBall Ω r (K * (1 + A)) x p := by
  refine ⟨hsub, heq, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h3 : modelDist Ω x y ≤
        (1 + A) * (dist x y + |√(r - dist x p) - √(r - dist y p)|) := by
      rw [modelDist]
      linarith [h1 y hy, abs_nonneg (√(r - dist x p) - √(r - dist y p)),
        mul_nonneg hA (dist_nonneg (x := x) (y := y))]
    refine h3.trans ((mul_le_mul_of_nonneg_left (hσ y hy).2 (by linarith)).trans_eq (by ring))
  · have h3 : dist x y + |√(r - dist x p) - √(r - dist y p)| ≤ (1 + A) * modelDist Ω x y := by
      have h4 : dist x y ≤ modelDist Ω x y := le_add_of_nonneg_right (abs_nonneg _)
      linarith [h2 y hy]
    exact (hσ y hy).1.trans ((mul_le_mul_of_nonneg_left h3 hK).trans_eq (by ring))

/-- Adapted balls centred at the points which are far from the boundary. -/
private lemma exists_isAdaptedBall_self (hΩ : IsSmoothConvexDomain Ω) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω, r ≤ bdDist Ω x → IsAdaptedBall Ω r C x x := by
  obtain ⟨K, hK, hσ⟩ := exists_ballDist_scaled_bounds (n := n) hr
  refine ⟨K * (1 + 1 / √r), by positivity, fun x hx hd ↦ ?_⟩
  have hsub : ball x r ⊆ Ω := by
    refine (ball_subset_ball (hd.trans_eq (hΩ.bdDist_eq hx))).trans ball_infDist_compl_subset
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  refine isAdaptedBall_of_bounds hK.le (by positivity) hsub
    (by rw [dist_self, sub_zero, min_eq_left hd])
    (fun y hy ↦ hσ x x y (mem_closedBall_self hr.le) (ball_subset_closedBall hy))
    (fun y _ ↦ ?_) (fun y hy ↦ ?_)
  · have h := abs_sqrt_sub_sqrt_le_div hr hd (b := bdDist Ω y) infDist_nonneg
    refine h.trans ((div_le_div_of_nonneg_right (abs_bdDist_sub_le Ω x y) hsr.le).trans ?_)
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hsr.le
  · rw [mem_ball] at hy
    rw [dist_self, sub_zero]
    have h := abs_sqrt_sub_sqrt_le_div hr le_rfl (b := r - dist y x) (by linarith)
    rw [sub_sub_cancel, abs_of_nonneg dist_nonneg] at h
    rw [dist_comm y x] at h ⊢
    refine h.trans ?_
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hsr.le

/-- Below half of the radius, the square root of the height exceeds `√e` at most by a multiple of
the distance to the point of the axis, `e` being the distance to the sphere. -/
private lemma sqrt_height_le_sqrt_ball {r d : ℝ} (hr : 0 < r) {x y b ν : Rn n} (hν : ‖ν‖ = 1)
    (hxb : x = b - d • ν) (h : ⟪b - y, ν⟫ ≤ r / 2) :
    √⟪b - y, ν⟫ ≤ √(r - dist y (b - r • ν)) + √(2 / r) * dist x y := by
  have h1 := height_sub_le (d := d) hν hr h
  rw [← dist_eq_norm, ← dist_eq_norm, ← hxb, dist_comm y x] at h1
  refine sqrt_le_sqrt_add (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
  linarith

/-- In the tangent ball, `√d` varies from a point of the axis at most as `|x - y| + |√e|`. -/
private lemma abs_sqrt_bdDist_le_ball {r D A : ℝ} (hr : 0 < r) {x y b ν : Rn n} (hν : ‖ν‖ = 1)
    (hxb : x = b - bdDist Ω x • ν)
    (hed : r - dist y (b - r • ν) ≤ bdDist Ω y) (hdτ : bdDist Ω y ≤ ⟪b - y, ν⟫)
    (hyD : bdDist Ω y ≤ D) (hA1 : 1 ≤ A) (hAc : √(2 / r) ≤ A) (hAh : 2 / √r ≤ A)
    (hAD : 4 * √D / r ≤ A) :
    |√(bdDist Ω x) - √(bdDist Ω y)| ≤
      A * (dist x y + |√(bdDist Ω x) - √(r - dist y (b - r • ν))|) := by
  have hτ := sqrt_height_le_sqrt_ball (y := y) hr hν hxb
  set e := r - dist y (b - r • ν)
  set d := bdDist Ω x
  set d' := bdDist Ω y
  have hd0 : 0 ≤ d := infDist_nonneg
  have hxy : 0 ≤ dist x y := dist_nonneg
  have away : d < r / 4 → r / 2 < ⟪b - y, ν⟫ → r / 4 ≤ dist x y := fun h1 h2 ↦ by
    have h3 := inner_sub_le_add_dist (b := b) hν x y
    rw [inner_sub_of_eq hν hxb] at h3
    linarith
  rw [abs_sub_le_iff]
  have hS : dist x y + |√d - √e| ≤ A * (dist x y + |√d - √e|) :=
    le_mul_of_one_le_left (by positivity) hA1
  constructor
  · rcases le_or_gt d' d with _ | h
    · have h1 : √d - √d' ≤ |√d - √e| :=
        (sub_le_sub_left (Real.sqrt_le_sqrt hed) _).trans (le_abs_self _)
      linarith
    · have := Real.sqrt_le_sqrt h.le
      exact (sub_nonpos.2 this).trans (by positivity)
  · rcases le_or_gt d' d with h | h
    · exact (sub_nonpos.2 (Real.sqrt_le_sqrt h)).trans (by positivity)
    have hm : 0 ≤ |√d - √e| := abs_nonneg _
    rcases le_or_gt ⟪b - y, ν⟫ (r / 2) with h1 | h1
    · have h2 : √d' ≤ √e + √(2 / r) * dist x y := (Real.sqrt_le_sqrt hdτ).trans (hτ h1)
      have h3 := neg_le_abs (√d - √e)
      have h4 := mul_le_mul_of_nonneg_right hAc hxy
      have h5 := le_mul_of_one_le_left hm hA1
      rw [mul_add]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm) (by linarith))
    rcases le_or_gt (r / 4) d with h2 | h2
    · refine (le_abs_self _).trans ?_
      rw [abs_sub_comm]
      have h4 := abs_bdDist_sub_le Ω x y
      refine (abs_sqrt_sub_sqrt_le_of_quarter hr h2 (le_trans hd0 h.le) h4).trans ?_
      exact mul_le_mul_of_nonneg_right hAh hxy
    · have h3 : √d' - √d ≤ √D :=
        (sub_le_self _ (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt hyD)
      exact h3.trans ((le_mul_of_quarter_le hr (Real.sqrt_nonneg _) (away h2 h1)).trans
        (mul_le_mul_of_nonneg_right hAD hxy))

/-- In the tangent ball, `√e` varies from a point of the axis at most as the model distance. -/
private lemma abs_sqrt_ball_le_modelDist {r A : ℝ} (hr : 0 < r) {x y b ν : Rn n} (hν : ‖ν‖ = 1)
    (hxb : x = b - bdDist Ω x • ν) (hxr : bdDist Ω x < r) (hy : y ∈ ball (b - r • ν) r)
    (hed : r - dist y (b - r • ν) ≤ bdDist Ω y) (hdτ : bdDist Ω y ≤ ⟪b - y, ν⟫)
    (hA1 : 1 ≤ A) (hAc : √(2 / r) ≤ A) (hAh : 2 / √r ≤ A) (hAr : 4 * √r / r ≤ A) :
    |√(bdDist Ω x) - √(r - dist y (b - r • ν))| ≤ A * modelDist Ω x y := by
  have he0 : 0 ≤ r - dist y (b - r • ν) := sub_nonneg.2 (mem_ball.1 hy).le
  have hτ := sqrt_height_le_sqrt_ball (y := y) hr hν hxb
  set e := r - dist y (b - r • ν) with he
  set d := bdDist Ω x
  set d' := bdDist Ω y
  have : 0 ≤ d := infDist_nonneg
  have hxy : 0 ≤ dist x y := dist_nonneg
  have away : d < r / 4 → r / 2 < ⟪b - y, ν⟫ → r / 4 ≤ dist x y := fun h1 h2 ↦ by
    have h3 := inner_sub_le_add_dist (b := b) hν x y
    rw [inner_sub_of_eq hν hxb] at h3
    linarith
  have hm : 0 ≤ |√d - √d'| := abs_nonneg _
  have hρ : modelDist Ω x y = dist x y + |√d - √d'| := rfl
  have hS : dist x y + |√d - √d'| ≤ A * modelDist Ω x y :=
    hρ ▸ le_mul_of_one_le_left (add_nonneg hxy hm) hA1
  have hxρ : dist x y ≤ modelDist Ω x y := hρ ▸ le_add_of_nonneg_right hm
  rw [abs_sub_le_iff]
  constructor
  · rcases le_or_gt d e with h | _
    · exact (sub_nonpos.2 (Real.sqrt_le_sqrt h)).trans
        (mul_nonneg (by linarith) (hxy.trans hxρ))
    rcases le_or_gt ⟪b - y, ν⟫ (r / 2) with h1 | h1
    · have h2 : √d' ≤ √e + √(2 / r) * dist x y := (Real.sqrt_le_sqrt hdτ).trans (hτ h1)
      have h3 := le_abs_self (√d - √d')
      have h4 : √(2 / r) * dist x y + |√d - √d'| ≤ A * modelDist Ω x y := by
        rw [hρ, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hAc hxy) (le_mul_of_one_le_left hm hA1)
      linarith
    rcases le_or_gt (r / 4) d with h2 | h2
    · have h3 : |d - e| ≤ dist x y := by
        have h4 : d = r - dist x (b - r • ν) := by
          rw [dist_tangent_center hν hxb hxr.le, sub_sub_cancel]
        rw [h4, he, sub_sub_sub_cancel_left, dist_comm x y]
        exact abs_dist_sub_le y x _
      refine (le_abs_self _).trans ((abs_sqrt_sub_sqrt_le_of_quarter hr h2 he0 h3).trans ?_)
      exact mul_le_mul hAh hxρ hxy (by linarith)
    · have h3 : √d - √e ≤ √r :=
        (sub_le_self _ (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt hxr.le)
      exact h3.trans ((le_mul_of_quarter_le hr (Real.sqrt_nonneg _) (away h2 h1)).trans
        (mul_le_mul hAr hxρ hxy (by linarith)))
  · rcases le_or_gt e d with h | _
    · exact (sub_nonpos.2 (Real.sqrt_le_sqrt h)).trans
        (mul_nonneg (by linarith) (hxy.trans hxρ))
    have h1 := Real.sqrt_le_sqrt hed
    have h2 := neg_le_abs (√d - √d')
    linarith

/-- Adapted balls tangent to the boundary at the points which are near it. -/
private lemma exists_isAdaptedBall_tangent (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) {r : ℝ}
    (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω, ∀ b ν : Rn n, ‖ν‖ = 1 → b ∈ frontier Ω →
      x = b - bdDist Ω x • ν → ball (b - r • ν) r ⊆ Ω → (∀ y ∈ Ω, bdDist Ω y ≤ ⟪b - y, ν⟫) →
      bdDist Ω x < r → IsAdaptedBall Ω r C x (b - r • ν) := by
  obtain ⟨K, hK, hσ⟩ := exists_ballDist_scaled_bounds (n := n) hr
  set D := diam (closure Ω)
  set A := 1 + √(2 / r) + 2 / √r + 4 * √D / r + 4 * √r / r
  have hA0 : 0 ≤ A := by positivity
  refine ⟨K * (1 + A), by positivity, fun x _ b ν hν _ hxb hball hsup hxr ↦ ?_⟩
  have hdist : dist x (b - r • ν) = r - bdDist Ω x := dist_tangent_center hν hxb hxr.le
  have hex : r - dist x (b - r • ν) = bdDist Ω x := by rw [hdist, sub_sub_cancel]
  have hD : ∀ z ∈ Ω, bdDist Ω z ≤ D := fun z hz ↦ hΩ.bdDist_le_diam hz
  have hed : ∀ y ∈ ball (b - r • ν) r, r - dist y (b - r • ν) ≤ bdDist Ω y := fun y hy ↦
    le_bdDist_of_ball_subset hn hΩ
      ((ball_subset_ball' (by linarith [mem_ball.1 hy])).trans hball)
  have h1 : 0 ≤ √(2 / r) := Real.sqrt_nonneg _
  have h2 : 0 ≤ 2 / √r := by positivity
  have h3 : 0 ≤ 4 * √D / r := by positivity
  have h4 : 0 ≤ 4 * √r / r := by positivity
  have hxmem : x ∈ closedBall (b - r • ν) r := by
    rw [mem_closedBall, hdist]
    exact sub_le_self _ infDist_nonneg
  refine isAdaptedBall_of_bounds hK.le hA0 hball (by rw [hex, min_eq_right hxr.le])
    (fun y hy ↦ hσ _ x y hxmem (ball_subset_closedBall hy)) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rw [hex]
    exact abs_sqrt_bdDist_le_ball (D := D) hr hν hxb (hed y hy) (hsup y (hball hy))
      (hD y (hball hy)) (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [hex]
    exact abs_sqrt_ball_le_modelDist hr hν hxb hxr hy (hed y hy) (hsup y (hball hy))
      (by linarith) (by linarith) (by linarith) (by linarith)

/-- The constant of an adapted ball may be increased. -/
private lemma IsAdaptedBall.mono {r C C' : ℝ} {x p : Rn n} (h : IsAdaptedBall Ω r C x p)
    (hC : C ≤ C') : IsAdaptedBall Ω r C' x p where
  subset := h.subset
  sub_dist_eq := h.sub_dist_eq
  modelDist_le y hy := (h.modelDist_le y hy).trans
    (mul_le_mul_of_nonneg_right hC (scaledDist_nonneg _ _ _ _))
  scaledDist_le y hy := (h.scaledDist_le y hy).trans
    (mul_le_mul_of_nonneg_right hC (modelDist_nonneg _ _ _))

/-- The tangent ball of fixed radius at the nearest boundary point is in the domain. -/
private lemma exists_tangent_ball (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ω, ∀ b ν : Rn n, ‖ν‖ = 1 → x = b - bdDist Ω x • ν →
      (∀ y ∈ Ω, bdDist Ω y ≤ ⟪b - y, ν⟫) → ball (b - r • ν) r ⊆ Ω := by
  obtain ⟨r, hr, hint⟩ := hΩ.exists_interior_ball
  refine ⟨r, hr, fun x hx b ν hν hxb hsup ↦ ?_⟩
  have hd0 : 0 ≤ bdDist Ω x := infDist_nonneg
  rcases le_or_gt r (bdDist Ω x) with h | h
  · have h1 : dist (b - r • ν) x = bdDist Ω x - r := by
      rw [dist_eq_norm, show b - r • ν - x = (bdDist Ω x - r) • ν by
        conv_lhs => arg 2; rw [hxb]
        rw [sub_smul]; abel, norm_smul, hν, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 h)]
    refine (ball_subset_ball' (le_of_eq ?_)).trans
      (ball_infDist_compl_subset (x := x) (s := Ω))
    rw [h1, ← hΩ.bdDist_eq hx]
    ring
  obtain ⟨a, ha, -, hmin⟩ := hint x hx
  rw [← hΩ.bdDist_eq hx, min_eq_right h.le] at hmin
  have h1 : r ≤ ⟪b - a, ν⟫ :=
    le_inner_of_ball_subset hr hν (fun y hy ↦ le_trans infDist_nonneg (hsup y hy)) ha
  have h2 : ‖b - a‖ ≤ r := by
    have h3 : dist b x = bdDist Ω x := by
      rw [dist_eq_norm, show b - x = bdDist Ω x • ν by
        conv_lhs => arg 2; rw [hxb]
        rw [sub_sub_cancel], norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonneg hd0]
    rw [← dist_eq_norm]
    linarith [dist_triangle b x a]
  have h3 : b - a = r • ν := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    refine le_antisymm ?_ (sq_nonneg _)
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hν, mul_one, Real.norm_eq_abs,
      abs_of_pos hr]
    nlinarith [norm_nonneg (b - a)]
  rwa [← h3, sub_sub_cancel]

/-- The exterior normal depends in a Lipschitz way on the point, near the boundary. -/
private lemma norm_normal_sub_le {r : ℝ} (hr : 0 < r) {x y b b' ν ν' : Rn n} (hν : ‖ν‖ = 1)
    (hν' : ‖ν'‖ = 1) (hxb : x = b - bdDist Ω x • ν) (hyb : y = b' - bdDist Ω y • ν')
    (h : r ≤ ⟪b' - (b - r • ν), ν'⟫) (h' : r ≤ ⟪b - (b' - r • ν'), ν⟫)
    (hxr : bdDist Ω x ≤ r / 2) : ‖ν - ν'‖ ≤ 4 / r * dist x y := by
  have h1 : r * ‖ν - ν'‖ ^ 2 ≤ ⟪b' - b, ν' - ν⟫ := by
    rw [sub_sub_eq_add_sub, add_sub_right_comm, inner_add_left, real_inner_smul_left] at h h'
    rw [show b - b' = -(b' - b) by abel, inner_neg_left, real_inner_comm ν ν'] at h'
    rw [inner_sub_right, norm_sub_sq_real, hν, hν']
    nlinarith
  have h2 : r * ‖ν - ν'‖ ≤ ‖b - b'‖ := by
    have h3 : ⟪b' - b, ν' - ν⟫ ≤ ‖b - b'‖ * ‖ν - ν'‖ := by
      rw [norm_sub_rev b, norm_sub_rev ν]
      exact real_inner_le_norm _ _
    rcases (norm_nonneg (ν - ν')).eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]
      exact norm_nonneg _
    refine le_of_mul_le_mul_right ?_ h4
    nlinarith
  have h3 : ‖b - b'‖ ≤ 2 * dist x y + bdDist Ω x * ‖ν - ν'‖ := by
    have e : b - b' = (x - y) + bdDist Ω x • (ν - ν') + (bdDist Ω x - bdDist Ω y) • ν' := by
      conv_rhs => arg 1; arg 1; rw [hxb, hyb]
      rw [← hxb, ← hyb, smul_sub, sub_smul]
      conv_lhs => rw [show b = x + bdDist Ω x • ν by
          conv_rhs => arg 1; rw [hxb]
          rw [sub_add_cancel],
        show b' = y + bdDist Ω y • ν' by
          conv_rhs => arg 1; rw [hyb]
          rw [sub_add_cancel]]
      abel
    have h4 : ‖bdDist Ω x • (ν - ν')‖ = bdDist Ω x * ‖ν - ν'‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ bdDist Ω x from infDist_nonneg)]
    have h5 : ‖(bdDist Ω x - bdDist Ω y) • ν'‖ ≤ dist x y := by
      rw [norm_smul, hν', mul_one, Real.norm_eq_abs]
      exact abs_bdDist_sub_le Ω x y
    rw [e]
    refine norm_add₃_le.trans ?_
    rw [← dist_eq_norm x y, h4]
    linarith
  have h4 := mul_le_mul_of_nonneg_right hxr (norm_nonneg (ν - ν'))
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  linarith

/-- Estimate (E1): near the boundary the square root of the height exceeds `√d` at most by a
multiple of the distance. -/
private lemma sqrt_height_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) {r : ℝ} (hr : 0 < r)
    {x y b ν : Rn n} (hν : ‖ν‖ = 1) (hxb : x = b - bdDist Ω x • ν) (hball : ball (b - r • ν) r ⊆ Ω)
    (hxr : bdDist Ω x < r / 4) (hxy : dist x y < r / 4) :
    √⟪b - y, ν⟫ ≤ √(bdDist Ω y) + √(2 / r) * dist x y := by
  have hτ : ⟪b - y, ν⟫ ≤ r / 2 := by
    have h := inner_sub_le_add_dist (b := b) hν x y
    rw [inner_sub_of_eq hν hxb] at h
    linarith
  rcases le_or_gt 0 (r - dist y (b - r • ν)) with _ | h3
  · have h4 : r - dist y (b - r • ν) ≤ bdDist Ω y :=
      le_bdDist_of_ball_subset hn hΩ ((ball_subset_ball' (by linarith)).trans hball)
    exact (sqrt_height_le_sqrt_ball hr hν hxb hτ).trans
      (add_le_add (Real.sqrt_le_sqrt h4) le_rfl)
  · have h1 := height_sub_le (d := bdDist Ω x) hν hr hτ
    rw [← dist_eq_norm, ← dist_eq_norm, ← hxb, dist_comm y x] at h1
    refine (sqrt_le_sqrt_add (by positivity) ?_).trans
      (add_le_add (by rw [Real.sqrt_zero]; exact Real.sqrt_nonneg _) le_rfl)
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
    linarith

/-- The point obtained by moving `y` inwards, along its normal, by `9 D² / r` belongs to the
tangent balls of `x` and of `y`. -/
private lemma mem_tangent_balls_of_shift {r D : ℝ} (hr : 0 < r) {x y b b' ν ν' : Rn n}
    (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) (hxb : x = b - bdDist Ω x • ν)
    (hyb : y = b' - bdDist Ω y • ν') (hsup : bdDist Ω y ≤ ⟪b - y, ν⟫) (hdy0 : 0 < bdDist Ω y)
    (hdy : bdDist Ω y ≤ bdDist Ω x + D) (hxy : dist x y ≤ D) (hD : 0 < D) (hD9 : D ≤ r / 9)
    (hνν : ‖ν - ν'‖ ≤ 1) (hxr : bdDist Ω x < r / 2) :
    y - (9 * D ^ 2 / r) • ν' ∈ ball (b - r • ν) r ∧
      y - (9 * D ^ 2 / r) • ν' ∈ ball (b' - r • ν') r ∧
      dist y (y - (9 * D ^ 2 / r) • ν') = 9 * D ^ 2 / r := by
  set η := 9 * D ^ 2 / r with hη
  have hη0 : 0 < η := by positivity
  have hηD : η ≤ D := by
    rw [hη, div_le_iff₀ hr]
    nlinarith
  set z := y - η • ν' with hz
  have hzy : dist y z = η := by
    rw [dist_eq_norm, hz, sub_sub_cancel, norm_smul, hν', mul_one, Real.norm_eq_abs,
      abs_of_pos hη0]
  refine ⟨?_, ?_, hzy⟩
  · have hτz : ⟪b - z, ν⟫ = ⟪b - y, ν⟫ + η * ⟪ν', ν⟫ := by
      rw [hz, sub_sub_eq_add_sub, add_sub_right_comm, inner_add_left, real_inner_smul_left]
    have hin : 1 / 2 ≤ ⟪ν', ν⟫ := by
      have h1 := norm_sub_sq_real (ν) (ν')
      rw [hν, hν', real_inner_comm] at h1
      nlinarith [norm_nonneg (ν - ν')]
    have hin1 : ⟪ν', ν⟫ ≤ 1 := by
      have h1 := real_inner_le_norm (ν') (ν)
      rwa [hν, hν', mul_one] at h1
    have hτy : ⟪b - y, ν⟫ ≤ bdDist Ω x + dist x y :=
      inner_sub_of_eq hν hxb ▸ inner_sub_le_add_dist hν x y
    have : 0 ≤ ⟪b - y, ν⟫ := hdy0.le.trans hsup
    have h1 : ‖b - z‖ ^ 2 - ⟪b - z, ν⟫ ^ 2 ≤ (2 * D) ^ 2 := by
      refine (sq_tangent_le_sq_norm (b) z hν (bdDist Ω x)).trans ?_
      rw [← hxb, ← dist_eq_norm]
      refine pow_le_pow_left₀ dist_nonneg ?_ 2
      linarith [dist_triangle z y x, dist_comm z y, dist_comm y x]
    have h2 : η / 2 ≤ ⟪b - z, ν⟫ := by
      rw [hτz]
      nlinarith
    have h4 : ⟪b - z, ν⟫ ≤ r := by
      rw [hτz]
      nlinarith
    have h5 : 4 * D ^ 2 < ⟪b - z, ν⟫ * (2 * r - ⟪b - z, ν⟫) := by
      have h6 : η / 2 * r = 9 * D ^ 2 / 2 := by
        rw [hη]
        field_simp
      have h7 : η / 2 * r ≤ ⟪b - z, ν⟫ * (2 * r - ⟪b - z, ν⟫) :=
        mul_le_mul h2 (by linarith) hr.le (le_trans (by positivity) h2)
      nlinarith
    exact (mem_ball_sub_smul_iff hν hr.le).2 ((h1.trans_eq (by ring)).trans_lt h5)
  · have e : z = b' - (bdDist Ω y + η) • ν' := by
      rw [hz]
      conv_lhs => arg 1; rw [hyb]
      rw [add_smul, sub_sub]
    rw [mem_ball, dist_comm, dist_eq_norm, e, show b' - r • ν' -
      (b' - (bdDist Ω y + η) • ν') = (bdDist Ω y + η - r) • ν' by
        rw [sub_smul _ r]; abel, norm_smul, hν', mul_one, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith

/-- The model distance between two points at the Euclidean distance `9 D² / r`. -/
theorem modelDist_le_of_dist_eq {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hD9 : D ≤ r / 9)
    {y z : Rn n} (h : dist y z = 9 * D ^ 2 / r) :
    modelDist Ω y z ≤ (1 + 3 / √r) * D := by
  have h1 := abs_sqrt_bdDist_sub_le Ω y z
  have h2 : √(9 * D ^ 2 / r) = 3 / √r * D := by
    rw [Real.sqrt_div (by positivity), show (9 : ℝ) * D ^ 2 = (3 * D) ^ 2 by ring,
      Real.sqrt_sq (by positivity), div_mul_eq_mul_div]
  have h4 : 9 * D ^ 2 / r ≤ 1 * D := by
    rw [one_mul, div_le_iff₀ hr]
    nlinarith
  rw [h, h2] at h1
  rw [modelDist, h, add_mul]
  exact add_le_add h4 h1

/-- The nearest boundary points `b x`, the exterior normals `ν x` and the tangent balls of radius
`r`, with the facts that are used later: the supporting half-spaces, the adapted balls, the
Lipschitz property of the normals, and the comparison of the distance to the tangent hyperplane
with the distance to the boundary (estimate (E1) of `blueprint/E_domain.md`). -/
theorem IsSmoothConvexDomain.exists_frame (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ (r C : ℝ) (b ν : Rn n → Rn n), 0 < r ∧ 0 < C ∧
      (∀ x ∈ Ω, ‖ν x‖ = 1 ∧ b x ∈ frontier Ω ∧ x = b x - bdDist Ω x • ν x ∧
        ball (b x - r • ν x) r ⊆ Ω ∧ ∀ y ∈ Ω, bdDist Ω y ≤ ⟪b x - y, ν x⟫) ∧
      (∀ x ∈ Ω, IsAdaptedBall Ω r C x (if bdDist Ω x < r then b x - r • ν x else x)) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, bdDist Ω x ≤ r / 2 → ‖ν x - ν y‖ ≤ C * dist x y) ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, bdDist Ω x < r / 4 → dist x y < r / 4 →
        √⟪b x - y, ν x⟫ ≤ √(bdDist Ω y) + C * dist x y := by
  obtain ⟨r, hr, htan⟩ := exists_tangent_ball hΩ
  obtain ⟨C₁, hC₁, hself⟩ := exists_isAdaptedBall_self hΩ hr
  obtain ⟨C₂, hC₂, htang⟩ := exists_isAdaptedBall_tangent hn hΩ hr
  have hsupp := fun x (hx : x ∈ Ω) ↦ hΩ.exists_support hn hx
  choose! b ν hν hb hxb hsup using hsupp
  have hball : ∀ x ∈ Ω, ball (b x - r • ν x) r ⊆ Ω := fun x hx ↦
    htan x hx _ _ (hν x hx) (hxb x hx) (hsup x hx)
  set C := C₁ + C₂ + 4 / r + √(2 / r)
  have h4 : 0 ≤ 4 / r := by positivity
  have h5 : 0 ≤ √(2 / r) := Real.sqrt_nonneg _
  refine ⟨r, C, b, ν, hr, by positivity, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx y hy hxr ↦ ?_,
    fun x hx y _ hxr hxy ↦ ?_⟩
  · exact ⟨hν x hx, hb x hx, hxb x hx, hball x hx, hsup x hx⟩
  · split_ifs with h
    · exact (htang x hx _ _ (hν x hx) (hb x hx) (hxb x hx) (hball x hx) (hsup x hx) h).mono
        (by linarith)
    · exact (hself x hx (not_lt.1 h)).mono (by linarith)
  · have key : ∀ u ∈ Ω, ∀ v ∈ Ω, r ≤ ⟪b v - (b u - r • ν u), ν v⟫ := fun u hu v hv ↦
      le_inner_of_ball_subset hr (hν v hv)
        (fun z hz ↦ le_trans infDist_nonneg (hsup v hv z hz)) (hball u hu)
    refine (norm_normal_sub_le hr (hν x hx) (hν y hy) (hxb x hx) (hxb y hy) (key x hx y hy)
      (key y hy x hx) hxr).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    linarith
  · refine (sqrt_height_le hn hΩ hr (hν x hx) (hxb x hx) (hball x hx) hxr hxy).trans ?_
    gcongr
    linarith

/-- There are adapted balls of a fixed radius at all the points of the domain. -/
theorem IsSmoothConvexDomain.exists_isAdaptedBall (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x ∈ Ω, ∃ p, IsAdaptedBall Ω r C x p := by
  obtain ⟨r, C, b, ν, hr, hC, -, hada, -, -⟩ := hΩ.exists_frame hn
  exact ⟨r, C, hr, hC, fun x hx ↦ ⟨_, hada x hx⟩⟩

/-- Two points of the domain which are near each other are joined through a point that belongs to
adapted balls of both. (The adapted ball of one of them may not contain the other: this
is a gap in the proof of Theorem 5 in the paper.) -/
theorem IsSmoothConvexDomain.exists_mem_adaptedBall (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r C δ : ℝ, 0 < r ∧ 0 < C ∧ 0 < δ ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, modelDist Ω x y ≤ δ →
      ∃ p q z, IsAdaptedBall Ω r C x p ∧ IsAdaptedBall Ω r C y q ∧ z ∈ ball p r ∧ z ∈ ball q r ∧
        modelDist Ω x z ≤ C * modelDist Ω x y ∧ modelDist Ω y z ≤ C * modelDist Ω x y := by
  obtain ⟨r, C, b, ν, hr, hC, hdata, hada, hnorm, -⟩ := hΩ.exists_frame hn
  set C' := C + 2 + 9 / r + 3 / √r
  have h9 : 0 ≤ 9 / r := by positivity
  have h3 : 0 ≤ 3 / √r := by positivity
  set δ := min (r / 9) (1 / (C + 1))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨r, C', δ, hr, by positivity, hδ0, fun x hx y hy hD ↦ ?_⟩
  set D := modelDist Ω x y with hDdef
  have hD0 : 0 ≤ D := modelDist_nonneg _ _ _
  have hxyD : dist x y ≤ D := le_add_of_nonneg_right (abs_nonneg _)
  have hD9 : D ≤ r / 9 := hD.trans (min_le_left _ _)
  have hDC : D * (C + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hD.trans (min_le_right _ _))
  have hCC : C ≤ C' := by linarith
  have h1C : 1 ≤ C' := by linarith
  -- the point `z = y` is good if it belongs to the adapted ball of `x`
  have easy : ∀ p q : Rn n, IsAdaptedBall Ω r C x p → IsAdaptedBall Ω r C y q → y ∈ ball p r →
      y ∈ ball q r → ∃ p q z, IsAdaptedBall Ω r C' x p ∧ IsAdaptedBall Ω r C' y q ∧
        z ∈ ball p r ∧ z ∈ ball q r ∧ modelDist Ω x z ≤ C' * D ∧ modelDist Ω y z ≤ C' * D := by
    intro p q hp hq h1 h2
    refine ⟨p, q, y, hp.mono hCC, hq.mono hCC, h1, h2, le_mul_of_one_le_left hD0 h1C, ?_⟩
    rw [modelDist_self]
    positivity
  have hself : ∀ (w p : Rn n), IsAdaptedBall Ω r C w p → w ∈ Ω → w ∈ ball p r := by
    intro w p h hw
    rw [mem_ball]
    have := lt_min hr (hΩ.bdDist_pos hn hw)
    rw [← h.sub_dist_eq] at this
    linarith
  have hyq := hself y _ (hada y hy) hy
  rcases le_or_gt (r / 2) (bdDist Ω x) with hxr | hxr
  · refine easy _ _ (hada x hx) (hada y hy) ?_ hyq
    have h1 := (hada x hx).sub_dist_eq
    have h2 : r / 2 ≤ min r (bdDist Ω x) := le_min (by linarith) hxr
    rw [mem_ball]
    linarith [dist_triangle y x ((if bdDist Ω x < r then b x - r • ν x else x)),
      dist_comm x y]
  rcases hD0.eq_or_lt with hD00 | hDpos
  · obtain rfl : x = y := dist_le_zero.1 (hD00 ▸ hxyD)
    exact easy _ _ (hada x hx) (hada x hx) hyq hyq
  obtain ⟨hνx, -, hxb, -, -⟩ := hdata x hx
  obtain ⟨hνy, -, hyb, -, -⟩ := hdata y hy
  obtain ⟨-, -, -, -, hsupx⟩ := hdata x hx
  have hdy : bdDist Ω y ≤ bdDist Ω x + D := by
    have := (abs_le.1 (abs_bdDist_sub_le Ω x y)).1
    linarith
  have hyr : bdDist Ω y < r := by linarith
  have hxr' : bdDist Ω x < r := by linarith
  have hp := hada x hx
  have hq := hada y hy
  rw [ite_eq_left hxr'] at hp
  rw [ite_eq_left hyr] at hq
  have hνν : ‖ν x - ν y‖ ≤ 1 := by
    refine (hnorm x hx y hy hxr.le).trans ((mul_le_mul_of_nonneg_left hxyD hC.le).trans ?_)
    linarith
  have hdy0 : 0 < bdDist Ω y := hΩ.bdDist_pos hn hy
  obtain ⟨hzp, hzq, hyz⟩ := mem_tangent_balls_of_shift hr hνx hνy hxb hyb (hsupx y hy) hdy0 hdy
    hxyD hDpos hD9 hνν hxr
  set z := y - (9 * D ^ 2 / r) • ν y
  have hyz := modelDist_le_of_dist_eq (Ω := Ω) hr hDpos.le hD9 hyz
  refine ⟨_, _, z, hp.mono hCC, hq.mono hCC, hzp, hzq, ?_,
    hyz.trans (mul_le_mul_of_nonneg_right (by linarith) hD0)⟩
  have htri : modelDist Ω x z ≤ D + modelDist Ω y z := modelDist_triangle Ω x y z
  refine htri.trans ((add_le_add le_rfl hyz).trans ?_)
  rw [show D + (1 + 3 / √r) * D = (2 + 3 / √r) * D by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) hD0

/-- A coordinate system in which `Ω` is in a fixed cube, tangent to `∂Ω` at a point nearest to `x`
(Figure 2 of the paper), and the first coordinate is the distance to the tangent hyperplane. The
distances from `x` to the faces of the cube orthogonal to the other axes are at least `1`. -/
theorem IsSmoothConvexDomain.exists_cube (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧ ∀ x ∈ Ω, ∃ (e : Rn n ≃ₗᵢ[ℝ] Rn n) (c : Rn n) (i₀ : Fin n),
      (∀ y ∈ Ω, ∀ i, e y i + c i ∈ Ioo (-L) L) ∧
      (∀ y ∈ Ω, bdDist Ω y ≤ L - (e y i₀ + c i₀) ∧
        |√(L - (e y i₀ + c i₀)) - √(bdDist Ω x)| ≤ C * modelDist Ω x y) ∧
      L - (e x i₀ + c i₀) = bdDist Ω x ∧ ∀ i ≠ i₀, |e x i + c i| ≤ L - 1 := by
  obtain ⟨r, C, b, ν, hr, hC, hdata, -, -, hE⟩ := hΩ.exists_frame hn
  have hcl := hΩ.isBounded.closure
  set D := diam (closure Ω)
  have hD0 : 0 ≤ D := diam_nonneg
  set A := C + 1 + 2 / √r + 4 * √D / r
  have h2 : 0 ≤ 2 / √r := by positivity
  have h4 : 0 ≤ 4 * √D / r := by positivity
  refine ⟨D + 1, A, by linarith, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨hν, hb, hxb, -, hsup⟩ := hdata x hx
  set i₀ : Fin n := ⟨0, hn⟩
  set e := (ℝ ∙ (ν x - EuclideanSpace.single i₀ (1 : ℝ)))ᗮ.reflection
  have heν : e (ν x) = EuclideanSpace.single i₀ (1 : ℝ) := by
    refine Submodule.reflection_sub ?_
    rw [hν, PiLp.norm_single, norm_one]
  have hei : ∀ y : Rn n, e y i₀ = ⟪y, ν x⟫ := fun y ↦ by
    rw [← e.inner_map_map, heν, EuclideanSpace.inner_single_right]
    simp
  set c : Rn n := WithLp.toLp 2 fun i ↦ if i = i₀ then D + 1 - ⟪b x, ν x⟫ else -(e x i)
  have hτ : ∀ y : Rn n, D + 1 - (e y i₀ + c i₀) = ⟪b x - y, ν x⟫ := fun y ↦ by
    have : c i₀ = D + 1 - ⟪b x, ν x⟫ := by simp [c]
    rw [this, hei, inner_sub_left]
    ring
  have hci : ∀ i ≠ i₀, ∀ y : Rn n, |e y i + c i| ≤ dist y x := fun i hi y ↦ by
    have : c i = -(e x i) := by simp [c, hi]
    rw [this, ← sub_eq_add_neg, ← e.dist_map y x, dist_eq_norm]
    exact PiLp.norm_apply_le (e y - e x) i
  have hτD : ∀ y ∈ Ω, ⟪b x - y, ν x⟫ ≤ D := fun y hy ↦ by
    have h := real_inner_le_norm (b x - y) (ν x)
    rw [hν, mul_one, ← dist_eq_norm] at h
    exact h.trans (dist_le_diam_of_mem hcl (frontier_subset_closure hb) (subset_closure hy))
  refine ⟨e, c, i₀, fun y hy i ↦ ?_, fun y hy ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · have h1 := hτ y
      have h3 := hτD y hy
      have h5 := (hΩ.bdDist_pos hn hy).trans_le (hsup y hy)
      constructor <;> linarith
    · have h1 := abs_le.1 ((hci i hi y).trans
        (dist_le_diam_of_mem hcl (subset_closure hy) (subset_closure hx)))
      constructor <;> linarith [h1.1, h1.2]
  · rw [hτ]
    refine ⟨hsup y hy, ?_⟩
    set τ := ⟪b x - y, ν x⟫ with hτdef
    have hxy : 0 ≤ dist x y := dist_nonneg
    have hρ : modelDist Ω x y = dist x y + |√(bdDist Ω x) - √(bdDist Ω y)| := rfl
    have hm : 0 ≤ |√(bdDist Ω x) - √(bdDist Ω y)| := abs_nonneg _
    have hρ0 : dist x y ≤ modelDist Ω x y := hρ ▸ le_add_of_nonneg_right hm
    have lin : ∀ M : ℝ, M ≤ A → |√τ - √(bdDist Ω x)| ≤ M * dist x y →
        |√τ - √(bdDist Ω x)| ≤ A * modelDist Ω x y := fun M hM h ↦
      h.trans (mul_le_mul hM hρ0 hxy (by positivity))
    have hτx : ⟪b x - x, ν x⟫ = bdDist Ω x := inner_sub_of_eq hν hxb
    rcases le_or_gt (r / 4) (bdDist Ω x) with hxr | hxr
    · have h5 : |bdDist Ω x - τ| ≤ dist x y := by
        rw [← hτx, hτdef, ← inner_sub_left, sub_sub_sub_cancel_left]
        refine (abs_real_inner_le_norm _ _).trans_eq ?_
        rw [hν, mul_one, ← dist_eq_norm, dist_comm]
      refine lin (2 / √r) (by linarith) ?_
      rw [abs_sub_comm]
      exact abs_sqrt_sub_sqrt_le_of_quarter hr hxr (le_trans infDist_nonneg (hsup y hy)) h5
    rcases le_or_gt (r / 4) (dist x y) with hfar | hnear
    · refine lin (4 * √D / r) (by linarith) ?_
      have h1 : |√τ - √(bdDist Ω x)| ≤ √D := by
        have hxD : bdDist Ω x ≤ D := hτx ▸ hτD x hx
        have h5 := Real.sqrt_le_sqrt (hτD y hy)
        have h6 := Real.sqrt_le_sqrt hxD
        rw [abs_sub_le_iff]
        constructor <;> linarith [Real.sqrt_nonneg τ, Real.sqrt_nonneg (bdDist Ω x)]
      refine h1.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      nlinarith [Real.sqrt_nonneg D]
    · have h1 := hE x hx y hy hxr hnear
      have h5 := Real.sqrt_le_sqrt (hsup y hy)
      have h6 : |√τ - √(bdDist Ω x)| ≤
          C * dist x y + |√(bdDist Ω x) - √(bdDist Ω y)| := by
        have h7 := abs_le.1 (le_refl |√(bdDist Ω x) - √(bdDist Ω y)|)
        have := mul_nonneg hC.le hxy
        rw [abs_sub_le_iff]
        constructor <;> linarith [h7.1, h7.2]
      refine h6.trans ?_
      have hA1 : 1 ≤ A := by linarith
      rw [hρ, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hxy)
        (le_mul_of_one_le_left hm hA1)
  · rw [hτ]
    exact inner_sub_of_eq hν hxb
  · have h1 := hci i hi x
    rw [dist_self] at h1
    linarith

end PolyInterp
