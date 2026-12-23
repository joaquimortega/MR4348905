/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Domain.Geometry
public import PolyInterp.Ball.Volume

/-!
# Volumes of the anisotropic balls of a convex domain

The ball of radius `r` of the anisotropic distance has volume comparable to
`rⁿ (√d(x, ∂Ω) + r)` (Section 2.2 of the paper): it is comparable to a box of size `r` in the
tangent directions and `r (√d(x, ∂Ω) + r)` in the normal direction. See `blueprint/E_domain.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)}

/-- The size `kⁿ / (√d(x, ∂Ω) + 1 / k)` of the reproducing kernel on the diagonal. -/
def domainSize (Ω : Set (Rn n)) (k : ℕ) (x : Rn n) : ℝ :=
  (k : ℝ) ^ n / (√(bdDist Ω x) + 1 / k)

/-- The size is positive. -/
theorem domainSize_pos (Ω : Set (Rn n)) {k : ℕ} (hk : 1 ≤ k) (x : Rn n) :
    0 < domainSize Ω k x := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold domainSize
  positivity

/-- A ball of a distance on `S` is a subset of `S`. -/
private lemma distBall_subset (ρ : Rn n → Rn n → ℝ) (S : Set (Rn n)) (x : Rn n) (t : ℝ) :
    distBall ρ S x t ⊆ S := sep_subset _ _

/-- The volume of the balls of the anisotropic distance of the ball of centre `p` and radius `r`:
the estimate (3.8) for `a = 1 / 2`, scaled. -/
private lemma exists_volume_scaledDist_bounds (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ p x : Rn n, x ∈ closedBall p r → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      C⁻¹ * (ρ ^ n * (height (r⁻¹ • (x - p)) + ρ)) ≤
          volume.real {y ∈ closedBall p r | scaledDist p r x y < ρ} ∧
        volume.real {y ∈ closedBall p r | scaledDist p r x y < ρ} ≤
          C * (ρ ^ n * (height (r⁻¹ • (x - p)) + ρ)) := by
  obtain ⟨C, hC, h⟩ := exists_ballMeasure_distBall_bounds (n := n) (a := 1 / 2) hn (by norm_num)
  have hrn : 0 < r ^ n := pow_pos hr n
  refine ⟨C * (r ^ n + (r ^ n)⁻¹), by positivity, fun p x hx ρ hρ hρ1 ↦ ?_⟩
  set x' := r⁻¹ • (x - p) with hx'
  have hmem : x' ∈ closedBall (0 : Rn n) 1 := by
    rw [mem_closedBall_iff_norm] at hx
    rwa [mem_closedBall_zero_iff, hx', norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_le_one₀ hr]
  obtain ⟨h1, h2⟩ := h x' hmem ρ hρ (hρ1.trans (by linarith [Real.pi_gt_three]))
  set B := distBall ballDist (closedBall (0 : Rn n) 1) x' ρ with hB
  have hμ : (ballMeasure n (1 / 2)).real B = volume.real B := by
    have : ballMeasure n (1 / 2) = volume.restrict (closedBall 0 1) := by
      simp [ballMeasure]
    rw [this, measureReal_def, measureReal_def,
      Measure.restrict_eq_self _ (distBall_subset _ _ _ _)]
  have himg : {y ∈ closedBall p r | scaledDist p r x y < ρ} = p +ᵥ r • B := by
    ext y
    rw [mem_vadd_set_iff_neg_vadd_mem, mem_smul_set_iff_inv_smul_mem₀ hr.ne', vadd_eq_add,
      neg_add_eq_sub]
    refine and_congr ?_ Iff.rfl
    rw [mem_closedBall_iff_norm, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hr, inv_mul_le_one₀ hr]
  have hvol : volume.real {y ∈ closedBall p r | scaledDist p r x y < ρ} =
      r ^ n * volume.real B := by
    rw [himg, measureReal_def, measureReal_def, measure_vadd, Measure.addHaar_smul,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos hrn]
  rw [hμ, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h1 h2
  have hX : 0 ≤ ρ ^ n * (height x' + ρ) :=
    mul_nonneg (pow_nonneg hρ.le n) (add_nonneg (Real.sqrt_nonneg _) hρ.le)
  rw [hvol]
  constructor
  · have h3 : (C * (r ^ n + (r ^ n)⁻¹))⁻¹ ≤ r ^ n * C⁻¹ := by
      refine (inv_anti₀ (by positivity : 0 < C * (r ^ n)⁻¹)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hrn.le) hC.le)).trans_eq ?_
      rw [mul_inv, inv_inv, mul_comm]
    refine (mul_le_mul_of_nonneg_right h3 hX).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hrn.le
  · refine (mul_le_mul_of_nonneg_left h2 hrn.le).trans ?_
    rw [← mul_assoc, mul_comm (r ^ n) C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC.le) hX

/-- The height, in the ball of radius `r`, of a point at distance `r - m` from the centre is
comparable to `√(m / r)`. -/
private lemma height_scaled_mem_Icc {p x : Rn n} {r : ℝ} (hr : 0 < r) (hx : x ∈ closedBall p r) :
    √(r - dist x p) / √r ≤ height (r⁻¹ • (x - p)) ∧
      height (r⁻¹ • (x - p)) ≤ 2 * (√(r - dist x p) / √r) := by
  rw [mem_closedBall] at hx
  have he : 0 ≤ r - dist x p := sub_nonneg.2 hx
  set t := dist x p / r
  have ht0 : 0 ≤ t := div_nonneg dist_nonneg hr.le
  have ht1 : t ≤ 1 := (div_le_one hr).2 hx
  have h1 : √(r - dist x p) / √r = √(1 - t) := by
    rw [← Real.sqrt_div he, sub_div, div_self hr.ne']
  have h2 : height (r⁻¹ • (x - p)) = √(1 - t ^ 2) := by
    rw [height, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm,
      inv_mul_eq_div]
  rw [h1, h2]
  refine ⟨Real.sqrt_le_sqrt (by nlinarith), ?_⟩
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith

/-- The lower bound for the volume of the anisotropic balls, from an adapted ball. -/
private lemma exists_le_volume_distBall (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ω, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      c * (ρ ^ n * (√(bdDist Ω x) + ρ)) ≤ volume.real (distBall (modelDist Ω) Ω x ρ) := by
  obtain ⟨r, C, hr, hC, hada⟩ := hΩ.exists_isAdaptedBall hn
  obtain ⟨K, hK, hvol⟩ := exists_volume_scaledDist_bounds (n := n) hn hr
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  set D := diam (closure Ω)
  have : 0 ≤ D := diam_nonneg
  set C' := C + 1 with hC'
  set A := 1 + √D + √r + C'
  have hA0 : 0 < A := by positivity
  refine ⟨K⁻¹ * (C'⁻¹ ^ n * A⁻¹), by positivity, fun x hx ρ hρ hρ1 ↦ ?_⟩
  obtain ⟨p, hp⟩ := hada x hx
  have heq := hp.sub_dist_eq
  have hd0 : 0 ≤ bdDist Ω x := infDist_nonneg
  have hxp : x ∈ closedBall p r := by
    rw [mem_closedBall]
    have := le_min hr.le hd0
    linarith
  set ρ' := ρ / C' with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hρ'1 : ρ' ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h1 := (hvol p x hxp ρ' hρ'0 hρ'1).1
  set h := height (r⁻¹ • (x - p))
  -- the open ball has the same volume
  have h2 : volume.real {y ∈ closedBall p r | scaledDist p r x y < ρ'} ≤
      volume.real (distBall (modelDist Ω) Ω x ρ) := by
    have hfin : volume (distBall (modelDist Ω) Ω x ρ) ≠ ⊤ :=
      ((hΩ.isBounded.subset (distBall_subset _ _ _ _)).measure_lt_top).ne
    refine ENNReal.toReal_mono hfin (measure_mono_ae ?_)
    have hs : ∀ᵐ y : Rn n, y ∉ sphere p r := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume p r)
    filter_upwards [hs] with y hy h3
    have hyb : y ∈ ball p r := by
      rw [mem_ball]
      exact lt_of_le_of_ne h3.1 hy
    refine ⟨hp.subset hyb, (hp.modelDist_le y hyb).trans_lt ?_⟩
    have h4 : C' * ρ' = ρ := by rw [hρ', mul_div_cancel₀]; positivity
    have : 0 ≤ scaledDist p r x y := (ballDist_mem_Icc _ _).1
    calc C * scaledDist p r x y ≤ C * ρ' := mul_le_mul_of_nonneg_left h3.2.le hC.le
      _ < C' * ρ' := by rw [hC']; linarith
      _ = ρ := h4
  refine le_trans ?_ (h1.trans h2)
  have h3 : A⁻¹ * (√(bdDist Ω x) + ρ) ≤ h + ρ' := by
    rw [inv_mul_le_iff₀ hA0]
    have hh0 : 0 ≤ h := Real.sqrt_nonneg _
    have h4 : √(bdDist Ω x) ≤ A * h := by
      have h5 : √(min r (bdDist Ω x)) / √r ≤ h := heq ▸ (height_scaled_mem_Icc hr hxp).1
      rw [div_le_iff₀ hsr] at h5
      rcases le_total r (bdDist Ω x) with h6 | h6
      · rw [min_eq_left h6] at h5
        have h7 : 1 ≤ h := le_of_mul_le_mul_right (by rwa [one_mul]) hsr
        have hne : (frontier Ω).Nonempty := by
          have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          refine nonempty_frontier_iff.2 ⟨⟨x, hx⟩, fun h ↦ ?_⟩
          exact NormedSpace.unbounded_univ ℝ (Rn n) (h ▸ hΩ.isBounded)
        obtain ⟨b, hb⟩ := hne
        have hDx : bdDist Ω x ≤ D := (infDist_le_dist_of_mem hb).trans
          (dist_le_diam_of_mem hΩ.isBounded.closure (subset_closure hx)
            (frontier_subset_closure hb))
        have h8 : √D ≤ A := by
          have : 0 ≤ 1 + √r + C' := by positivity
          linarith
        exact (Real.sqrt_le_sqrt hDx).trans (h8.trans (le_mul_of_one_le_right hA0.le h7))
      · rw [min_eq_right h6] at h5
        refine h5.trans ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hh0
        have : 0 ≤ 1 + √D + C' := by positivity
        linarith
    have h5 : ρ ≤ A * ρ' := by
      have h6 : C' ≤ A := by
        have : 0 ≤ 1 + √D + √r := by positivity
        linarith
      have h7 : C' * ρ' = ρ := by rw [hρ', mul_div_cancel₀]; positivity
      exact h7 ▸ mul_le_mul_of_nonneg_right h6 hρ'0.le
    rw [mul_add]
    linarith
  have e : K⁻¹ * (C'⁻¹ ^ n * A⁻¹) * (ρ ^ n * (√(bdDist Ω x) + ρ)) =
      K⁻¹ * (ρ' ^ n * (A⁻¹ * (√(bdDist Ω x) + ρ))) := by
    rw [hρ', div_eq_inv_mul, mul_pow]
    ring
  rw [e]
  gcongr

/-- Moving a point of the anisotropic ball of `x` inwards by `9 ρ² / r`, along the normal at `x`,
gives a point of the tangent ball of `x` which is still at model distance `O(ρ)` from `x`. -/
private lemma shift_mem_ball {r ρ : ℝ} (hr : 0 < r) {x y b ν : Rn n} (hν : ‖ν‖ = 1)
    (hxb : x = b - bdDist Ω x • ν) (hρ : 0 < ρ) (hρ9 : ρ ≤ r / 9) (hxr : bdDist Ω x < r / 2)
    (hsub : ball (b - r • ν) r ⊆ Ω) (hsup : bdDist Ω y ≤ ⟪b - y, ν⟫)
    (hxy : modelDist Ω x y < ρ) :
    -((9 * ρ ^ 2 / r) • ν) + y ∈ ball (b - r • ν) r ∧
      modelDist Ω x (-((9 * ρ ^ 2 / r) • ν) + y) ≤ (3 + 3 / √r) * ρ := by
  set η := 9 * ρ ^ 2 / r with hη
  have hη0 : 0 < η := by positivity
  have hηρ : η ≤ ρ := by
    rw [hη, div_le_iff₀ hr]
    nlinarith
  set z := -(η • ν) + y with hz
  have hdxy : dist x y < ρ := (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hxy
  have hsxy : |√(bdDist Ω x) - √(bdDist Ω y)| < ρ :=
    (le_add_of_nonneg_left dist_nonneg).trans_lt hxy
  have hτz : ⟪b - z, ν⟫ = ⟪b - y, ν⟫ + η := by
    rw [show b - z = (b - y) + η • ν by rw [hz]; abel, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring
  have hτy : ⟪b - y, ν⟫ ≤ bdDist Ω x + dist x y :=
    inner_sub_of_eq hν hxb ▸ inner_sub_le_add_dist hν x y
  have hτy0 : 0 ≤ ⟪b - y, ν⟫ := le_trans infDist_nonneg hsup
  have horth : ‖b - z‖ ^ 2 - ⟪b - z, ν⟫ ^ 2 =
      ‖b - y‖ ^ 2 - ⟪b - y, ν⟫ ^ 2 := by
    rw [hτz, show b - z = (b - y) + η • ν by rw [hz]; abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, hν, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hs : ‖b - z‖ ^ 2 - ⟪b - z, ν⟫ ^ 2 ≤ ρ ^ 2 := by
    rw [horth]
    refine (sq_tangent_le_sq_norm (b) y hν (bdDist Ω x)).trans ?_
    rw [← hxb, ← dist_eq_norm, dist_comm]
    exact pow_le_pow_left₀ dist_nonneg hdxy.le 2
  have hzb : z ∈ ball (b - r • ν) r := by
    have h2 : η ≤ ⟪b - z, ν⟫ := by linarith
    have : ⟪b - z, ν⟫ ≤ r := by linarith
    have h5 : ρ ^ 2 < ⟪b - z, ν⟫ * (2 * r - ⟪b - z, ν⟫) := by
      have h6 : η * r = 9 * ρ ^ 2 := by
        rw [hη]
        field_simp
      have h7 : η * r ≤ ⟪b - z, ν⟫ * (2 * r - ⟪b - z, ν⟫) :=
        mul_le_mul h2 (by linarith) hr.le (hη0.le.trans h2)
      have : 0 < ρ ^ 2 := by positivity
      linarith
    rw [mem_ball, dist_eq_norm]
    refine (sq_lt_sq₀ (norm_nonneg _) hr.le).1 ?_
    rw [sq_norm_sub_center (b) z hν r]
    nlinarith
  have : z ∈ Ω := hsub hzb
  have hyz : dist y z = η := by
    rw [dist_eq_norm, hz, show y - (-(η • ν) + y) = η • ν by abel, norm_smul, hν, mul_one,
      Real.norm_eq_abs, abs_of_pos hη0]
  have hsyz : |√(bdDist Ω y) - √(bdDist Ω z)| ≤ 3 / √r * ρ := by
    have h1 := abs_sqrt_bdDist_sub_le Ω y z
    rw [hyz] at h1
    refine h1.trans_eq ?_
    rw [hη, Real.sqrt_div (by positivity), show (9 : ℝ) * ρ ^ 2 = (3 * ρ) ^ 2 by ring,
      Real.sqrt_sq (by positivity), div_mul_eq_mul_div]
  have hmod : modelDist Ω x z ≤ (3 + 3 / √r) * ρ := by
    have h1 : dist x z ≤ dist x y + η := hyz ▸ dist_triangle x y z
    have h2 := abs_sub_le (√(bdDist Ω x)) (√(bdDist Ω y)) (√(bdDist Ω z))
    rw [modelDist, add_mul]
    linarith
  exact ⟨hzb, hmod⟩

/-- The upper bound for the volume of the balls with small radius, centred near the boundary:
the translation by `-η ν` sends them into the anisotropic balls of the tangent ball. -/
private lemma exists_volume_distBall_le_near (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r c₀ C : ℝ, 0 < r ∧ 0 < c₀ ∧ 0 < C ∧ ∀ x ∈ Ω, ∀ ρ : ℝ, 0 < ρ → ρ < c₀ →
      bdDist Ω x < r / 2 →
      volume.real (distBall (modelDist Ω) Ω x ρ) ≤ C * (ρ ^ n * (√(bdDist Ω x) + ρ)) := by
  obtain ⟨r, C₁, b, ν, hr, hC₁, hdata, hada, -, -⟩ := hΩ.exists_frame hn
  obtain ⟨K, hK, hvol⟩ := exists_volume_scaledDist_bounds (n := n) hn hr
  have : 0 < √r := Real.sqrt_pos.2 hr
  set L := C₁ * (3 + 3 / √r) + 1
  have hL0 : 0 < L := by positivity
  set B := 2 / √r + 2 * L with hB
  have : 0 < B := by positivity
  refine ⟨r, min (r / 9) (1 / (2 * L)), K * (2 * L) ^ n * B, hr,
    lt_min (by positivity) (by positivity), by positivity, fun x hx ρ hρ hρc hxr ↦ ?_⟩
  have hρ9 : ρ ≤ r / 9 := (hρc.trans_le (min_le_left _ _)).le
  have hρL : 2 * L * ρ ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * L)).1 (hρc.trans_le (min_le_right _ _)).le
    linarith
  obtain ⟨hν, -, hxb, -, hsup⟩ := hdata x hx
  have hd0 : 0 ≤ bdDist Ω x := infDist_nonneg
  have hxr' : bdDist Ω x < r := by linarith
  have hp := hada x hx
  rw [ite_eq_left hxr'] at hp
  set p := b x - r • ν x
  have hdist : r - dist x p = bdDist Ω x := by
    rw [hp.sub_dist_eq, min_eq_right hxr'.le]
  have hxp : x ∈ closedBall p r := by
    rw [mem_closedBall]
    linarith
  set T := {z ∈ closedBall p r | scaledDist p r x z < 2 * L * ρ}
  have hsub : distBall (modelDist Ω) Ω x ρ ⊆ (fun y ↦ -((9 * ρ ^ 2 / r) • ν x) + y) ⁻¹' T := by
    rintro y ⟨hy, hxy⟩
    obtain ⟨hzb, hmod⟩ := shift_mem_ball hr hν hxb hρ hρ9 hxr hp.subset (hsup y hy) hxy
    set z := -((9 * ρ ^ 2 / r) • ν x) + y
    refine ⟨ball_subset_closedBall hzb, ?_⟩
    have h1 := (hp.scaledDist_le z hzb).trans (mul_le_mul_of_nonneg_left hmod hC₁.le)
    refine h1.trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) hρ
  have hTfin : volume T ≠ ⊤ :=
    ((isBounded_closedBall.subset (sep_subset _ _)).measure_lt_top).ne
  have h1 : volume.real (distBall (modelDist Ω) Ω x ρ) ≤ volume.real T := by
    refine ENNReal.toReal_mono hTfin ((measure_mono hsub).trans_eq ?_)
    exact measure_preimage_add volume _ T
  refine h1.trans ((hvol p x hxp (2 * L * ρ) (by positivity) hρL).2.trans ?_)
  have h2 : height (r⁻¹ • (x - p)) + 2 * L * ρ ≤ B * (√(bdDist Ω x) + ρ) := by
    have h3 := (height_scaled_mem_Icc hr hxp).2
    rw [hdist] at h3
    have h4 : 0 ≤ 2 / √r * ρ := by positivity
    have h5 : 0 ≤ 2 * L * √(bdDist Ω x) := by positivity
    have e : B * (√(bdDist Ω x) + ρ) =
        2 * (√(bdDist Ω x) / √r) + 2 / √r * ρ + 2 * L * √(bdDist Ω x) + 2 * L * ρ := by
      rw [hB]
      ring
    linarith
  rw [mul_pow]
  calc K * ((2 * L) ^ n * ρ ^ n * (height (r⁻¹ • (x - p)) + 2 * L * ρ))
      ≤ K * ((2 * L) ^ n * ρ ^ n * (B * (√(bdDist Ω x) + ρ))) := by gcongr
    _ = K * (2 * L) ^ n * B * (ρ ^ n * (√(bdDist Ω x) + ρ)) := by ring

/-- The upper bound for the volume of the anisotropic balls. -/
private lemma exists_volume_distBall_le (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω, ∀ ρ : ℝ, 0 < ρ →
      volume.real (distBall (modelDist Ω) Ω x ρ) ≤ C * (ρ ^ n * (√(bdDist Ω x) + ρ)) := by
  obtain ⟨r, c₀, C, hr, hc₀, hC, hnear⟩ := exists_volume_distBall_le_near hn hΩ
  set w := volume.real (ball (0 : Rn n) 1) with hω
  have hω0 : 0 ≤ w := measureReal_nonneg
  set m := min √(r / 2) c₀
  have hm0 : 0 < m := lt_min (Real.sqrt_pos.2 (by positivity)) hc₀
  refine ⟨C + w / m, by positivity, fun x hx ρ hρ ↦ ?_⟩
  have hX : 0 ≤ ρ ^ n * (√(bdDist Ω x) + ρ) := by positivity
  rw [add_mul]
  by_cases h : ρ < c₀ ∧ bdDist Ω x < r / 2
  · exact (hnear x hx ρ hρ h.1 h.2).trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hC.le hX))
  have h1 : volume.real (distBall (modelDist Ω) Ω x ρ) ≤ volume.real (ball x ρ) := by
    refine measureReal_mono (fun y hy ↦ ?_) measure_ball_lt_top.ne
    rw [mem_ball, dist_comm]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hy.2
  have h2 : volume.real (ball x ρ) = ρ ^ n * w := by
    rw [hω, measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume x hρ,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have h3 : m ≤ √(bdDist Ω x) + ρ := by
    rcases not_and_or.1 h with h | h
    · exact (min_le_right _ _).trans ((not_lt.1 h).trans
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
    · exact (min_le_left _ _).trans ((Real.sqrt_le_sqrt (not_lt.1 h)).trans
        (le_add_of_nonneg_right hρ.le))
  refine h1.trans (h2.trans_le ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
  refine le_trans ?_ (le_of_eq (mul_comm (ρ ^ n * (√(bdDist Ω x) + ρ)) w))
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (pow_nonneg hρ.le n)) hω0

/-- The volume of the anisotropic balls. -/
theorem IsSmoothConvexDomain.exists_volume_distBall_bounds (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ 1 →
      C⁻¹ * (r ^ n * (√(bdDist Ω x) + r)) ≤ volume.real (distBall (modelDist Ω) Ω x r) ∧
        volume.real (distBall (modelDist Ω) Ω x r) ≤ C * (r ^ n * (√(bdDist Ω x) + r)) := by
  obtain ⟨c, hc, hlow⟩ := exists_le_volume_distBall hn hΩ
  obtain ⟨C, hC, hup⟩ := exists_volume_distBall_le hn hΩ
  refine ⟨C + c⁻¹, by positivity, fun x hx r hr hr1 ↦ ?_⟩
  have hX : 0 ≤ r ^ n * (√(bdDist Ω x) + r) := by positivity
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hX) (hlow x hx r hr hr1)
    exact inv_le_of_inv_le₀ hc (le_add_of_nonneg_left hC.le)
  · exact (hup x hx r hr).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (inv_nonneg.2 hc.le)) hX)

/-- The size varies slowly. -/
private lemma domainSize_le_mul (Ω : Set (Rn n)) {k : ℕ} (hk : 1 ≤ k) (x y : Rn n) :
    domainSize Ω k y ≤ domainSize Ω k x * (1 + k * modelDist Ω x y) := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have hρ : 0 ≤ modelDist Ω x y := add_nonneg dist_nonneg (abs_nonneg _)
  have h1 : √(bdDist Ω x) ≤ √(bdDist Ω y) + modelDist Ω x y := by
    have h := (le_abs_self (√(bdDist Ω x) - √(bdDist Ω y))).trans
      (le_add_of_nonneg_left (dist_nonneg (x := x) (y := y)))
    rw [modelDist]
    linarith
  have h2 : √(bdDist Ω x) + 1 / k ≤ (√(bdDist Ω y) + 1 / k) * (1 + k * modelDist Ω x y) := by
    have e : (√(bdDist Ω y) + 1 / k) * (1 + k * modelDist Ω x y) = √(bdDist Ω y) + 1 / k +
        modelDist Ω x y + √(bdDist Ω y) * (k * modelDist Ω x y) := by
      field_simp
      ring
    have : 0 ≤ √(bdDist Ω y) * (k * modelDist Ω x y) := by positivity
    linarith
  rw [domainSize, domainSize, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left (h2.trans_eq (mul_comm _ _)) (by positivity)

/-- The upper bound for the measure of the balls of radius `R / k`, `R ≥ 1`. -/
private lemma exists_measure_distBall_le (hΩ : IsSmoothConvexDomain Ω) {C : ℝ} (hC : 0 < C)
    (hvol : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → t ≤ 1 →
      volume.real (distBall (modelDist Ω) Ω x t) ≤ C * (t ^ n * (√(bdDist Ω x) + t))) :
    ∃ C' Q : ℝ, 0 < C' ∧ 0 ≤ Q ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ω, ∀ R : ℝ, 1 ≤ R →
      (volume.restrict Ω) (distBall (modelDist Ω) Ω x (R / k)) ≤
        ENNReal.ofReal (C' * R ^ Q / domainSize Ω k x) := by
  set V := volume.real Ω
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨C + V, (n + 1 : ℕ), by positivity, Nat.cast_nonneg _, fun k hk x hx R hR ↦ ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR0 : 0 < R := one_pos.trans_le hR
  have hfin : volume (distBall (modelDist Ω) Ω x (R / k)) ≠ ⊤ :=
    ((hΩ.isBounded.subset (distBall_subset _ _ _ _)).measure_lt_top).ne
  rw [Measure.restrict_eq_self _ (distBall_subset _ _ _ _), ← ENNReal.ofReal_toReal hfin,
    ← measureReal_def, Real.rpow_natCast, div_eq_mul_inv ((C + V) * R ^ (n + 1)), domainSize,
    inv_div]
  refine ENNReal.ofReal_le_ofReal ?_
  have hX : 0 ≤ R ^ (n + 1) * ((√(bdDist Ω x) + 1 / k) / (k : ℝ) ^ n) := by positivity
  rw [add_mul, add_mul]
  rcases le_or_gt (R / k) 1 with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (by
      rw [mul_assoc]; exact mul_nonneg hV0 hX))
    refine (hvol x hx _ (by positivity) h).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have h1 : √(bdDist Ω x) + R / k ≤ R * (√(bdDist Ω x) + 1 / k) := by
      rw [mul_add, mul_one_div]
      exact add_le_add (le_mul_of_one_le_left (Real.sqrt_nonneg _) hR) le_rfl
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    rw [div_pow]
    ring
  · refine le_trans ?_ (le_add_of_nonneg_left (by
      rw [mul_assoc]; exact mul_nonneg hC.le hX))
    have h1 : volume.real (distBall (modelDist Ω) Ω x (R / k)) ≤ V :=
      measureReal_mono (distBall_subset _ _ _ _) hΩ.isBounded.measure_lt_top.ne
    refine h1.trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right hV0 ?_
    rw [← mul_div_assoc, one_le_div (by positivity)]
    have h2 : (k : ℝ) ≤ R := by
      have := (one_lt_div hk').1 h
      exact this.le
    have h3 : 1 ≤ R * (√(bdDist Ω x) + 1 / k) := by
      have h4 : 1 ≤ R * (1 / k) := by
        rw [mul_one_div, one_le_div hk']
        exact h2
      rw [mul_add]
      exact h4.trans (le_add_of_nonneg_left (mul_nonneg hR0.le (Real.sqrt_nonneg _)))
    calc (k : ℝ) ^ n ≤ R ^ n := pow_le_pow_left₀ hk'.le h2 n
      _ ≤ R ^ n * (R * (√(bdDist Ω x) + 1 / k)) :=
        le_mul_of_one_le_right (pow_nonneg hR0.le n) h3
      _ = _ := by ring

/-- A smooth convex domain with Lebesgue measure is a localized space. -/
theorem IsSmoothConvexDomain.isLocalized (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω) :
    IsLocalized Ω (modelDist Ω) (volume.restrict Ω) (domainSize Ω) := by
  obtain ⟨C, hC, hvol⟩ := hΩ.exists_volume_distBall_bounds hn
  have hbd : Continuous (bdDist Ω) := continuous_infDist_pt _
  have hfin : IsFiniteMeasure (volume.restrict Ω) := hΩ.isAdmissible.isFiniteMeasure
  have hreal : ∀ x, ∀ ρ : ℝ, (volume.restrict Ω) (distBall (modelDist Ω) Ω x ρ) =
      ENNReal.ofReal (volume.real (distBall (modelDist Ω) Ω x ρ)) := fun x ρ ↦ by
    rw [Measure.restrict_eq_self _ (distBall_subset _ _ _ _), measureReal_def,
      ENNReal.ofReal_toReal]
    exact ((hΩ.isBounded.subset (distBall_subset _ _ _ _)).measure_lt_top).ne
  have hinv : ∀ (k : ℕ) (x : Rn n), (domainSize Ω k x)⁻¹ =
      (√(bdDist Ω x) + 1 / k) / (k : ℝ) ^ n := fun k x ↦ inv_div _ _
  have hmod : Continuous fun p : Rn n × Rn n ↦ modelDist Ω p.1 p.2 := by
    unfold modelDist
    fun_prop
  refine
    { measurableSet := hΩ.isOpen.measurableSet
      measurable_dist := hmod.measurable
      measurable_size := fun k ↦ by
        unfold domainSize
        fun_prop
      isFiniteMeasure := hfin
      dist_self := fun x _ ↦ by simp [modelDist]
      dist_nonneg := fun x _ y _ ↦ add_nonneg dist_nonneg (abs_nonneg _)
      dist_comm := fun x _ y _ ↦ by rw [modelDist, modelDist, dist_comm, abs_sub_comm]
      dist_triangle := fun x _ y _ z _ ↦ by
        simp only [modelDist]
        linarith [dist_triangle x y z,
          abs_sub_le (√(bdDist Ω x)) (√(bdDist Ω y)) (√(bdDist Ω z))]
      size_pos := fun k hk x _ ↦ domainSize_pos Ω hk x
      exists_size_le := ?_
      exists_measure_le := ?_
      exists_le_measure := ?_ }
  · refine ⟨1, 1, one_pos, zero_le_one, fun k hk x _ y _ ↦ ?_⟩
    rw [Real.rpow_one, one_mul]
    exact domainSize_le_mul Ω hk x y
  · exact exists_measure_distBall_le hΩ hC fun x hx t ht ht1 ↦ (hvol x hx t ht ht1).2
  · intro ε hε
    set ε' := min ε 1
    have hε'0 : 0 < ε' := lt_min hε one_pos
    refine ⟨C⁻¹ * ε' ^ (n + 1), by positivity, fun k hk x hx ↦ ?_⟩
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hε1 : ε' / k ≤ 1 := (div_le_one hk').2 ((min_le_right _ _).trans hk1)
    have hsub : distBall (modelDist Ω) Ω x (ε' / k) ⊆ distBall (modelDist Ω) Ω x (ε / k) :=
      fun y hy ↦ ⟨hy.1, hy.2.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) hk'.le)⟩
    refine le_trans ?_ (measure_mono hsub)
    rw [hreal, div_eq_mul_inv, hinv]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hvol x hx _ (by positivity) hε1).1)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hC.le)
    have h1 : ε' * (√(bdDist Ω x) + 1 / k) ≤ √(bdDist Ω x) + ε' / k := by
      rw [mul_add, mul_one_div]
      exact add_le_add (mul_le_of_le_one_left (Real.sqrt_nonneg _) (min_le_right _ _)) le_rfl
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left h1 (pow_nonneg (div_nonneg hε'0.le hk'.le) n))
    rw [div_pow]
    ring

end PolyInterp
