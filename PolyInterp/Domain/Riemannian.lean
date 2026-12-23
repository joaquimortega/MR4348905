/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Domain.Geometry

/-!
# The Riemannian distances of the paper

Section 2.2 of the paper constructs a Riemannian metric on `Ω`: near the boundary, the pullback of
the metric of a sphere that projects onto a tangent ball; in the core, the Euclidean metric; and a
partition of unity glues them. Here is the proof that its distance is an anisotropic distance
in the sense of `IsAnisotropicDist`. It is also proved that the distance `ρ` of the unit ball is
one. See `blueprint/F_riemannian.md`.

## Implementation notes

* On `Ω` the glued metric is `‖v‖² + W x * ⟪ν x, v⟫²`, where `ν x` is the exterior normal at a
  nearest boundary point and the weight `W = normalWeight` vanishes away from the boundary.
* Lower bound: `√d` is Lipschitz along a `C¹` curve of `Ω`, hence absolutely continuous, and its
  derivative is at most a constant times the speed everywhere. No subdivision of `[0, 1]` is needed.
* Upper bound: the cases on `d(x)` and `|x - y|` use the radius of `exists_frame`, which may be
  larger than the radius `r` of the metric.
* The concavity of `d` on `Ω` and the bound `R - |y - p| ≤ d(y)` for a ball `B(p, R) ⊆ Ω` are
  not among the statements of `Domain/Geometry`; they are proved here.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {Ω : Set (Rn n)}

/-! ### The distance to the boundary -/

/-- A ball contained in an open set bounds the distance to the boundary from below. -/
private theorem sub_dist_le_bdDist (ho : IsOpen Ω) (hf : (frontier Ω).Nonempty) {p : Rn n}
    {R : ℝ} (hball : ball p R ⊆ Ω) (y : Rn n) : R - dist y p ≤ bdDist Ω y := by
  refine (le_infDist hf).2 fun z hz ↦ ?_
  rw [ho.frontier_eq] at hz
  have hz' : R ≤ dist z p := not_lt.1 fun h ↦ hz.2 (hball h)
  linarith [dist_triangle z y p, dist_comm y z]

/-- The distance to the boundary is concave on a convex domain. -/
private theorem IsSmoothConvexDomain.concaveOn_bdDist (hΩ : IsSmoothConvexDomain Ω)
    (hf : (frontier Ω).Nonempty) : ConcaveOn ℝ Ω (bdDist Ω) := by
  refine ⟨hΩ.convex, fun x hx y hy a c ha hc hac ↦ ?_⟩
  have hball : ∀ z ∈ Ω, ball z (bdDist Ω z) ⊆ Ω := fun z hz ↦ by
    rw [hΩ.bdDist_eq hz]
    exact ball_infDist_compl_subset
  have hsub : ball (a • x + c • y) (a * bdDist Ω x + c * bdDist Ω y) ⊆ Ω := by
    intro w hw
    set S : ℝ := a * bdDist Ω x + c * bdDist Ω y with hS
    have hS0 : 0 < S := dist_nonneg.trans_lt hw
    set v : Rn n := S⁻¹ • (w - (a • x + c • y)) with hv
    have hv1 : ‖v‖ < 1 := by
      rw [hv, norm_smul, norm_inv, Real.norm_of_nonneg hS0.le, inv_mul_lt_one₀ hS0,
        ← dist_eq_norm]
      exact hw
    have hmem : ∀ z ∈ Ω, z + bdDist Ω z • v ∈ Ω := fun z hz ↦ by
      rcases (show 0 ≤ bdDist Ω z from infDist_nonneg).eq_or_lt with h | h
      · rwa [← h, zero_smul, add_zero]
      · refine hball z hz ?_
        rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg h.le]
        exact mul_lt_of_lt_one_right h hv1
    have hw' : a • (x + bdDist Ω x • v) + c • (y + bdDist Ω y • v) = w := by
      have e : S • v = w - (a • x + c • y) := by
        rw [hv, smul_inv_smul₀ hS0.ne']
      calc a • (x + bdDist Ω x • v) + c • (y + bdDist Ω y • v)
          = (a • x + c • y) + S • v := by rw [hS]; module
        _ = w := by rw [e]; abel
    exact hw' ▸ hΩ.convex (hmem x hx) (hmem y hy) ha hc hac
  have h := sub_dist_le_bdDist hΩ.isOpen hf hsub (a • x + c • y)
  simpa using h

/-- A function squeezed between two functions with the same derivative has this derivative. -/
private theorem hasFDerivAt_of_squeeze {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f L x) (hh : HasFDerivAt h L x)
    (h₁ : ∀ᶠ y in 𝓝 x, f y ≤ g y) (h₂ : ∀ᶠ y in 𝓝 x, g y ≤ h y) (e₁ : f x = g x)
    (e₂ : h x = g x) : HasFDerivAt g L x := by
  rw [hasFDerivAt_iff_isLittleO] at hf hh ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (hf.norm_left.add hh.norm_left)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  rw [one_mul, e₁, e₂, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [Real.norm_eq_abs]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [neg_abs_le (f y - g x - L (y - x)), abs_nonneg (h y - g x - L (y - x))]
  · linarith [le_abs_self (h y - g x - L (y - x)), abs_nonneg (f y - g x - L (y - x))]

/-- The gradient of the distance to the boundary is minus the exterior normal. -/
private theorem hasFDerivAt_bdDist (ho : IsOpen Ω) {x b ν : Rn n} {R : ℝ} (hx : x ∈ Ω)
    (hν : ‖ν‖ = 1) (hb : b ∈ frontier Ω) (hxb : x = b - bdDist Ω x • ν)
    (hball : ball (b - R • ν) R ⊆ Ω) (hsupp : ∀ y ∈ Ω, bdDist Ω y ≤ ⟪b - y, ν⟫)
    (hd : bdDist Ω x < R) : HasFDerivAt (bdDist Ω) (-innerSL ℝ ν) x := by
  set p : Rn n := b - R • ν with hp
  have hxp : x - p = (R - bdDist Ω x) • ν := by
    rw [sub_smul, hp]
    nth_rw 1 [hxb]
    abel
  have hR : 0 < R - bdDist Ω x := sub_pos.2 hd
  have hnorm : ‖x - p‖ = R - bdDist Ω x := by
    rw [hxp, norm_smul, hν, mul_one, Real.norm_of_nonneg hR.le]
  have hf : HasFDerivAt (fun y ↦ R - √(‖y - p‖ ^ 2)) (-innerSL ℝ ν) x := by
    have h1 : HasFDerivAt (fun y ↦ ‖y - p‖ ^ 2) (2 • innerSL ℝ (x - p)) x := by
      simpa using ((hasFDerivAt_id x).sub_const p).norm_sq
    have h2 := (h1.sqrt (by rw [hnorm]; positivity)).const_sub R
    refine h2.congr_fderiv ?_
    rw [Real.sqrt_sq (norm_nonneg _), hnorm, hxp, map_smul, two_nsmul, ← two_smul ℝ,
      smul_smul, smul_smul]
    congr 1
    rw [show 1 / (2 * (R - bdDist Ω x)) * 2 * (R - bdDist Ω x) = 1 by field_simp, one_smul]
  have hh : HasFDerivAt (fun y ↦ ⟪b - y, ν⟫) (-innerSL ℝ ν) x := by
    have e : (fun y ↦ ⟪b - y, ν⟫) = fun y ↦ ⟪b, ν⟫ - innerSL ℝ ν y := by
      funext y
      rw [inner_sub_left, innerSL_apply_apply, real_inner_comm y]
    rw [e]
    exact (innerSL ℝ ν).hasFDerivAt.const_sub _
  refine hasFDerivAt_of_squeeze hf hh (.of_forall fun y ↦ ?_) ?_ ?_ ?_
  · rw [Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm]
    exact sub_dist_le_bdDist ho ⟨b, hb⟩ hball y
  · filter_upwards [ho.mem_nhds hx] with y hy using hsupp y hy
  · rw [Real.sqrt_sq (norm_nonneg _), hnorm]
    ring
  · have e : b - x = bdDist Ω x • ν := by
      nth_rw 1 [hxb]
      abel
    rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring

/-! ### Curves -/

/-- The derivative of a function that varies less than a curve is at most the speed. -/
private theorem abs_deriv_le_norm_of_dist_le {f : ℝ → ℝ} {γ : ℝ → Rn n} {a θ : ℝ} {v : Rn n}
    (hf : HasDerivAt f a θ) (hγ : HasDerivAt γ v θ)
    (h : ∀ τ, |f τ - f θ| ≤ dist (γ τ) (γ θ)) : |a| ≤ ‖v‖ := by
  rw [hasDerivAt_iff_tendsto_slope] at hf hγ
  refine le_of_tendsto_of_tendsto' (by simpa only [Real.norm_eq_abs] using hf.norm) hγ.norm
    fun τ ↦ ?_
  rw [slope_def_module, slope_def_module, ← Real.norm_eq_abs, norm_smul, norm_smul,
    Real.norm_eq_abs (f τ - f θ),
    ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (h τ) (norm_nonneg _)

/-- The square root of the distance to the boundary is Lipschitz along a `C¹` curve in `Ω`. -/
private theorem IsSmoothConvexDomain.exists_lipschitzOnWith_sqrt_bdDist (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) {γ : ℝ → Rn n} (hγ : ContDiff ℝ 1 γ)
    (hmem : ∀ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ Ω) :
    ∃ K, LipschitzOnWith K (fun θ ↦ √(bdDist Ω (γ θ))) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  obtain ⟨K, hK⟩ := hγ.contDiffOn.exists_lipschitzOnWith (s := Icc (0 : ℝ) 1) one_ne_zero
    (convex_Icc 0 1) isCompact_Icc
  have hd : Continuous (bdDist Ω) := continuous_infDist_pt _
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hd.comp hγ.continuous).continuousOn
  set δ := bdDist Ω (γ θ₀)
  have hδ : 0 < δ := hΩ.bdDist_pos hn (hmem θ₀ hθ₀)
  refine ⟨Real.toNNReal (K / (2 * √δ)), LipschitzOnWith.of_dist_le_mul fun a ha c hc ↦ ?_⟩
  have h1 : δ ≤ bdDist Ω (γ a) := hmin ha
  have h2 : δ ≤ bdDist Ω (γ c) := hmin hc
  have h3 : |bdDist Ω (γ a) - bdDist Ω (γ c)| ≤ K * dist a c :=
    (abs_bdDist_sub_le Ω _ _).trans (hK.dist_le_mul a ha c hc)
  have h4 : |√(bdDist Ω (γ a)) - √(bdDist Ω (γ c))| * (2 * √δ)
      ≤ |bdDist Ω (γ a) - bdDist Ω (γ c)| := by
    have e : bdDist Ω (γ a) - bdDist Ω (γ c)
        = (√(bdDist Ω (γ a)) - √(bdDist Ω (γ c)))
          * (√(bdDist Ω (γ a)) + √(bdDist Ω (γ c))) := by
      linear_combination -(Real.sq_sqrt (hδ.le.trans h1)) + Real.sq_sqrt (hδ.le.trans h2)
    rw [e, abs_mul, abs_of_nonneg (show 0 ≤ √(bdDist Ω (γ a)) + √(bdDist Ω (γ c)) by
      positivity), two_mul]
    gcongr
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact h4.trans h3

/-- The integral of the absolute value of the derivative of a concave function. -/
private theorem exists_integral_abs_deriv_eq {u : ℝ → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (uIcc 0 1)) (hc : ConcaveOn ℝ (Icc 0 1) u) :
    ∃ m ∈ Icc (0 : ℝ) 1, ∫ θ in (0 : ℝ)..1, |deriv u θ| = 2 * u m - u 0 - u 1 := by
  have hcont : ContinuousOn u (Icc 0 1) := by
    simpa only [uIcc_of_le (zero_le_one (α := ℝ))] using hu.continuousOn
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
  refine ⟨m, hm, ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the function increases up to `m` and then decreases
  have hmono : MonotoneOn u (Icc 0 m) := fun a ha c hc' hac ↦ by
    have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.trans hm.2⟩
    have h := hc.ge_on_segment haI hm (z := c)
      (by rw [segment_eq_Icc (hac.trans hc'.2)]; exact ⟨hac, hc'.2⟩)
    rwa [min_eq_left (show u a ≤ u m from hmax haI)] at h
  have hanti : AntitoneOn u (Icc m 1) := fun a ha c hc' hac ↦ by
    have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hm.1.trans hc'.1, hc'.2⟩
    have h := hc.ge_on_segment hm hcI (z := a)
      (by rw [segment_eq_Icc (ha.1.trans hac)]; exact ⟨ha.1, hac⟩)
    rwa [min_eq_right (show u c ≤ u m from hmax hcI)] at h
  have hac : ∀ a ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1, AbsolutelyContinuousOnInterval u a c :=
    fun a ha c hc' ↦ (hu.mono (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
      (by rwa [uIcc_of_le zero_le_one]))).absolutelyContinuousOnInterval
  have hae : ∀ c : ℝ, ∀ᵐ θ : ℝ, θ ≠ c := fun c ↦ by
    simp [ae_iff, measure_singleton]
  have hleft : ∫ θ in (0 : ℝ)..m, |deriv u θ| = u m - u 0 := by
    rw [← (hac 0 h0 m hm).integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae m] with θ hθ hθI
    rw [uIoc_of_le hm.1] at hθI
    have hI : θ ∈ Ioo 0 m := ⟨hθI.1, lt_of_le_of_ne hθI.2 hθ⟩
    have h := (hmono.mono Ioo_subset_Icc_self).derivWithin_nonneg (x := θ)
    rw [derivWithin_of_isOpen isOpen_Ioo hI] at h
    exact abs_of_nonneg h
  have hright : ∫ θ in m..1, |deriv u θ| = u m - u 1 := by
    rw [← neg_sub, ← (hac m hm 1 h1).integral_deriv_eq_sub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae 1] with θ hθ hθI
    rw [uIoc_of_le hm.2] at hθI
    have hI : θ ∈ Ioo m 1 := ⟨hθI.1, lt_of_le_of_ne hθI.2 hθ⟩
    have h := (hanti.mono Ioo_subset_Icc_self).derivWithin_nonpos (x := θ)
    rw [derivWithin_of_isOpen isOpen_Ioo hI] at h
    exact abs_of_nonpos h
  have hint := (hac 0 h0 1 h1).intervalIntegrable_deriv.abs
  have hsub : ∀ a ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun θ ↦ |deriv u θ|) volume a c := fun a ha c hc' ↦
    hint.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
      (by rwa [uIcc_of_le zero_le_one]))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub 0 h0 m hm) (hsub m hm 1 h1),
    hleft, hright]
  ring

/-! ### The glued metric -/

/-- The weight of the normal direction in the glued metric. -/
private def normalWeight (Ω : Set (Rn n)) (r : ℝ) (χ : Rn n → ℝ) (x : Rn n) : ℝ :=
  χ x * ((r - bdDist Ω x) ^ 2 / (r ^ 2 - (r - bdDist Ω x) ^ 2))

/-- The data of the glued metric, with the facts on the normals `ν` that are used. -/
private structure IsGluing (Ω : Set (Rn n)) (r s t : ℝ) (χ : Rn n → ℝ) (ν : Rn n → Rn n) :
    Prop where
  t_pos : 0 < t
  t_le : t ≤ s
  s_lt : s < r
  cont : Continuous χ
  mem_Icc : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  eq_one : ∀ x ∈ Ω, bdDist Ω x ≤ t → χ x = 1
  eq_zero : ∀ x ∈ Ω, s ≤ bdDist Ω x → χ x = 0
  fderiv_eq : ∀ x ∈ Ω, bdDist Ω x < r → HasFDerivAt (bdDist Ω) (-innerSL ℝ (ν x)) x
  cont_normal : ∀ x ∈ Ω, bdDist Ω x < r → ContinuousWithinAt ν Ω x

variable {r s t : ℝ} {χ : Rn n → ℝ} {ν : Rn n → Rn n}

private theorem IsGluing.gluedMetric_eq (h : IsGluing Ω r s t χ ν) {x : Rn n} (hx : x ∈ Ω)
    (v : Rn n) : gluedMetric Ω r χ x v = ‖v‖ ^ 2 + normalWeight Ω r χ x * ⟪ν x, v⟫ ^ 2 := by
  rcases lt_or_ge (bdDist Ω x) r with hd | hd
  · rw [gluedMetric, normalWeight, (h.fderiv_eq x hx hd).fderiv, neg_apply, innerSL_apply_apply]
    ring
  · rw [gluedMetric, normalWeight, h.eq_zero x hx (h.s_lt.le.trans hd)]
    ring

private theorem IsGluing.normalWeight_nonneg (h : IsGluing Ω r s t χ ν) {x : Rn n}
    (hx : x ∈ Ω) : 0 ≤ normalWeight Ω r χ x := by
  rcases lt_or_ge (bdDist Ω x) s with hd | hd
  · have h0 : 0 ≤ bdDist Ω x := infDist_nonneg
    have := h.s_lt
    refine mul_nonneg (h.mem_Icc x).1 (div_nonneg (sq_nonneg _) ?_)
    nlinarith
  · simp [normalWeight, h.eq_zero x hx hd]

private theorem IsGluing.normalWeight_le (h : IsGluing Ω r s t χ ν) {x : Rn n}
    (hd0 : 0 < bdDist Ω x) (hd : bdDist Ω x < r) :
    normalWeight Ω r χ x ≤ r / bdDist Ω x := by
  set d := bdDist Ω x with hdd
  have hr : 0 < r := hd0.trans hd
  have hden : 0 < r ^ 2 - (r - d) ^ 2 := by nlinarith
  have hA : (r - d) ^ 2 / (r ^ 2 - (r - d) ^ 2) ≤ r / d := by
    rw [div_le_div_iff₀ hden hd0]
    nlinarith [mul_pos hd0 hr, mul_pos hd0 (sub_pos.2 hd)]
  rw [normalWeight, ← hdd]
  exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) hden.le) (h.mem_Icc x).2).trans hA

private theorem IsGluing.le_normalWeight (h : IsGluing Ω r s t χ ν) {x : Rn n} (hx : x ∈ Ω)
    (hd0 : 0 < bdDist Ω x) (hd : bdDist Ω x ≤ t) :
    (r - s) ^ 2 / (2 * r * bdDist Ω x) ≤ normalWeight Ω r χ x := by
  rw [normalWeight, h.eq_one x hx hd, one_mul]
  set d := bdDist Ω x
  have h1 := h.s_lt
  have h2 := h.t_le
  have hden : 0 < r ^ 2 - (r - d) ^ 2 := by nlinarith
  refine div_le_div₀ (sq_nonneg _) ?_ hden ?_
  · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · nlinarith

private theorem IsGluing.continuousOn (h : IsGluing Ω r s t χ ν) (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) {γ : ℝ → Rn n} (hγ : ContDiff ℝ 1 γ)
    (hmem : ∀ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ Ω) :
    ContinuousOn (fun θ ↦ √(gluedMetric Ω r χ (γ θ) (deriv γ θ))) (Icc 0 1) := by
  have hv : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hd : Continuous (bdDist Ω) := continuous_infDist_pt _
  refine ContinuousOn.sqrt (ContinuousOn.congr (f := fun θ ↦ ‖deriv γ θ‖ ^ 2 +
    normalWeight Ω r χ (γ θ) * ⟪ν (γ θ), deriv γ θ⟫ ^ 2) ?_
    fun θ hθ ↦ h.gluedMetric_eq (hmem θ hθ) _)
  refine (hv.norm.pow 2).continuousOn.add fun θ hθ ↦ ?_
  have hx := hmem θ hθ
  rcases lt_or_ge (bdDist Ω (γ θ)) r with hdr | hdr
  · have hd0 := hΩ.bdDist_pos hn hx
    have hW : ContinuousAt (normalWeight Ω r χ) (γ θ) := by
      refine h.cont.continuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      exact ne_of_gt (by nlinarith)
    have hν : ContinuousWithinAt (fun τ ↦ ν (γ τ)) (Icc 0 1) θ :=
      (h.cont_normal _ hx hdr).comp hγ.continuous.continuousWithinAt hmem
    exact (hW.comp hγ.continuous.continuousAt).continuousWithinAt.mul
      ((hν.inner hv.continuousWithinAt).pow 2)
  · have hev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] θ,
        normalWeight Ω r χ (γ τ) * ⟪ν (γ τ), deriv γ τ⟫ ^ 2 = 0 := by
      have hs : ∀ᶠ τ in 𝓝 θ, s < bdDist Ω (γ τ) :=
        (hd.comp hγ.continuous).continuousAt.eventually (lt_mem_nhds (h.s_lt.trans_le hdr))
      filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with τ hτ hτI
      simp [normalWeight, h.eq_zero _ (hmem τ hτI) hτ.le]
    exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin hθ)

/-- Along a curve, the square root of the distance to the boundary varies at most as the length. -/
private theorem IsGluing.abs_deriv_sqrt_le (h : IsGluing Ω r s t χ ν) (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) {γ : ℝ → Rn n} {θ : ℝ} (hγ : DifferentiableAt ℝ γ θ)
    (hx : γ θ ∈ Ω) :
    |deriv (fun τ ↦ √(bdDist Ω (γ τ))) θ|
      ≤ (√(r / 2) / (r - s) + 1 / (2 * √t)) * √(gluedMetric Ω r χ (γ θ) (deriv γ θ)) := by
  set u := fun τ ↦ √(bdDist Ω (γ τ))
  set G := gluedMetric Ω r χ (γ θ) (deriv γ θ) with hG
  have ht := h.t_pos
  have hrs : 0 < r - s := sub_pos.2 h.s_lt
  have hr : 0 < r := by linarith [h.t_le]
  have hGeq := h.gluedMetric_eq hx (deriv γ θ)
  rw [← hG] at hGeq
  have hW := h.normalWeight_nonneg hx
  have hvG : ‖deriv γ θ‖ ≤ √G := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hGeq]
    exact le_add_of_nonneg_right (mul_nonneg hW (sq_nonneg _))
  by_cases hdiff : DifferentiableAt ℝ u θ
  swap
  · rw [deriv_zero_of_not_differentiableAt hdiff, abs_zero]
    positivity
  have hd0 := hΩ.bdDist_pos hn hx
  have : 0 < u θ := Real.sqrt_pos.2 hd0
  have husq : u θ ^ 2 = bdDist Ω (γ θ) := Real.sq_sqrt hd0.le
  have hsq : HasDerivAt (fun τ ↦ bdDist Ω (γ τ)) (2 * u θ * deriv u θ) θ := by
    have e : (fun τ ↦ bdDist Ω (γ τ)) = fun τ ↦ u τ ^ 2 := by
      funext τ
      exact (Real.sq_sqrt infDist_nonneg).symm
    rw [e]
    have hpow := hdiff.hasDerivAt.fun_pow 2
    simpa using hpow
  rw [add_mul]
  rcases le_or_gt (bdDist Ω (γ θ)) t with hdt | hdt
  · -- near the boundary the normal term controls the derivative
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hdr : bdDist Ω (γ θ) < r := hdt.trans_lt (h.t_le.trans_lt h.s_lt)
    have hchain := (h.fderiv_eq _ hx hdr).comp_hasDerivAt θ hγ.hasDerivAt
    have e := hsq.unique hchain
    rw [neg_apply, innerSL_apply_apply] at e
    have e2 : ⟪ν (γ θ), deriv γ θ⟫ ^ 2 = 4 * bdDist Ω (γ θ) * deriv u θ ^ 2 := by
      rw [← neg_sq, ← e, ← husq]
      ring
    have h1 : (r - s) ^ 2 / (r / 2) * deriv u θ ^ 2 ≤ G := by
      have h2 := mul_le_mul_of_nonneg_right (h.le_normalWeight hx hd0 hdt)
        (sq_nonneg ⟪ν (γ θ), deriv γ θ⟫)
      have e3 : (r - s) ^ 2 / (2 * r * bdDist Ω (γ θ)) * ⟪ν (γ θ), deriv γ θ⟫ ^ 2
          = (r - s) ^ 2 / (r / 2) * deriv u θ ^ 2 := by
        rw [e2]
        field_simp
        ring
      rw [← e3, hGeq]
      exact h2.trans (le_add_of_nonneg_left (sq_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hrs, ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
    linarith
  · -- away from the boundary the Euclidean term does
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hle := abs_deriv_le_norm_of_dist_le hsq hγ.hasDerivAt
      fun τ ↦ abs_bdDist_sub_le Ω _ _
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * u θ)] at hle
    have htu : √t ≤ u θ := Real.sqrt_le_sqrt hdt.le
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans (hle.trans hvG)

/-- The lower bound: the model distance is at most a constant times the length. -/
private theorem IsGluing.modelDist_le (h : IsGluing Ω r s t χ ν) (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) {γ : ℝ → Rn n} (hγ : ContDiff ℝ 1 γ)
    (hmem : ∀ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ Ω) :
    modelDist Ω (γ 0) (γ 1) ≤ (1 + (√(r / 2) / (r - s) + 1 / (2 * √t)))
      * ∫ θ in (0 : ℝ)..1, √(gluedMetric Ω r χ (γ θ) (deriv γ θ)) := by
  set C := √(r / 2) / (r - s) + 1 / (2 * √t)
  set I := ∫ θ in (0 : ℝ)..1, √(gluedMetric Ω r χ (γ θ) (deriv γ θ)) with hI
  have : 0 < r - s := sub_pos.2 h.s_lt
  have : 0 < t := h.t_pos
  have hint : IntervalIntegrable (fun θ ↦ √(gluedMetric Ω r χ (γ θ) (deriv γ θ))) volume 0 1 :=
    (h.continuousOn hn hΩ hγ hmem).intervalIntegrable_of_Icc zero_le_one
  have hdiff : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hv : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have h1 : dist (γ 0) (γ 1) ≤ I := by
    rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_deriv_eq_sub
      (fun θ _ ↦ hdiff θ) (hv.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one (hv.norm.intervalIntegrable _ _) hint
        fun θ hθ ↦ Real.le_sqrt_of_sq_le ?_)
    rw [h.gluedMetric_eq (hmem θ hθ)]
    exact le_add_of_nonneg_right (mul_nonneg (h.normalWeight_nonneg (hmem θ hθ)) (sq_nonneg _))
  have h2 : |√(bdDist Ω (γ 0)) - √(bdDist Ω (γ 1))| ≤ C * I := by
    obtain ⟨K, hK⟩ := hΩ.exists_lipschitzOnWith_sqrt_bdDist hn hγ hmem
    rw [abs_sub_comm, ← hK.absolutelyContinuousOnInterval.integral_deriv_eq_sub,
      ← Real.norm_eq_abs, hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (.of_forall fun θ hθ ↦ ?_) (hint.const_mul C)
    exact h.abs_deriv_sqrt_le hn hΩ (hdiff θ) (hmem θ (Ioc_subset_Icc_self hθ))
  rw [modelDist, add_mul, one_mul]
  exact add_le_add h1 h2

/-- The length of a segment is at most its Euclidean length plus the variation of `√d`. -/
private theorem IsGluing.exists_integral_segment_le (h : IsGluing Ω r s t χ ν) (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) (hf : (frontier Ω).Nonempty) {x y : Rn n} (hx : x ∈ Ω)
    (hy : y ∈ Ω) :
    ∃ m ∈ Icc (0 : ℝ) 1,
      (∫ θ in (0 : ℝ)..1, √(gluedMetric Ω r χ (AffineMap.lineMap x y θ)
          (deriv (AffineMap.lineMap x y : ℝ → Rn n) θ)))
        ≤ dist x y + 2 * √r * (2 * √(bdDist Ω (AffineMap.lineMap x y m))
          - √(bdDist Ω x) - √(bdDist Ω y)) := by
  set γ : ℝ → Rn n := ⇑(AffineMap.lineMap (k := ℝ) x y) with hγdef
  set u := fun θ ↦ √(bdDist Ω (γ θ))
  have hγ : ContDiff ℝ 1 γ := by
    have e : γ = fun θ : ℝ ↦ θ • (y - x) + x := by
      funext θ
      simp [hγdef, AffineMap.lineMap_apply_module']
    rw [e]
    fun_prop
  have hmem : ∀ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ Ω := fun θ hθ ↦ hΩ.convex.lineMap_mem hx hy hθ
  have hv : ∀ θ, deriv γ θ = y - x := fun θ ↦ AffineMap.hasDerivAt_lineMap.deriv
  obtain ⟨K, hK⟩ := hΩ.exists_lipschitzOnWith_sqrt_bdDist hn hγ hmem
  have hconc : ConcaveOn ℝ (Icc 0 1) u := by
    have hd : ConcaveOn ℝ (Icc 0 1) fun θ ↦ bdDist Ω (γ θ) :=
      ((hΩ.concaveOn_bdDist hf).comp_affineMap (AffineMap.lineMap x y)).subset
        (fun θ hθ ↦ hmem θ hθ) (convex_Icc 0 1)
    refine ⟨convex_Icc 0 1, fun a ha c hc p q hp hq hpq ↦ ?_⟩
    refine le_trans ?_ (Real.sqrt_le_sqrt (hd.2 ha hc hp hq hpq))
    exact Real.strictConcaveOn_sqrt.concaveOn.2 (show 0 ≤ bdDist Ω (γ a) from infDist_nonneg)
      (show 0 ≤ bdDist Ω (γ c) from infDist_nonneg) hp hq hpq
  obtain ⟨m, hm, hvar⟩ := exists_integral_abs_deriv_eq hK hconc
  refine ⟨m, hm, ?_⟩
  have hac := hK.absolutelyContinuousOnInterval
  have hint : IntervalIntegrable (fun θ ↦ 2 * √r * |deriv u θ|) volume 0 1 :=
    hac.intervalIntegrable_deriv.abs.const_mul _
  have hpt : ∀ θ ∈ Icc (0 : ℝ) 1,
      √(gluedMetric Ω r χ (γ θ) (deriv γ θ)) ≤ dist x y + 2 * √r * |deriv u θ| := by
    intro θ hθ
    have hxθ := hmem θ hθ
    have hnorm : ‖y - x‖ = dist x y := by rw [dist_comm, dist_eq_norm]
    have : 0 ≤ normalWeight Ω r χ (γ θ) := h.normalWeight_nonneg hxθ
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [h.gluedMetric_eq hxθ, hv, hnorm]
    suffices hs : normalWeight Ω r χ (γ θ) * ⟪ν (γ θ), y - x⟫ ^ 2 ≤ (2 * √r * |deriv u θ|) ^ 2 by
      have := mul_nonneg (dist_nonneg (x := x) (y := y))
        (show 0 ≤ 2 * √r * |deriv u θ| by positivity)
      rw [add_sq]
      linarith
    rcases lt_or_ge (bdDist Ω (γ θ)) s with hds | hds
    swap
    · simp [normalWeight, h.eq_zero _ hxθ hds, sq_nonneg]
    have hd0 := hΩ.bdDist_pos hn hxθ
    have hdr := hds.trans h.s_lt
    have hr : 0 < r := hd0.trans hdr
    have hchain := (h.fderiv_eq _ hxθ hdr).comp_hasDerivAt θ
      (hγ.differentiable one_ne_zero θ).hasDerivAt
    rw [neg_apply, innerSL_apply_apply, hv] at hchain
    have hdu : deriv u θ = -⟪ν (γ θ), y - x⟫ / (2 * u θ) := (hchain.sqrt hd0.ne').deriv
    have hu0 : 0 < u θ := Real.sqrt_pos.2 hd0
    have husq : u θ ^ 2 = bdDist Ω (γ θ) := Real.sq_sqrt hd0.le
    have e : ⟪ν (γ θ), y - x⟫ ^ 2 = 4 * bdDist Ω (γ θ) * deriv u θ ^ 2 := by
      rw [hdu, ← husq]
      field_simp
      ring
    refine (mul_le_mul_of_nonneg_right (h.normalWeight_le hd0 hdr) (sq_nonneg _)).trans_eq ?_
    rw [e, mul_pow, mul_pow, Real.sq_sqrt hr.le, sq_abs]
    field_simp
    ring
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((h.continuousOn hn hΩ hγ hmem).intervalIntegrable_of_Icc zero_le_one)
    (intervalIntegrable_const.add hint) hpt).trans_eq ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const_mul, hvar]
  simp [hγdef]

/-- Along a segment, `√d` does not rise much above its values at the end points. -/
private theorem IsSmoothConvexDomain.exists_sqrt_bdDist_segment_le (hΩ : IsSmoothConvexDomain Ω)
    {R C : ℝ} {b ν : Rn n → Rn n} (hR : 0 < R) (hC : 0 < C)
    (hframe : ∀ x ∈ Ω, x = b x - bdDist Ω x • ν x ∧ ‖ν x‖ = 1 ∧
      ∀ y ∈ Ω, bdDist Ω y ≤ ⟪b x - y, ν x⟫)
    (hE1 : ∀ x ∈ Ω, ∀ y ∈ Ω, bdDist Ω x < R / 4 → dist x y < R / 4 →
      √⟪b x - y, ν x⟫ ≤ √(bdDist Ω y) + C * dist x y) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ m ∈ Icc (0 : ℝ) 1,
      √(bdDist Ω (AffineMap.lineMap x y m))
        ≤ max √(bdDist Ω x) √(bdDist Ω y) + A * dist x y := by
  have hd : Continuous (bdDist Ω) := continuous_infDist_pt _
  obtain ⟨M, hM⟩ := hΩ.isBounded.isCompact_closure.bddAbove_image hd.continuousOn
  set A := C + 2 / √R + 4 * √M / R
  have h2R : (0 : ℝ) ≤ 2 / √R := by positivity
  have h4M : 0 ≤ 4 * √M / R := by positivity
  refine ⟨A, by positivity, fun x hx y hy m hm ↦ ?_⟩
  set z := AffineMap.lineMap x y m with hz
  have hzΩ : z ∈ Ω := hΩ.convex.lineMap_mem hx hy hm
  have hzx : dist z x ≤ dist x y := by
    rw [hz, dist_lineMap_left, Real.norm_of_nonneg hm.1]
    exact mul_le_of_le_one_left dist_nonneg hm.2
  have hmax : 0 ≤ max √(bdDist Ω x) √(bdDist Ω y) := le_max_of_le_left (Real.sqrt_nonneg _)
  have key : ∀ B : ℝ, B ≤ A → √(bdDist Ω z) ≤ max √(bdDist Ω x) √(bdDist Ω y) + B * dist x y →
      √(bdDist Ω z) ≤ max √(bdDist Ω x) √(bdDist Ω y) + A * dist x y := fun B hB h ↦
    h.trans (by gcongr)
  rcases lt_or_ge (dist x y) (R / 4) with hxy | hxy
  swap
  · refine key (4 * √M / R) (by linarith) ?_
    have h1 : √(bdDist Ω z) ≤ √M :=
      Real.sqrt_le_sqrt (hM ⟨z, subset_closure hzΩ, rfl⟩)
    have h2 : √M ≤ 4 * √M / R * dist x y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      nlinarith [Real.sqrt_nonneg M]
    linarith
  rcases lt_or_ge (bdDist Ω x) (R / 4) with hdx | hdx
  · -- the distance to the tangent hyperplane is affine on the segment
    refine key C (by linarith) ?_
    obtain ⟨hxb, hν, hsupp⟩ := hframe x hx
    have hτx : ⟪b x - x, ν x⟫ = bdDist Ω x := by
      have e : b x - x = bdDist Ω x • ν x := by
        nth_rw 2 [hxb]
        abel
      rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
      ring
    have hτz : ⟪b x - z, ν x⟫ = (1 - m) * ⟪b x - x, ν x⟫ + m * ⟪b x - y, ν x⟫ := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hz,
        AffineMap.lineMap_apply_module]
      congr 1
      module
    have hτ : ⟪b x - z, ν x⟫ ≤ max ⟪b x - x, ν x⟫ ⟪b x - y, ν x⟫ := by
      rw [hτz]
      have h1 := mul_le_mul_of_nonneg_left
        (le_max_left ⟪b x - x, ν x⟫ ⟪b x - y, ν x⟫) (sub_nonneg.2 hm.2)
      have h2 := mul_le_mul_of_nonneg_left
        (le_max_right ⟪b x - x, ν x⟫ ⟪b x - y, ν x⟫) hm.1
      linarith
    have h1 := Real.sqrt_le_sqrt ((hsupp z hzΩ).trans hτ)
    rw [Real.sqrt_monotone.map_max, hτx] at h1
    have hCd : 0 ≤ C * dist x y := mul_nonneg hC.le dist_nonneg
    refine h1.trans (max_le ?_ ?_)
    · exact le_add_of_le_of_nonneg (le_max_left _ _) hCd
    · exact (hE1 x hx y hy hdx hxy).trans (by gcongr; exact le_max_right _ _)
  · refine key (2 / √R) (by linarith) ?_
    refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    rcases le_or_gt (bdDist Ω z) (bdDist Ω x) with hle | hlt
    · exact le_add_of_le_of_nonneg (Real.sqrt_le_sqrt hle) (mul_nonneg h2R dist_nonneg)
    have h1 : √R / 2 ≤ √(bdDist Ω x) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt hR.le]
      linarith
    have h2 : √(bdDist Ω x) ≤ √(bdDist Ω z) := Real.sqrt_le_sqrt hlt.le
    have h3 : (√(bdDist Ω z) - √(bdDist Ω x)) * (√(bdDist Ω z) + √(bdDist Ω x))
        = bdDist Ω z - bdDist Ω x := by
      have a : √(bdDist Ω z) ^ 2 = bdDist Ω z := Real.sq_sqrt infDist_nonneg
      have c : √(bdDist Ω x) ^ 2 = bdDist Ω x := Real.sq_sqrt infDist_nonneg
      linear_combination a - c
    have h4 : bdDist Ω z - bdDist Ω x ≤ dist x y :=
      (le_abs_self _).trans ((abs_bdDist_sub_le Ω z x).trans hzx)
    have h5 : (√(bdDist Ω z) - √(bdDist Ω x)) * √R ≤ dist x y := by
      refine (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 h2)).trans (h3.le.trans h4)
      linarith
    have h6 : √(bdDist Ω z) - √(bdDist Ω x) ≤ dist x y / √R :=
      (le_div_iff₀ (Real.sqrt_pos.2 hR)).2 h5
    have h7 : dist x y / √R ≤ 2 / √R * dist x y := by
      rw [div_mul_eq_mul_div]
      gcongr
      linarith [dist_nonneg (x := x) (y := y)]
    linarith

/-! ### The distances -/

/-- Near the boundary the distance to the boundary is differentiable, with gradient of norm one. -/
theorem IsSmoothConvexDomain.exists_differentiableAt_bdDist (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ω, bdDist Ω x < r →
      DifferentiableAt ℝ (bdDist Ω) x ∧ ‖fderiv ℝ (bdDist Ω) x‖ = 1 := by
  obtain ⟨R, C, b, ν, hR, -, hframe, -⟩ := hΩ.exists_frame hn
  refine ⟨R, hR, fun x hx hd ↦ ?_⟩
  obtain ⟨hν, hb, hxb, hball, hsupp⟩ := hframe x hx
  have h := hasFDerivAt_bdDist hΩ.isOpen hx hν hb hxb hball hsupp hd
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, norm_neg, innerSL_apply_norm, hν]

/-- **The distances of Section 2.2 are anisotropic distances.** Here `r` is the radius of the
tangent balls, at most a constant `r₀` that depends on `Ω`, and `χ` is one near the boundary and
zero at distance at least `s < r` from it. -/
theorem IsSmoothConvexDomain.isAnisotropicDist_gluedDist (hn : 1 ≤ n)
    (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r s t : ℝ, 0 < t → t ≤ s → s < r → r ≤ r₀ →
      ∀ χ : Rn n → ℝ, Continuous χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
        (∀ x ∈ Ω, bdDist Ω x ≤ t → χ x = 1) → (∀ x ∈ Ω, s ≤ bdDist Ω x → χ x = 0) →
          IsAnisotropicDist Ω (gluedDist Ω r χ) := by
  obtain ⟨R, C, b, ν, hR, hC, hframe, -, hlip, hE1⟩ := hΩ.exists_frame hn
  obtain ⟨A, hA, hseg⟩ := hΩ.exists_sqrt_bdDist_segment_le hR hC
    (fun x hx ↦ ⟨(hframe x hx).2.2.1, (hframe x hx).1, (hframe x hx).2.2.2.2⟩) hE1
  refine ⟨R / 2, half_pos hR, fun r s t ht hts hsr hrR χ hχ hχI hχ1 hχ0 ↦ ?_⟩
  have h : IsGluing Ω r s t χ ν := by
    refine ⟨ht, hts, hsr, hχ, hχI, hχ1, hχ0, fun x hx hd ↦ ?_, fun x hx hd ↦ ?_⟩
    · obtain ⟨hν, hb, hxb, hball, hsupp⟩ := hframe x hx
      exact hasFDerivAt_bdDist hΩ.isOpen hx hν hb hxb hball hsupp (by linarith)
    · refine tendsto_iff_dist_tendsto_zero.2 ?_
      have hlim : Tendsto (fun y ↦ C * dist x y) (𝓝[Ω] x) (𝓝 0) := by
        have hc : Continuous fun y ↦ C * dist x y := by fun_prop
        simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [dist_comm, dist_eq_norm]
      exact hlip x hx y hy (by linarith)
  set K := 1 + (√(r / 2) / (r - s) + 1 / (2 * √t))
  set B := 1 + 2 * √r * (2 * A + 1) with hB
  have : 0 < r - s := sub_pos.2 hsr
  have hK0 : 0 < K := by positivity
  have hB0 : 0 < B := by positivity
  refine ⟨K + B, add_pos hK0 hB0, fun x hx y hy ↦ ?_⟩
  have hf : (frontier Ω).Nonempty := ⟨b x, (hframe x hx).2.1⟩
  have hρ : 0 ≤ modelDist Ω x y := add_nonneg dist_nonneg (abs_nonneg _)
  set S := {L | ∃ γ : ℝ → Rn n, ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ Ω) ∧
    L = ∫ θ in (0 : ℝ)..1, √(gluedMetric Ω r χ (γ θ) (deriv γ θ))}
  have hglued : gluedDist Ω r χ x y = sInf S := rfl
  set γ : ℝ → Rn n := ⇑(AffineMap.lineMap (k := ℝ) x y) with hγdef
  set I := ∫ θ in (0 : ℝ)..1, √(gluedMetric Ω r χ (γ θ) (deriv γ θ))
  have hIS : I ∈ S := by
    refine ⟨γ, ?_, AffineMap.lineMap_apply_zero x y, AffineMap.lineMap_apply_one x y,
      fun θ hθ ↦ hΩ.convex.lineMap_mem hx hy hθ, rfl⟩
    have e : γ = fun θ : ℝ ↦ θ • (y - x) + x := by
      funext θ
      simp [hγdef, AffineMap.lineMap_apply_module']
    rw [e]
    fun_prop
  have hbdd : BddBelow S := by
    refine ⟨0, fun L ⟨_, _, _, _, _, hL⟩ ↦ hL ▸ ?_⟩
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _
  rw [hglued]
  constructor
  · have h1 : K⁻¹ * modelDist Ω x y ≤ sInf S := by
      refine le_csInf ⟨I, hIS⟩ fun L ⟨c, hc, hc0, hc1, hcm, hL⟩ ↦ ?_
      rw [inv_mul_le_iff₀ hK0, hL, ← hc0, ← hc1]
      exact h.modelDist_le hn hΩ hc hcm
    refine le_trans ?_ h1
    gcongr
    exact le_add_of_nonneg_right hB0.le
  · refine (csInf_le hbdd hIS).trans (le_trans ?_ (show B * modelDist Ω x y
      ≤ (K + B) * modelDist Ω x y by gcongr; exact le_add_of_nonneg_left hK0.le))
    obtain ⟨m, hm, hlen⟩ := h.exists_integral_segment_le hn hΩ hf hx hy
    have hrise := hseg x hx y hy m hm
    refine hlen.trans ?_
    set a := √(bdDist Ω x)
    set c := √(bdDist Ω y)
    set w := √(bdDist Ω (AffineMap.lineMap x y m))
    have hmax : 2 * max a c = a + c + |a - c| := by
      rcases le_total a c with hac | hac
      · rw [max_eq_right hac, abs_of_nonpos (sub_nonpos.2 hac)]
        ring
      · rw [max_eq_left hac, abs_of_nonneg (sub_nonneg.2 hac)]
        ring
    have hvar : 2 * w - a - c ≤ (2 * A + 1) * modelDist Ω x y := by
      have e : modelDist Ω x y = dist x y + |a - c| := rfl
      rw [e]
      nlinarith [mul_nonneg hA.le (abs_nonneg (a - c)), dist_nonneg (x := x) (y := y),
        abs_nonneg (a - c)]
    have hd : dist x y ≤ modelDist Ω x y := le_add_of_nonneg_right (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left hvar (show 0 ≤ 2 * √r by positivity)
    rw [hB]
    linarith

/-- The distance `ρ` of the unit ball is an anisotropic distance on the open ball. -/
theorem isAnisotropicDist_ballDist (hn : 1 ≤ n) :
    IsAnisotropicDist (ball (0 : Rn n) 1) ballDist := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- the distance to the boundary of the ball
  have hbd : ∀ x ∈ ball (0 : Rn n) 1, bdDist (ball (0 : Rn n) 1) x = 1 - ‖x‖ := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    obtain ⟨e, he, hxe⟩ : ∃ e : Rn n, ‖e‖ = 1 ∧ x = ‖x‖ • e := by
      rcases eq_or_ne x 0 with h0 | h0
      · obtain ⟨e, he⟩ := exists_norm_eq (Rn n) zero_le_one
        exact ⟨e, he, by simp [h0]⟩
      · exact ⟨‖x‖⁻¹ • x, norm_smul_inv_norm h0,
          (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) x).symm⟩
    have hef : e ∈ frontier (ball (0 : Rn n) 1) := by
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm, he]
    refine le_antisymm ((infDist_le_dist_of_mem hef).trans_eq ?_) ?_
    · have e1 : e - x = (1 - ‖x‖) • e := by
        rw [sub_smul, one_smul, ← hxe]
      rw [dist_comm, dist_eq_norm, e1, norm_smul, he, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 hx.le)]
    · have h := sub_dist_le_bdDist isOpen_ball ⟨e, hef⟩ (subset_refl (ball (0 : Rn n) 1)) x
      rwa [dist_zero_right] at h
  refine ⟨4, four_pos, fun x hx y hy ↦ ?_⟩
  have hx1 := ball_subset_closedBall hx
  have hy1 := ball_subset_closedBall hy
  have hxn : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  have hyn : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
  rw [modelDist, hbd x hx, hbd y hy]
  set a := √(1 - ‖x‖)
  set c := √(1 - ‖y‖)
  set p := √(1 + ‖x‖) with hp
  set q := √(1 + ‖y‖) with hq
  have hh : ∀ z : Rn n, ‖z‖ < 1 → height z = √(1 - ‖z‖) * √(1 + ‖z‖) := fun z hz ↦ by
    rw [← Real.sqrt_mul (sub_nonneg.2 hz.le)]
    exact congrArg Real.sqrt (by ring)
  have hp2 : p ^ 2 = 1 + ‖x‖ := Real.sq_sqrt (by positivity)
  have hq2 : q ^ 2 = 1 + ‖y‖ := Real.sq_sqrt (by positivity)
  have hp1 : 1 ≤ p := Real.le_sqrt_of_sq_le (by simp)
  have hq1 : 1 ≤ q := Real.le_sqrt_of_sq_le (by simp)
  have hp32 : p ≤ 3 / 2 := by nlinarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc1 : c ≤ 1 := Real.sqrt_le_one.2 (by linarith [norm_nonneg y])
  have hpq : |p - q| ≤ dist x y / 2 := by
    have e : (p - q) * (p + q) = ‖x‖ - ‖y‖ := by linear_combination hp2 - hq2
    have h1 : |‖x‖ - ‖y‖| ≤ dist x y := by
      rw [dist_eq_norm]
      exact abs_norm_sub_norm_le x y
    have h2 : |p - q| * 2 ≤ |p - q| * (p + q) := by gcongr; linarith
    rw [← abs_of_nonneg (show 0 ≤ p + q by positivity), ← abs_mul, e] at h2
    linarith
  have hcpq : |c * (p - q)| ≤ dist x y / 2 := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans hpq
  have hΔ : height x - height y = p * (a - c) + c * (p - q) := by
    rw [hh x hxn, hh y hyn, ← hp, ← hq]
    ring
  have hup : |height x - height y| ≤ 3 / 2 * |a - c| + dist x y / 2 := by
    rw [hΔ]
    refine (abs_add_le _ _).trans (add_le_add ?_ hcpq)
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hp1)]
    gcongr
  have hlow : |a - c| ≤ |height x - height y| + dist x y / 2 := by
    have h1 : |a - c| ≤ |p * (a - c)| := by
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans hp1)]
      exact le_mul_of_one_le_left (abs_nonneg _) hp1
    have e : p * (a - c) = (height x - height y) - c * (p - q) := by
      rw [hΔ]
      ring
    rw [e] at h1
    exact h1.trans ((abs_sub _ _).trans (add_le_add_right hcpq _))
  have hρ0 := (ballDist_mem_Icc x y).1
  have hd := dist_le_ballDist hx1 hy1
  have hheight := abs_height_sub_le hx1 hy1
  constructor
  · linarith
  · have h1 := (chord_bounds hx1 hy1).1
    have h2 : dist x y ^ 2 + (height x - height y) ^ 2
        ≤ (dist x y + |height x - height y|) ^ 2 := by
      nlinarith [sq_abs (height x - height y),
        mul_nonneg (dist_nonneg (x := x) (y := y)) (abs_nonneg (height x - height y))]
    have h3 : 2 / Real.pi * ballDist x y ≤ dist x y + |height x - height y| :=
      (sq_le_sq₀ (mul_nonneg (by positivity) hρ0) (by positivity)).1 (h1.trans h2)
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h3
    have h4 := mul_le_mul_of_nonneg_left Real.pi_le_four
      (show 0 ≤ dist x y + |height x - height y| by positivity)
    linarith [abs_nonneg (a - c), dist_nonneg (x := x) (y := y)]

end PolyInterp
