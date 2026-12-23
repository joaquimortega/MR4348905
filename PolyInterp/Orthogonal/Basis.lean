/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Orthogonal.Sampling
public import PolyInterp.Ball.Universality
public import PolyInterp.Fuglede.Orthogonal
import PolyInterp.Hilbert.Density

/-!
# Orthogonal bases of reproducing kernels

Theorem 2 of the paper and the Remark after its proof. The points of the basis can be anywhere in
`ℝⁿ`: near the centre of the ball there are enough of them, because an orthogonal basis of
reproducing kernels gives a quadrature formula. See `blueprint/H_orthogonal.md`.

## Implementation notes

* Points of the basis near the centre are found with the quadrature formula applied to
  `(1 - k² |y - x₀|² / A²) L_j(x₀, y)²`, `j = ⌊(k - 2) / 2⌋`, instead of Proposition 9, which asks
  for points in the closed ball.
* The weak limit of the sets of points is replaced by the set of the limits of sequences of points
  along a nonprincipal ultrafilter.
* NOTEBOOK: the proof of Theorem 2 in the paper uses Propositions 9 and 10, and thus assumes that
  the points of the basis are in the ball; Theorem 2 does not ask for this.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ}

/-- The quadrature formula of an orthogonal basis of reproducing kernels. -/
theorem IsOrthogonalKernelBasis.integral_mul_eq (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {k : ℕ} {Λ : Set (Rn n)}
    (hΛ : IsOrthogonalKernelBasis k (ballMeasure n a) (K k) Λ) :
    ∃ S : Finset (Rn n), (S : Set (Rn n)) = Λ ∧ ∀ p ∈ polySpace n k, ∀ q ∈ polySpace n k,
      ∫ x, p x * q x ∂ballMeasure n a = ∑ b ∈ S, p b * q b / K k b b := by
  classical
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  have hV := hμ.isL2Space k
  have hpos : ∀ b, 0 < K k b b := fun b ↦ hK.diag_pos hμ k b
  -- the kernels at the points of `Λ` are orthogonal and not zero
  have hzero : ∀ b ∈ Λ, ∀ d ∈ Λ, b ≠ d → K k b d = 0 := fun b hb d hd hbd ↦ by
    rw [← (hK k).reproducing _ ((hK k).mem b) d]
    exact hΛ.orthogonal hd hb hbd.symm
  have hli : LinearIndependent ℝ fun b : Λ ↦ (⟨K k b, (hK k).mem b⟩ : polySpace n k) := by
    refine linearIndependent_iff'.2 fun t c hc d hd ↦ ?_
    have h := congrArg (fun f : polySpace n k ↦ (f : Rn n → ℝ) d) hc
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at h
    rw [Finset.sum_eq_single_of_mem d hd fun b _ hbd ↦ by
      rw [hzero b b.property d d.property (Subtype.coe_injective.ne hbd), mul_zero]] at h
    exact (mul_eq_zero.1 h).resolve_right (hpos d).ne'
  have hfin : Λ.Finite := finite_coe_iff.1 hli.finite
  refine ⟨hfin.toFinset, hfin.coe_toFinset, fun p hp q hq ↦ ?_⟩
  rw [← hΛ.span_eq, ← hfin.coe_toFinset] at hp
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 hp
  have hpval : ∀ d ∈ hfin.toFinset, p d = c d * K k d d := fun d hd ↦ by
    rw [← hc, Finset.sum_apply, Finset.sum_eq_single_of_mem d hd fun b hb hbd ↦ by
      rw [Pi.smul_apply, hzero b (hfin.mem_toFinset.1 hb) d (hfin.mem_toFinset.1 hd) hbd,
        smul_zero]]
    rfl
  have hint : ∀ b, Integrable (fun x ↦ c b * (K k b x * q x)) (ballMeasure n a) := fun b ↦
    (hV.integrable_mul ((hK k).mem b) hq).const_mul _
  calc ∫ x, p x * q x ∂ballMeasure n a
      = ∫ x, ∑ b ∈ hfin.toFinset, c b * (K k b x * q x) ∂ballMeasure n a := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [← hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    _ = ∑ b ∈ hfin.toFinset, c b * q b := by
        rw [integral_finsetSum _ fun b _ ↦ hint b]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [integral_const_mul, (hK k).reproducing q hq b]
    _ = ∑ b ∈ hfin.toFinset, p b * q b / K k b b := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [hpval b hb]
        field_simp [(hpos b).ne']

/-- The second moment of `L_j(x₀, ·)` around `x₀` is of order `j⁻²` times its size: Lemma B. -/
private lemma exists_integral_dist_sq_mul_locKernel_le (hn : 1 ≤ n) (ha : 0 ≤ a) {φ : ℝ → ℝ}
    (hφ : IsCutoff φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∀ x₀ ∈ closedBall (0 : Rn n) 1,
      ∫ y, dist y x₀ ^ 2 * locKernel a φ j x₀ y ^ 2 ∂ballMeasure n a ≤
        C * ballSize n a j x₀ / j ^ 2 := by
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  obtain ⟨γ₀, hγ₀, hI⟩ := (isLocalized_ball (n := n) hn ha).exists_lintegral_le zero_le_one
  obtain ⟨CI, hCI, hI'⟩ := hI (2 * γ₀ + 2) (by linarith)
  obtain ⟨Cl, hCl, hdec⟩ := exists_abs_locKernel_le hn ha hφ (γ₀ + 2)
  refine ⟨Cl ^ 2 * CI, by positivity, fun j hj x₀ hx ↦ ?_⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hVx := ballSize_pos (n := n) a hj x₀
  set M : ℝ := Cl ^ 2 * ballSize n a j x₀ / j ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hpt : ∀ y ∈ closedBall (0 : Rn n) 1, dist y x₀ ^ 2 * locKernel a φ j x₀ y ^ 2 ≤
      M * (ballSize n a j y / (1 + j * ballDist x₀ y) ^ (2 * γ₀ + 2)) := by
    intro y hy
    have hVy := ballSize_pos (n := n) a hj y
    have hρ := (ballDist_mem_Icc x₀ y).1
    set t : ℝ := 1 + j * ballDist x₀ y
    have ht0 : 0 < t := by positivity
    have hd : dist y x₀ ≤ t / j := by
      rw [dist_comm, le_div_iff₀' hj0]
      have := mul_le_mul_of_nonneg_left (dist_le_ballDist hx hy) hj0.le
      linarith
    have hsq : locKernel a φ j x₀ y ^ 2 ≤
        Cl ^ 2 * (ballSize n a j x₀ * ballSize n a j y) / (t ^ (γ₀ + 2)) ^ 2 := by
      refine (sq_le_sq.2 ((hdec j hj x₀ hx y hy).trans (le_abs_self _))).trans_eq ?_
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hVx.le hVy.le)]
    have e : (t ^ (γ₀ + 2)) ^ 2 = t ^ (2 * γ₀ + 2) * t ^ 2 := by
      rw [← Real.rpow_mul_natCast ht0.le, ← Real.rpow_two, ← Real.rpow_add ht0]
      congr 1
      push_cast
      ring
    refine (mul_le_mul (pow_le_pow_left₀ dist_nonneg hd 2) hsq (sq_nonneg _)
      (sq_nonneg _)).trans_eq ?_
    have := Real.rpow_pos_of_pos ht0 (2 * γ₀ + 2)
    rw [e, hM]
    field_simp
  have hcont : Continuous fun y ↦ dist y x₀ ^ 2 * locKernel a φ j x₀ y ^ 2 :=
    ((continuous_id.dist continuous_const).pow 2).mul
      ((continuous_of_mem_polySpace (locKernel_mem_polySpace a φ j x₀)).pow 2)
  have h0 : ∀ y : Rn n, 0 ≤ dist y x₀ ^ 2 * locKernel a φ j x₀ y ^ 2 := fun y ↦ by positivity
  have hfin : ∫ y, dist y x₀ ^ 2 * locKernel a φ j x₀ y ^ 2 ∂ballMeasure n a ≤ M * CI := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0 hCI.le),
      ofReal_integral_eq_lintegral_ofReal (hμ.integrable hcont) (Eventually.of_forall h0),
      ENNReal.ofReal_mul hM0]
    have hres : (ballMeasure n a).restrict (closedBall 0 1) = ballMeasure n a :=
      Measure.restrict_eq_self_of_ae_mem
        ((ae_mem_ball_ballMeasure n a).mono fun _ h ↦ ball_subset_closedBall h)
    have hB := hI' j hj x₀ hx
    rw [hres] at hB
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at hB
    refine le_trans ?_ (mul_le_mul_right hB _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_mem_ball_ballMeasure n a).mono fun y hy ↦ ?_)
    rw [← ENNReal.ofReal_mul hM0]
    exact ENNReal.ofReal_le_ofReal (hpt y (ball_subset_closedBall hy))
  refine hfin.trans_eq ?_
  rw [hM]
  ring

/-- An orthogonal basis of reproducing kernels has points in the balls `B(x₀, A / k)`. -/
theorem exists_mem_ball_of_isOrthogonalKernelBasis (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (Λ : Set (Rn n)),
      IsOrthogonalKernelBasis k (ballMeasure n a) (K k) Λ → 4 * A ≤ k →
        ∀ x₀ ∈ closedBall (0 : Rn n) 1, ∃ b ∈ Λ, dist b x₀ < A / k := by
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  have hm : 0 < (ballMass n a)⁻¹ := inv_pos.2 (ballMass_pos hn ha)
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨C, hC, hmom⟩ := exists_integral_dist_sq_mul_locKernel_le hn ha hφ
  obtain ⟨Cd, hCd, hdiag⟩ := exists_diag_bounds_ball hn ha hK
  set c : ℝ := Cd⁻¹ / (ballMass n a)⁻¹ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set A : ℝ := max 1 (25 * C / c + 1)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := by linarith
  refine ⟨A, hA0, fun k Λ hΛ hk x₀ hx ↦ ?_⟩
  have hk4 : 4 ≤ k := by exact_mod_cast (show (4 : ℝ) ≤ k by linarith)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set j := (k - 2) / 2
  have hj1 : 1 ≤ j := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hVj := ballSize_pos (n := n) a hj1 x₀
  set g : Rn n → ℝ := locKernel a φ j x₀
  have hg2 : g ∈ polySpace n (2 * j) := locKernel_mem_polySpace a φ j x₀
  have hgk : g ∈ polySpace n k := polySpace_mono (by omega) hg2
  set w : Rn n → ℝ := fun y ↦ 1 - (k : ℝ) ^ 2 / A ^ 2 * dist y x₀ ^ 2 with hw
  have hw2 : w ∈ polySpace n 2 := by
    have h1 : (fun y : Rn n ↦ dist y x₀ ^ 2) ∈ polySpace n 2 := by
      have h := comp_affine_mem_polySpace (norm_sq_mem_polySpace (n := n))
        (ContinuousLinearMap.id ℝ (Rn n)) (-x₀)
      simpa only [ContinuousLinearMap.id_apply, ← sub_eq_add_neg, ← dist_eq_norm] using h
    exact Submodule.sub_mem _ (const_mem_polySpace 1 2) (Submodule.smul_mem _ _ h1)
  have hp : (fun y ↦ w y * g y) ∈ polySpace n k :=
    polySpace_mono (by omega) (mul_mem_polySpace hw2 hg2)
  obtain ⟨S, hS, hquad⟩ := hΛ.integral_mul_eq hn ha hK
  by_contra! hfar
  -- the quadrature formula gives `∫ w g² ≤ 0`
  have hle : ∫ y, w y * g y * g y ∂ballMeasure n a ≤ 0 := by
    rw [hquad _ hp g hgk]
    refine Finset.sum_nonpos fun b hb ↦ div_nonpos_of_nonpos_of_nonneg ?_ (hK.diag_pos hμ k b).le
    have hd : A / k ≤ dist b x₀ := hfar b (hS ▸ Finset.mem_coe.2 hb)
    have hwb : w b ≤ 0 := by
      have h1 := pow_le_pow_left₀ (by positivity) hd 2
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (k : ℝ) ^ 2 / A ^ 2)
      have e : (k : ℝ) ^ 2 / A ^ 2 * (A / k) ^ 2 = 1 := by field_simp
      simp only [hw]
      linarith
    rw [mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg hwb (mul_self_nonneg _)
  -- but `∫ w g² > 0`
  have hlow : c * ballSize n a j x₀ ≤ ∫ y, g y ^ 2 ∂ballMeasure n a := by
    have h := (hdiag j hj1 x₀ hx).1.trans
      (diag_le_integral_locKernel_sq_le_diag hn ha hφ hK j x₀).1
    rw [hc, div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
    exact h
  have hgc := continuous_of_mem_polySpace hgk
  have hdc : Continuous fun y : Rn n ↦ dist y x₀ ^ 2 * g y ^ 2 :=
    ((continuous_id.dist continuous_const).pow 2).mul (hgc.pow 2)
  have hsplit : ∫ y, w y * g y * g y ∂ballMeasure n a =
      ∫ y, g y ^ 2 ∂ballMeasure n a -
        (k : ℝ) ^ 2 / A ^ 2 * ∫ y, dist y x₀ ^ 2 * g y ^ 2 ∂ballMeasure n a := by
    have hi1 : Integrable (fun y ↦ g y ^ 2) (ballMeasure n a) := hμ.integrable (hgc.pow 2)
    have hi2 : Integrable (fun y ↦ (k : ℝ) ^ 2 / A ^ 2 * (dist y x₀ ^ 2 * g y ^ 2))
        (ballMeasure n a) := (hμ.integrable hdc).const_mul _
    rw [← integral_const_mul, ← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [hw]
    ring
  have hk5 : (k : ℝ) ≤ 5 * j := by exact_mod_cast (by omega : k ≤ 5 * j)
  have hsmall : (k : ℝ) ^ 2 / A ^ 2 * (C * ballSize n a j x₀ / j ^ 2) <
      c * ballSize n a j x₀ := by
    have h1 : (k : ℝ) ^ 2 ≤ 25 * j ^ 2 := by
      have := pow_le_pow_left₀ hk0.le hk5 2
      linarith
    have h2 : 25 * C < c * A ^ 2 := by
      have h3 : 25 * C / c < A := by
        have := le_max_right 1 (25 * C / c + 1)
        linarith
      rw [div_lt_iff₀' hc0] at h3
      exact h3.trans_le (mul_le_mul_of_nonneg_left (le_self_pow₀ hA1 two_ne_zero) hc0.le)
    have h4 : (k : ℝ) ^ 2 * C < c * A ^ 2 * j ^ 2 := by
      refine (mul_le_mul_of_nonneg_right h1 hC.le).trans_lt ?_
      have := mul_lt_mul_of_pos_right h2 (pow_pos hj0 2)
      linarith
    have e : (k : ℝ) ^ 2 / A ^ 2 * (C * ballSize n a j x₀ / j ^ 2) =
        (k : ℝ) ^ 2 * C / (A ^ 2 * j ^ 2) * ballSize n a j x₀ := by ring
    rw [e]
    refine mul_lt_mul_of_pos_right ?_ hVj
    rw [div_lt_iff₀ (by positivity), ← mul_assoc]
    exact h4
  have := mul_le_mul_of_nonneg_left (hmom j hj1 x₀ hx)
    (by positivity : 0 ≤ (k : ℝ) ^ 2 / A ^ 2)
  linarith

/-- Points of orthogonal reproducing kernels with `κ x → u` and `κ y → v`, `u ≠ v` or different
points: `J*_{n/2}(|u - v|) = 0`. -/
private lemma besselStar_eq_zero_of_tendsto (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    {Λ : ℕ → Set (Rn n)} (hΛ : ∀ j, (Λ j).Pairwise fun b c ↦
      ∫ x, K (κ j) b x * K (κ j) c x ∂ballMeasure n a = 0)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {x y : ℕ → Rn n} {u v : Rn n}
    (hx : ∀ᶠ j in (U : Filter ℕ), x j ∈ Λ j) (hy : ∀ᶠ j in (U : Filter ℕ), y j ∈ Λ j)
    (hxu : Tendsto (fun j ↦ (κ j : ℝ) • x j) U (𝓝 u))
    (hyv : Tendsto (fun j ↦ (κ j : ℝ) • y j) U (𝓝 v))
    (hxy : ∀ᶠ j in (U : Filter ℕ), x j ≠ y j) : besselStar (n / 2) ‖u - v‖ = 0 := by
  have h := tendsto_kernel_div hn ha hK (hκ.mono_left hU) hxu hyv
  have h0 : Tendsto (fun j ↦ K (κ j) (x j) (y j) / K (κ j) 0 0) U (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx, hy, hxy] with j hxj hyj hne
    have : K (κ j) (x j) (y j) = 0 := by
      rw [← (hK (κ j)).reproducing _ ((hK (κ j)).mem (x j)) (y j)]
      exact hΛ j hyj hxj hne.symm
    rw [this, zero_div]
  have hb : 0 < besselStar (n / 2) 0 := besselStar_zero_pos (by positivity)
  exact (div_eq_zero_iff.1 (tendsto_nhds_unique h h0)).resolve_right hb.ne'

/-- **The Remark after Theorem 2.** For degrees `κ j → ∞`, sets of points whose reproducing kernels
are pairwise orthogonal cannot have more and more points in the balls `B(0, M / κ j)`. -/
theorem not_forall_exists_le_ncard (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    {Λ : ℕ → Set (Rn n)} (hΛ : ∀ j, (Λ j).Pairwise fun b c ↦
      ∫ x, K (κ j) b x * K (κ j) c x ∂ballMeasure n a = 0) :
    ¬ ∀ N : ℕ, ∃ M : ℝ, ∀ᶠ j in atTop, ∃ S : Finset (Rn n), N ≤ S.card ∧
      (S : Set (Rn n)) ⊆ Λ j ∩ ball 0 (M / κ j) := by
  intro h
  have hn1 : 1 ≤ n := by omega
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hUt : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  set X : Set (Rn n) := {u | ∃ x : ℕ → Rn n, (∀ᶠ j in (U : Filter ℕ), x j ∈ Λ j) ∧
    Tendsto (fun j ↦ (κ j : ℝ) • x j) U (𝓝 u)}
  have hXpair : X.Pairwise fun u v ↦ besselStar (n / 2) ‖u - v‖ = 0 := by
    rintro u ⟨x, hx, hxu⟩ v ⟨y, hy, hyv⟩ huv
    refine besselStar_eq_zero_of_tendsto hn1 ha hK hκ hΛ hUt hx hy hxu hyv ?_
    refine Ultrafilter.eventually_not.2 fun heq ↦ huv (tendsto_nhds_unique (hxu.congr' ?_) hyv)
    filter_upwards [heq] with j hj
    rw [hj]
  have hXfin := finite_of_besselStar_eq_zero hn hXpair
  -- but `X` has more than any number of points
  set N := hXfin.toFinset.card + 1
  obtain ⟨M, hM⟩ := h N
  have hpts : ∀ᶠ j in (U : Filter ℕ), ∃ x : Fin N → Rn n,
      Function.Injective x ∧ ∀ i, x i ∈ Λ j ∩ ball 0 (M / κ j) := by
    filter_upwards [hUt hM] with j ⟨S, hS, hSΛ⟩
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin N) (β := S) (by simpa using hS)
    exact ⟨fun i ↦ f i, Subtype.val_injective.comp f.injective, fun i ↦ hSΛ (f i).property⟩
  obtain ⟨x, hx⟩ := Filter.skolem.1 hpts
  have hlim : ∀ i, ∃ u, Tendsto (fun j ↦ (κ j : ℝ) • x j i) U (𝓝 u) := by
    intro i
    have hmem : ∀ᶠ j in (U : Filter ℕ), (κ j : ℝ) • x j i ∈ closedBall (0 : Rn n) M := by
      filter_upwards [hx, hUt (hκ.eventually_ge_atTop 1)] with j hj hκj
      have hκ0 : (0 : ℝ) < κ j := by exact_mod_cast hκj
      have h1 := mem_ball_zero_iff.1 (hj.2 i).2
      rw [lt_div_iff₀' hκ0] at h1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hκ0.le]
      exact h1.le
    obtain ⟨u, -, hu⟩ := (isCompact_closedBall (0 : Rn n) M).ultrafilter_le_nhds
      (U.map fun j ↦ (κ j : ℝ) • x j i) (le_principal_iff.2 hmem)
    exact ⟨u, hu⟩
  choose u hu using hlim
  have hxΛ : ∀ i, ∀ᶠ j in (U : Filter ℕ), x j i ∈ Λ j := fun i ↦ hx.mono fun j hj ↦ (hj.2 i).1
  have huX : ∀ i, u i ∈ X := fun i ↦ ⟨fun j ↦ x j i, hxΛ i, hu i⟩
  have huinj : Function.Injective u := by
    intro i l hil
    by_contra hne
    have h0 := besselStar_eq_zero_of_tendsto hn1 ha hK hκ hΛ hUt (hxΛ i) (hxΛ l) (hu i) (hu l)
      (hx.mono fun j hj ↦ hj.1.ne hne)
    rw [hil, sub_self, norm_zero] at h0
    exact (besselStar_zero_pos (ν := (n : ℝ) / 2) (by positivity)).ne' h0
  have hcard := Finset.card_le_card_of_injOn u (s := Finset.univ) (t := hXfin.toFinset)
    (fun i _ ↦ hXfin.mem_toFinset.2 (huX i)) huinj.injOn
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- **Theorem 2.** -/
theorem exists_forall_not_isOrthogonalKernelBasis (hn : 2 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ¬ ∃ Λ : Set (Rn n),
      IsOrthogonalKernelBasis k (ballMeasure n a) (K k) Λ := by
  classical
  have hn1 : 1 ≤ n := by omega
  obtain ⟨A, hA, hmem⟩ := exists_mem_ball_of_isOrthogonalKernelBasis hn1 ha hK
  by_contra! h
  choose κ hκ Λ hΛ using h
  have hκt : Tendsto κ atTop atTop := tendsto_atTop_mono hκ tendsto_id
  refine not_forall_exists_le_ncard hn ha hK hκt (fun j ↦ (hΛ j).orthogonal) fun N ↦
    ⟨3 * A * N + A, ?_⟩
  set e : Rn n := EuclideanSpace.single ⟨0, by omega⟩ 1 with he
  have he1 : ‖e‖ = 1 := by simp [he]
  have hκr : Tendsto (fun j ↦ (κ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hκt
  filter_upwards [hκr.eventually_ge_atTop (4 * A), hκr.eventually_ge_atTop (3 * A * N)]
    with j hj4 hjN
  have hκ0 : (0 : ℝ) < κ j := by linarith
  set z : Fin N → Rn n := fun i ↦ (3 * A * (i : ℕ) / κ j) • e with hz
  have hznorm : ∀ i, ‖z i‖ ≤ 3 * A * N / κ j := fun i ↦ by
    rw [hz, norm_smul, he1, mul_one, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact_mod_cast i.isLt.le
  have hb : ∀ i, ∃ b ∈ Λ j, dist b (z i) < A / κ j := fun i ↦
    hmem (κ j) (Λ j) (hΛ j) hj4 (z i) (mem_closedBall_zero_iff.2
      ((hznorm i).trans ((div_le_one hκ0).2 hjN)))
  choose b hbΛ hbz using hb
  have hbinj : Function.Injective b := by
    intro i l hil
    by_contra hne
    have h1 : 1 ≤ |((i : ℕ) : ℝ) - (l : ℕ)| := by
      have h2 : ((i : ℕ) : ℤ) - (l : ℕ) ≠ 0 := by
        have := Fin.val_injective.ne hne
        omega
      exact_mod_cast Int.one_le_abs h2
    have hd : 3 * A / κ j ≤ dist (z i) (z l) := by
      rw [hz, dist_eq_norm, ← sub_smul, norm_smul, he1, mul_one, Real.norm_eq_abs,
        ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hκ0,
        abs_of_pos (by positivity : 0 < 3 * A)]
      refine div_le_div_of_nonneg_right ?_ hκ0.le
      exact le_mul_of_one_le_right (by positivity) h1
    have h3 := dist_triangle_left (z i) (z l) (b i)
    have h4 := hbz l
    rw [← hil] at h4
    have h5 : A / κ j + A / κ j ≤ 3 * A / κ j := by
      rw [← add_div]
      gcongr
      linarith
    linarith [hbz i]
  refine ⟨Finset.univ.image b, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hbinj, Finset.card_univ, Fintype.card_fin]
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    refine ⟨hbΛ i, mem_ball_zero_iff.2 ?_⟩
    have h1 := norm_le_norm_add_norm_sub (z i) (b i)
    rw [← dist_eq_norm, dist_comm] at h1
    rw [add_div]
    linarith [hznorm i, hbz i]

end PolyInterp
