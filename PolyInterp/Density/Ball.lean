/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Density.Convex
public import PolyInterp.Ball.Asymptotics
public import PolyInterp.Ball.Carleson

import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# The density of sampling and interpolating sequences in the ball

Theorem 8 of the paper, and the Remark after it for the balls of the anisotropic distance. See
`blueprint/G_density.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ} {Λ : ℕ → Finset (Rn n)}

/-- **Theorem 8** for sampling sequences, in the weak form. -/
theorem IsSampling.liminfGE_ball (hn : 1 ≤ n) (ha : 0 ≤ a) (hK : IsPolyKernel (ballMeasure n a) K)
    (hΛ : IsSampling (ballMeasure n a) K Λ) :
    LiminfGE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) (ballEquilibrium n) := by
  have := isProbabilityMeasure_ballEquilibrium hn
  exact hΛ.liminfGE (isAdmissible_ballMeasure hn ha) hK (bergmanConvergence_ball hn ha hK)

/-- **Theorem 8** for interpolating sequences, in the weak form. -/
theorem IsInterpolating.limsupLE_ball (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1)
    (hΛ : IsInterpolating (ballMeasure n a) K Λ) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly n k) (Λ k)) (ballEquilibrium n) := by
  have := isProbabilityMeasure_ballEquilibrium hn
  have hsep := hΛ.isRieszFischer.exists_separated_ball hn ha hK hΛB
  exact hΛ.limsupLE_of_bessel (isAdmissible_ballMeasure hn ha) hK
    (exists_sum_le_succ_ball hn ha hK hΛB hsep) (bergmanConvergence_ball hn ha hK)

/-- The measure `μ_{1/2}` is Lebesgue measure in the open ball. -/
private theorem ballMeasure_one_half (hn : 1 ≤ n) :
    ballMeasure n (1 / 2) = volume.restrict (ball (0 : Rn n) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hae : closedBall (0 : Rn n) 1 =ᵐ[volume] ball (0 : Rn n) 1 := by
    rw [← ball_union_sphere]
    exact union_ae_eq_left_of_ae_eq_empty
      (ae_eq_empty.2 (Measure.addHaar_sphere_of_ne_zero volume _ one_ne_zero))
  rw [ballMeasure, sub_self]
  simp only [Real.rpow_zero, ENNReal.ofReal_one]
  rw [show (fun _ : Rn n ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
    Measure.restrict_congr_set hae]

/-- The equilibrium measure of the unit ball (Section 2.1 of the paper) is `ballEquilibrium n`. -/
theorem eq_ballEquilibrium (hn : 1 ≤ n) (hBBN : BermanBoucksomWittNystrom (ball (0 : Rn n) 1))
    {μeq : Measure (Rn n)} (hμeq : IsEquilibriumMeasure (closedBall 0 1) μeq) :
    μeq = ballEquilibrium n := by
  have := isProbabilityMeasure_ballEquilibrium hn
  have := hμeq.isProbabilityMeasure
  have hΩ := isSmoothConvexDomain_ball n
  obtain ⟨K, hK, -⟩ := hΩ.isAdmissible.exists_isPolyKernel
  have h1 : BergmanConvergence (volume.restrict (ball (0 : Rn n) 1)) K μeq := by
    refine hBBN K μeq (hΩ.exists_sq_le hn) hK ?_
    rwa [closure_ball _ one_ne_zero]
  have h2 : BergmanConvergence (volume.restrict (ball (0 : Rn n) 1)) K (ballEquilibrium n) := by
    rw [← ballMeasure_one_half hn] at hK ⊢
    exact bergmanConvergence_ball hn (by norm_num) hK
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦
    tendsto_nhds_unique (h1 f f.continuous f.hasCompactSupport)
      (h2 f f.continuous f.hasCompactSupport)

/-- The sets of Lebesgue measure zero have measure zero for the equilibrium measure. -/
theorem ballEquilibrium_absolutelyContinuous (n : ℕ) :
    ballEquilibrium n ≪ volume.restrict (closedBall 0 1) :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

private theorem continuous_ballDist_right (x : Rn n) : Continuous fun y : Rn n ↦ ballDist x y :=
  Continuous.comp (g := fun p : Rn n × Rn n ↦ ballDist p.1 p.2) (f := fun y : Rn n ↦ (x, y))
    continuous_ballDist (by fun_prop)

/-- The balls of the anisotropic distance are open in the closed unit ball: they are the
intersection with it of an open set. -/
theorem exists_isOpen_distBall_eq (x : Rn n) (r : ℝ) :
    ∃ U : Set (Rn n), IsOpen U ∧ distBall ballDist (closedBall 0 1) x r = closedBall 0 1 ∩ U :=
  ⟨{y | ballDist x y < r}, isOpen_lt (continuous_ballDist_right x) continuous_const, rfl⟩

/-- The points of the closed ball at distance `r` from `x` are contained in a quadric, which has
measure zero. -/
private theorem volume_setOf_ballDist_eq (hn : 1 ≤ n) {x : Rn n} (hx : x ∈ closedBall 0 1)
    (r : ℝ) : volume {y ∈ closedBall (0 : Rn n) 1 | ballDist x y = r} = 0 := by
  set c : ℝ := Real.cos r with hc
  set b : ℝ := 1 - ‖x‖ ^ 2 with hb
  have hb0 : 0 ≤ b := by
    rw [mem_closedBall_zero_iff] at hx
    rw [hb]
    nlinarith [norm_nonneg x]
  -- the polynomial `(c - ⟨x, y⟩)² - b (1 - |y|²)`
  set P : MvPolynomial (Fin n) ℝ := (MvPolynomial.C c - ∑ i, MvPolynomial.C (x i) *
    MvPolynomial.X i) ^ 2 - MvPolynomial.C b * (1 - ∑ i, MvPolynomial.X i ^ 2) with hP
  have heval : ∀ y : Rn n, MvPolynomial.eval (fun i ↦ y i) P =
      (c - ⟪x, y⟫) ^ 2 - b * (1 - ‖y‖ ^ 2) := by
    intro y
    have h1 : ⟪x, y⟫ = ∑ i, x i * y i := by simp [PiLp.inner_apply, mul_comm]
    rw [h1, EuclideanSpace.real_norm_sq_eq, hP]
    simp
  clear_value P c b
  have hP0 : P ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ : ∃ v : Rn n, 0 < ⟪x, v⟫ ^ 2 + b * ‖v‖ ^ 2 := by
      by_cases hx0 : x = 0
      · refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
        rw [hb, hx0]
        simp
      · refine ⟨x, add_pos_of_pos_of_nonneg ?_ (mul_nonneg hb0 (sq_nonneg _))⟩
        rw [real_inner_self_eq_norm_sq]
        have := norm_pos_iff.2 hx0
        positivity
    have h0 : ∀ y : Rn n, (c - ⟪x, y⟫) ^ 2 - b * (1 - ‖y‖ ^ 2) = 0 := fun y ↦ by
      rw [← heval, h, map_zero]
    have h1 := h0 v
    have h2 := h0 (-v)
    have h3 := h0 0
    rw [inner_neg_right, norm_neg] at h2
    rw [inner_zero_right, norm_zero] at h3
    linarith
  have hsub : {y ∈ closedBall (0 : Rn n) 1 | ballDist x y = r} ⊆
      WithLp.ofLp ⁻¹' {z : Fin n → ℝ | MvPolynomial.eval z P = 0} := by
    rintro y ⟨hy, hyr⟩
    have h := cos_ballDist hx hy
    rw [hyr, ← hc] at h
    have hy1 : 0 ≤ 1 - ‖y‖ ^ 2 := by
      rw [mem_closedBall_zero_iff] at hy
      nlinarith [norm_nonneg y]
    have hx' : height x ^ 2 = b := by rw [height, ← hb, Real.sq_sqrt hb0]
    have hy' : height y ^ 2 = 1 - ‖y‖ ^ 2 := by rw [height, Real.sq_sqrt hy1]
    change MvPolynomial.eval (fun i ↦ y i) P = 0
    rw [heval, show c - ⟪x, y⟫ = height x * height y by linarith, mul_pow, hx', hy', sub_self]
  refine measure_mono_null hsub
    ((PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.preimage_null ?_)
  exact MvPolynomial.volume_setOfPred_eval_eq_zero P hP0

/-- The boundary of a ball of the anisotropic distance has measure zero. -/
theorem volume_frontier_distBall (hn : 1 ≤ n) {x : Rn n} (hx : x ∈ closedBall 0 1) (r : ℝ) :
    volume (frontier (distBall ballDist (closedBall 0 1) x r)) = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc := continuous_ballDist_right x
  have hsub : frontier (distBall ballDist (closedBall 0 1) x r) ⊆
      sphere (0 : Rn n) 1 ∪ {y ∈ closedBall (0 : Rn n) 1 | ballDist x y = r} := by
    have h : distBall ballDist (closedBall 0 1) x r =
        closedBall (0 : Rn n) 1 ∩ {y | ballDist x y < r} := rfl
    rw [h]
    refine (frontier_inter_subset _ _).trans (union_subset ?_ ?_)
    · rw [frontier_closedBall _ one_ne_zero]
      exact inter_subset_left.trans subset_union_left
    · rintro y ⟨hy, hy'⟩
      rw [isClosed_closedBall.closure_eq] at hy
      exact Or.inr ⟨hy, frontier_lt_subset_eq hc continuous_const hy'⟩
  exact measure_mono_null hsub (measure_union_null
    (Measure.addHaar_sphere_of_ne_zero volume _ one_ne_zero) (volume_setOf_ballDist_eq hn hx r))

end PolyInterp
