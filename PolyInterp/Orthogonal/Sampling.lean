/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Ball.Volume
import PolyInterp.Ball.KernelBounds
import AnalysisToolkit.Sequences.Separated

/-!
# Sampling sequences near the centre of the ball

Propositions 9 and 10 of the paper: a separated sampling sequence has points in every ball
`B(x₀, A / k)`, `|x₀| < 1/4`, and about `Mⁿ` points in `B(0, M / k)`. See
`blueprint/H_orthogonal.md`.

## Implementation notes

* In Proposition 9, `k₁ = 2`. The estimate `β_k(b) ≥ c V_k(b) ≥ c V_j(b)`, `j = ⌊k / 2⌋`, cancels
  the sizes, so only the sum `∑_b (1 + k ρ(x₀, b))^{-γ}` is left, which Lemma B bounds. The paper
  divides the sum at `|λ - x₀| = 1 / 2`.
* In Proposition 10 the upper bound uses Euclidean balls: on `|x| ≤ 1 / 2` the distance `ρ` is
  bounded by a multiple of the Euclidean one.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ} {a : ℝ} {K : ℕ → Rn n → Rn n → ℝ}

/-- The sizes of the unit ball increase with the degree. -/
theorem ballSize_mono (ha : 0 ≤ a) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (x : Rn n) :
    ballSize n a j x ≤ ballSize n a k x := by
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have : (0 : ℝ) < j := by exact_mod_cast hj
  have := height_nonneg x
  have : (0 : ℝ) < k := by linarith
  unfold ballSize
  gcongr

/-- If `k ≤ 3 j`, the weight `(1 + j ρ(x, y))^{-γ}` is at most `3^γ (1 + k ρ(x, y))^{-γ}`. -/
theorem inv_one_add_mul_ballDist_rpow_le {j k : ℕ} (hkj : k ≤ 3 * j) {γ : ℝ} (hγ : 0 ≤ γ)
    (x y : Rn n) :
    ((1 + j * ballDist x y) ^ γ)⁻¹ ≤ 3 ^ γ * ((1 + k * ballDist x y) ^ γ)⁻¹ := by
  have hρ := (ballDist_mem_Icc x y).1
  set s : ℝ := 1 + j * ballDist x y with hs
  set t : ℝ := 1 + k * ballDist x y with ht
  have hs0 : 0 < s := by positivity
  have ht0 : 0 < t := by positivity
  have hts : t ≤ 3 * s := by
    have h1 : (k : ℝ) ≤ 3 * j := by exact_mod_cast hkj
    have := mul_le_mul_of_nonneg_right h1 hρ
    rw [ht, hs]
    linarith
  have h : t ^ γ ≤ 3 ^ γ * s ^ γ := by
    rw [← Real.mul_rpow (by norm_num) hs0.le]
    exact Real.rpow_le_rpow ht0.le hts hγ
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hs0 γ), div_mul_eq_mul_div,
    one_le_div (Real.rpow_pos_of_pos ht0 γ)]
  exact h

/-- In a localized space the sum of `(1 + k ρ(x, b))^{-γ}` over a `1 / k`-separated set is bounded:
compare each term with an integral over a ball and use Lemma B. -/
theorem IsLocalized.exists_sum_le {S : Set (Rn n)} {ρ : Rn n → Rn n → ℝ} {μ : Measure (Rn n)}
    {V : ℕ → Rn n → ℝ} (h : IsLocalized S ρ μ V) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ≥ γ₀, ∀ ε > (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      ∀ Λ : Finset (Rn n), (Λ : Set (Rn n)) ⊆ S →
        ((Λ : Set (Rn n)).Pairwise fun a b ↦ ε / k ≤ ρ a b) → ∀ x ∈ S,
          ∑ b ∈ Λ, ((1 + k * ρ x b) ^ γ)⁻¹ ≤ C := by
  obtain ⟨γ₀, hγ₀, hI⟩ := h.exists_lintegral_le zero_le_one
  refine ⟨γ₀, hγ₀, fun γ hγ ε hε ↦ ?_⟩
  obtain ⟨CI, hCI, hI'⟩ := hI γ hγ
  obtain ⟨c, hc, hlow⟩ := h.exists_le_measure (ε / 2) (by positivity)
  obtain ⟨Cs, q, hCs, hq, hV⟩ := h.exists_size_le
  have hγ0 : 0 ≤ γ := hγ₀.le.trans hγ
  set D : ℝ := c⁻¹ * (Cs * (1 + ε / 2) ^ q) * (1 + ε / 2) ^ γ with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D * CI, by positivity, fun k hk Λ hΛ hsep x hx ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hρ0 : ∀ y ∈ S, ∀ z ∈ S, (0 : ℝ) ≤ k * ρ y z := fun y hy z hz ↦
    mul_nonneg hk0.le (h.dist_nonneg y hy z hz)
  set B : Rn n → Set (Rn n) := fun b ↦ distBall ρ S b (ε / 2 / k)
  set F : Rn n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (V k y ^ (1 : ℝ) / (1 + k * ρ x y) ^ γ)
  have hterm : ∀ b ∈ Λ, ENNReal.ofReal ((1 + k * ρ x b) ^ γ)⁻¹ ≤
      ENNReal.ofReal D * ∫⁻ y in B b, F y ∂μ := by
    intro b hb
    have hbS := hΛ hb
    have hVb := h.size_pos k hk b hbS
    have htb : (0 : ℝ) < 1 + k * ρ x b := by linarith [hρ0 x hx b hbS]
    have := Real.rpow_pos_of_pos htb γ
    set w : ℝ := D⁻¹ * V k b / c * ((1 + k * ρ x b) ^ γ)⁻¹ with hw
    have hw0 : 0 ≤ w := by positivity
    have hle : ∀ y ∈ B b, ENNReal.ofReal w ≤ F y := by
      rintro y ⟨hy, hby⟩
      have hky : k * ρ b y < ε / 2 := by
        have := (lt_div_iff₀' hk0).1 hby
        exact this
      have hyb : k * ρ y b ≤ ε / 2 := by
        rw [h.dist_comm y hy b hbS]
        exact hky.le
      have htri : 1 + k * ρ x y ≤ (1 + ε / 2) * (1 + k * ρ x b) := by
        have h1 := mul_le_mul_of_nonneg_left (h.dist_triangle x hx b hbS y hy) hk0.le
        rw [mul_add] at h1
        have h2 := mul_nonneg hε.le (hρ0 x hx b hbS)
        linarith
      have hty : (0 : ℝ) < 1 + k * ρ x y := by linarith [hρ0 x hx y hy]
      have hVy := h.size_pos k hk y hy
      have hsize : V k b ≤ Cs * (1 + ε / 2) ^ q * V k y := by
        refine (hV k hk y hy b hbS).trans ?_
        rw [mul_right_comm]
        have := hρ0 y hy b hbS
        gcongr
      have hpow : (1 + k * ρ x y) ^ γ ≤ (1 + ε / 2) ^ γ * (1 + k * ρ x b) ^ γ := by
        rw [← Real.mul_rpow (by positivity) htb.le]
        exact Real.rpow_le_rpow hty.le htri hγ0
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos hty γ)]
      refine (mul_le_mul_of_nonneg_left hpow hw0).trans ?_
      have e : w * ((1 + ε / 2) ^ γ * (1 + k * ρ x b) ^ γ) =
          V k b / (Cs * (1 + ε / 2) ^ q) := by
        rw [hw, hD]
        field_simp
      rw [e, div_le_iff₀ (by positivity), mul_comm]
      exact hsize
    have h1 : ENNReal.ofReal w * ENNReal.ofReal (c / V k b) ≤ ∫⁻ y in B b, F y ∂μ := by
      refine (mul_le_mul_right (hlow k hk b hbS) _).trans ?_
      rw [← setLIntegral_const]
      exact setLIntegral_mono' (h.measurableSet_distBall _ _) hle
    refine le_of_eq_of_le ?_ (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hD0.le]
    congr 1
    rw [hw]
    field_simp
  have hdisj : (Λ : Set (Rn n)).PairwiseDisjoint B := by
    have e : ε / 2 / k = ε / k / 2 := by ring
    refine (AnalysisToolkit.pairwiseDisjoint_dBall (d := ρ) (S := S) h.dist_comm h.dist_triangle hΛ
      fun a ha b hb hab ↦ hsep ha hb hab).mono_on fun b _ y hy ↦ ?_
    exact ⟨e ▸ hy.2, hy.1⟩
  have hsum : ∑ b ∈ Λ, ENNReal.ofReal ((1 + k * ρ x b) ^ γ)⁻¹ ≤ ENNReal.ofReal (D * CI) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, ENNReal.ofReal_mul hD0.le,
      ← lintegral_biUnion_finset hdisj fun b _ ↦ h.measurableSet_distBall _ _]
    have hsub : ⋃ b ∈ Λ, B b ⊆ S := iUnion₂_subset fun b _ y hy ↦ hy.1
    refine mul_le_mul_right ((lintegral_mono_set hsub).trans ((hI' k hk x hx).trans_eq ?_)) _
    rw [sub_self, Real.rpow_zero, mul_one]
  have h0 : ∀ b ∈ Λ, 0 ≤ ((1 + k * ρ x b) ^ γ)⁻¹ := fun b hb ↦
    inv_nonneg.2 (Real.rpow_nonneg (by linarith [hρ0 x hx b (hΛ hb)]) _)
  rwa [← ENNReal.ofReal_sum_of_nonneg h0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum

/-- The bound of one term `p(b)² / β_k(b)` in the proof of Proposition 9, for a point `b` with
`k ρ(x₀, b) ≥ A`. -/
private lemma sq_div_diag_le (ha : 0 ≤ a) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkj : k ≤ 3 * j)
    {γ A Cl Cd v β : ℝ} (hγ1 : 1 ≤ γ) (hβ : 0 < β) (hA : 0 ≤ A) (hCd : 0 < Cd)
    {x₀ b : Rn n}
    (hdec : |v| ≤ Cl * √(ballSize n a j x₀ * ballSize n a j b) / (1 + j * ballDist x₀ b) ^ γ)
    (hdiag : Cd⁻¹ * ballSize n a k b ≤ β) (hfar : A ≤ k * ballDist x₀ b) :
    v ^ 2 / β ≤ Cl ^ 2 * Cd * 3 ^ (2 * γ) * ballSize n a j x₀ *
      ((1 + A)⁻¹ * ((1 + k * ballDist x₀ b) ^ γ)⁻¹) := by
  have hk1 : 1 ≤ k := hj1.trans hjk
  have hρ := (ballDist_mem_Icc x₀ b).1
  set t : ℝ := 1 + k * ballDist x₀ b
  set s : ℝ := 1 + j * ballDist x₀ b
  have ht0 : 0 < t := by positivity
  have hs0 : 0 < s := by positivity
  have hVj := ballSize_pos (n := n) a hj1 x₀
  have hVjb := ballSize_pos (n := n) a hj1 b
  have hsq : v ^ 2 ≤ Cl ^ 2 * (ballSize n a j x₀ * ballSize n a j b) / (s ^ γ) ^ 2 := by
    refine (sq_le_sq.2 (hdec.trans (le_abs_self _))).trans_eq ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hVj.le hVjb.le)]
  have hK' : ballSize n a j b ≤ Cd * β :=
    (ballSize_mono ha hj1 hjk b).trans ((inv_mul_le_iff₀ hCd).1 hdiag)
  have := Real.rpow_pos_of_pos hs0 γ
  have := Real.rpow_pos_of_pos ht0 γ
  have hpow : ((s ^ γ) ^ 2)⁻¹ ≤ 3 ^ (2 * γ) * ((1 + A)⁻¹ * (t ^ γ)⁻¹) := by
    have h1 : (s ^ γ)⁻¹ ≤ 3 ^ γ * (t ^ γ)⁻¹ :=
      inv_one_add_mul_ballDist_rpow_le hkj (by linarith) x₀ b
    have h2 : (t ^ γ)⁻¹ ≤ (1 + A)⁻¹ :=
      inv_anti₀ (by positivity) ((by linarith : 1 + A ≤ t).trans
        (Real.self_le_rpow_of_one_le (by linarith) hγ1))
    rw [mul_comm 2 γ, Real.rpow_mul (by norm_num), Real.rpow_two, ← inv_pow]
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    rw [mul_pow, sq (t ^ γ)⁻¹]
    gcongr
  rw [div_le_iff₀ hβ]
  refine hsq.trans ?_
  rw [div_eq_mul_inv]
  calc Cl ^ 2 * (ballSize n a j x₀ * ballSize n a j b) * ((s ^ γ) ^ 2)⁻¹
      ≤ Cl ^ 2 * (ballSize n a j x₀ * (Cd * β)) *
          (3 ^ (2 * γ) * ((1 + A)⁻¹ * (t ^ γ)⁻¹)) := by gcongr
    _ = _ := by ring

/-- **Proposition 9.** The number `A` depends only on `C`, `ε`, `n` and `a`. -/
theorem exists_mem_distBall_of_sampling (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset (Rn n), (Λ : Set (Rn n)) ⊆ closedBall 0 1 →
      (∀ p ∈ polySpace n k, ∫ x, p x ^ 2 ∂ballMeasure n a ≤ C * ∑ b ∈ Λ, p b ^ 2 / K k b b) →
        ((Λ : Set (Rn n)).Pairwise fun b c ↦ ε / k ≤ ballDist b c) →
          ∀ x₀ : Rn n, ‖x₀‖ < 1 / 4 → ∃ b ∈ Λ, ballDist x₀ b < A / k := by
  have hμ := isAdmissible_ballMeasure (n := n) hn ha
  have hm : 0 < (ballMass n a)⁻¹ := inv_pos.2 (ballMass_pos hn ha)
  obtain ⟨φ, hφ⟩ := exists_isCutoff
  obtain ⟨γ₀, -, hsum⟩ := (isLocalized_ball (n := n) hn ha).exists_sum_le
  set γ : ℝ := max γ₀ 1
  have hγ1 : 1 ≤ γ := le_max_right _ _
  obtain ⟨S, hS, hsum'⟩ := hsum γ (le_max_left _ _) ε hε
  obtain ⟨Cl, hCl, hdec⟩ := exists_abs_locKernel_le hn ha hφ γ
  obtain ⟨Cd, hCd, hdiag⟩ := exists_diag_bounds_ball hn ha hK
  set E : ℝ := Cd * ((ballMass n a)⁻¹ ^ 2 * (C * (Cl ^ 2 * Cd * 3 ^ (2 * γ)))) with hE
  have : 0 < E := by positivity
  set A : ℝ := max 4 (E * S)
  have hA4 : 4 ≤ A := le_max_left _ _
  refine ⟨A, by positivity, fun k hk Λ hΛB hsamp hsep x₀ hx₀ ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : x₀ ∈ closedBall (0 : Rn n) 1 := by
    rw [mem_closedBall_zero_iff]
    linarith
  by_contra! hfar
  rcases eq_or_lt_of_le hk with rfl | hk2
  · -- `k = 1`: the constant polynomial shows that `Λ` is not empty
    have h1 := hsamp _ (const_mem_polySpace (n := n) 1 1)
    rcases Λ.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · rw [Finset.sum_empty, mul_zero] at h1
      simp only [one_pow, integral_const, smul_eq_mul, mul_one] at h1
      exact h1.not_gt (ballMass_pos hn ha)
    · have h2 := (hfar b hb).trans (ballDist_mem_Icc x₀ b).2
      rw [Nat.cast_one, div_one] at h2
      linarith [Real.pi_le_four, show Real.pi < 4 from Real.pi_lt_four]
  set j := k / 2
  have hj1 : 1 ≤ j := by omega
  have : (0 : ℝ) < j := by exact_mod_cast hj1
  set p : Rn n → ℝ := locKernel a φ j x₀
  have hpk : p ∈ polySpace n k := polySpace_mono (by omega) (locKernel_mem_polySpace a φ j x₀)
  have hVj := ballSize_pos (n := n) a hj1 x₀
  have hlow : Cd⁻¹ * ballSize n a j x₀ ≤ (ballMass n a)⁻¹ ^ 2 * ∫ y, p y ^ 2 ∂ballMeasure n a :=
    (hdiag j hj1 x₀ hx).1.trans (diag_le_integral_locKernel_sq_le_diag hn ha hφ hK j x₀).1
  have hterm : ∀ b ∈ Λ, p b ^ 2 / K k b b ≤
      Cl ^ 2 * Cd * 3 ^ (2 * γ) * ballSize n a j x₀ * ((1 + A)⁻¹ * ((1 + k * ballDist x₀ b) ^ γ)⁻¹)
      := fun b hb ↦
    sq_div_diag_le ha hj1 (by omega) (by omega) hγ1 (hK.diag_pos hμ k b) (by positivity)
      hCd (hdec j hj1 x₀ hx b (hΛB hb)) (hdiag k hk b (hΛB hb)).1
      ((div_le_iff₀' hk0).1 (hfar b hb))
  have htot : ∑ b ∈ Λ, p b ^ 2 / K k b b ≤
      Cl ^ 2 * Cd * 3 ^ (2 * γ) * ballSize n a j x₀ * ((1 + A)⁻¹ * S) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
    exact hsum' k hk Λ hΛB hsep x₀ hx
  have hfin : Cd⁻¹ * ballSize n a j x₀ ≤ Cd⁻¹ * ballSize n a j x₀ * (E * S * (1 + A)⁻¹) := by
    refine hlow.trans ?_
    refine (mul_le_mul_of_nonneg_left ((hsamp p hpk).trans
      (mul_le_mul_of_nonneg_left htot hC.le)) (by positivity)).trans_eq ?_
    rw [hE]
    field_simp
  have h1 : 1 ≤ E * S * (1 + A)⁻¹ :=
    le_of_mul_le_mul_left (by rwa [mul_one]) (by positivity : 0 < Cd⁻¹ * ballSize n a j x₀)
  rw [← div_eq_mul_inv, one_le_div (by positivity)] at h1
  linarith [le_max_right 4 (E * S)]

/-- A ball of radius `R` covered by balls of radius `r`: compare the volumes. -/
lemma pow_le_card_mul_pow (F : Finset (Rn n)) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hsub : closedBall (0 : Rn n) R ⊆ ⋃ b ∈ F, ball b r) :
    R ^ n ≤ F.card * r ^ n := by
  have hv : 0 < volume.real (ball (0 : Rn n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hball : ∀ (x : Rn n) (t : ℝ), 0 < t →
      volume.real (ball x t) = t ^ n * volume.real (ball (0 : Rn n) 1) := fun x t ht ↦ by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume x ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, measureReal_def]
  have hfin : volume (⋃ b ∈ F, ball b r) ≠ (⊤ : ℝ≥0∞) :=
    (measure_biUnion_lt_top F.finite_toSet fun _ _ ↦ measure_ball_lt_top).ne
  have h := (measureReal_mono (μ := volume) (ball_subset_closedBall.trans hsub) hfin).trans
    (measureReal_biUnion_finset_le F fun b ↦ ball b r)
  rw [Finset.sum_congr rfl fun b _ ↦ hball b r hr, Finset.sum_const, nsmul_eq_mul, hball 0 R hR,
    ← mul_assoc] at h
  exact le_of_mul_le_mul_right h hv

/-- The lower bound of Proposition 10: if every ball `B(z, A / k)`, `|z| < 1 / 4`, contains a point,
then `B(0, M / k)` contains at least `(M / (4 A))ⁿ` points. -/
private lemma pow_le_card_of_forall_exists_mem {G : Finset (Rn n)} {A M : ℝ} {k : ℕ} (hA : 0 < A)
    (hMA : 2 * A < M) (hk0 : (0 : ℝ) < k) (hMk : M / k ≤ 1 / 4)
    (hmem : ∀ z : Rn n, ‖z‖ < 1 / 4 → ∃ b ∈ closedBall (0 : Rn n) 1,
      ballDist z b < A / k ∧ (‖b‖ < M / k → b ∈ G)) :
    (M / (4 * A)) ^ n ≤ G.card := by
  have hM0 : 0 < M := by linarith
  set R : ℝ := (M - A) / k with hR
  have hR0 : 0 < R := div_pos (by linarith) hk0
  have hRM : R < M / k := div_lt_div_of_pos_right (by linarith) hk0
  -- a maximal `2 A / k`-separated set of the ball of radius `R`
  obtain ⟨F, hF, hFsep, hcov⟩ := AnalysisToolkit.exists_subset_separated_cover (d := dist)
    (Γ := closedBall (0 : Rn n) R) (δ := 2 * A / k) (fun x _ y _ ↦ dist_comm x y)
    (fun x _ ↦ dist_self x) (by positivity)
  have hFfin : F.Finite := by
    have h := AnalysisToolkit.IsSeparatedFor.finite_inter ⟨2 * A / k, by positivity, hFsep⟩
      (isCompact_closedBall (0 : Rn n) R).totallyBounded
    rwa [inter_eq_left.2 hF] at h
  lift F to Finset (Rn n) using hFfin
  have hvol : R ^ n ≤ F.card * (2 * A / k) ^ n :=
    pow_le_card_mul_pow F (by positivity) hR0 fun x hx ↦ by
      obtain ⟨b, hb, hxb⟩ := hcov x hx
      exact mem_biUnion hb hxb
  have hpt : ∀ z ∈ F, ∃ b ∈ G, dist z b < A / k := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hF hz)
    have hz4 : ‖z‖ < 1 / 4 := hzR.trans_lt (hRM.trans_le hMk)
    obtain ⟨b, hb, hzb, hbG⟩ := hmem z hz4
    have hd : dist z b < A / k :=
      (dist_le_ballDist (mem_closedBall_zero_iff.2 (by linarith)) hb).trans_lt hzb
    refine ⟨b, hbG ?_, hd⟩
    have h1 := norm_le_norm_add_norm_sub z b
    rw [← dist_eq_norm] at h1
    have h2 : R + A / k = M / k := by rw [hR]; ring
    linarith
  choose! f hfG hf using hpt
  have hcard : F.card ≤ G.card := by
    refine Finset.card_le_card_of_injOn f hfG fun z hz w hw hzw ↦ ?_
    by_contra hne
    refine (hFsep z hz w hw hne).not_gt ?_
    have h1 := hf z hz
    have h2 := hf w hw
    rw [← hzw, dist_comm] at h2
    have h3 : A / k + A / k = 2 * A / k := by ring
    linarith [dist_triangle z (f z) w]
  have h1 : M / (4 * A) ≤ R / (2 * A / k) := by
    have e : R / (2 * A / k) = (M - A) / (2 * A) := by
      rw [hR]
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h1 n).trans ?_
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact hvol.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))

/-- The upper bound of Proposition 10: there are at most `(4 M / δ)ⁿ` points of a `δ / k`-separated
set in `B(0, M / k)`. -/
private lemma card_le_of_separated {G : Finset (Rn n)} {δ M : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hMδ : δ ≤ M) (hk0 : (0 : ℝ) < k) (hG : ∀ b ∈ G, ‖b‖ < M / k)
    (hsep : (G : Set (Rn n)).Pairwise fun b c ↦ δ / k ≤ dist b c) :
    (G.card : ℝ) ≤ (4 / δ) ^ n * M ^ n := by
  have hM0 : 0 < M := hδ.trans_le hMδ
  have h := AnalysisToolkit.encard_inter_ball_le (Γ := (G : Set (Rn n))) (div_pos hδ hk0)
    (fun b hb c hc hbc ↦ hsep hb hc hbc) 0 (M / k)
  have hGb : (G : Set (Rn n)) ∩ ball 0 (M / k) = G :=
    inter_eq_left.2 fun b hb ↦ mem_ball_zero_iff.2 (hG b hb)
  have e : 2 * (M / k) / (δ / k) + 1 = 2 * M / δ + 1 := by field_simp
  rw [hGb, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, e,
    finrank_euclideanSpace_fin, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine h.trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have h1 : 1 ≤ M / δ := (one_le_div hδ).2 hMδ
  have e1 : 4 / δ * M = 4 * (M / δ) := by ring
  have e2 : 2 * M / δ = 2 * (M / δ) := by ring
  linarith

/-- **Proposition 10.** -/
theorem IsSampling.exists_ncard_bounds (hn : 1 ≤ n) (ha : 0 ≤ a)
    (hK : IsPolyKernel (ballMeasure n a) K) {Λ : ℕ → Finset (Rn n)}
    (hΛB : ∀ k, (Λ k : Set (Rn n)) ⊆ closedBall 0 1) (hΛ : IsSampling (ballMeasure n a) K Λ)
    (hsep : ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
      (Λ k : Set (Rn n)).Pairwise fun b c ↦ ε / k ≤ ballDist b c) :
    ∃ C M₀ : ℝ, 0 < C ∧ 0 < M₀ ∧ ∀ M > M₀, ∀ k : ℕ, 4 * M ≤ k →
      C⁻¹ * M ^ n ≤ ((Λ k : Set (Rn n)) ∩ ball 0 (M / k)).ncard ∧
        (((Λ k : Set (Rn n)) ∩ ball 0 (M / k)).ncard : ℝ) ≤ C * M ^ n := by
  obtain ⟨C, hC, hsamp⟩ := hΛ
  obtain ⟨ε₀, hε₀, hsep⟩ := hsep
  set ε : ℝ := min ε₀ 1
  have hε0 : 0 < ε := lt_min hε₀ one_pos
  have hsep' : ∀ k : ℕ, 1 ≤ k → (Λ k : Set (Rn n)).Pairwise fun b c ↦ ε / k ≤ ballDist b c :=
    fun k hk b hb c hc hbc ↦
      (div_le_div_of_nonneg_right (min_le_left _ _) k.cast_nonneg).trans (hsep k hk hb hc hbc)
  obtain ⟨A, hA, hmem⟩ := exists_mem_distBall_of_sampling hn ha hK hC hε0
  obtain ⟨C₁, hC₁, hlip⟩ := ballDist_le_mul_dist (n := n) (r := 1 / 2) (by norm_num)
  set δ : ℝ := ε / C₁ with hδ
  have hδ0 : 0 < δ := by positivity
  set C' : ℝ := max ((4 / δ) ^ n) ((4 * A) ^ n)
  have hC'0 : 0 < C' := lt_max_of_lt_left (by positivity)
  refine ⟨C', max (2 * A) δ, hC'0, lt_max_of_lt_right hδ0, fun M hM k hk ↦ ?_⟩
  have hMA : 2 * A < M := (le_max_left _ _).trans_lt hM
  have hMδ : δ < M := (le_max_right _ _).trans_lt hM
  have hM0 : 0 < M := hδ0.trans hMδ
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hMk : M / k ≤ 1 / 4 := by
    rw [div_le_iff₀ hk0]
    linarith
  classical
  set G : Finset (Rn n) := (Λ k).filter fun b ↦ b ∈ ball (0 : Rn n) (M / k) with hG
  have hGset : (Λ k : Set (Rn n)) ∩ ball 0 (M / k) = G := by
    ext b
    simp [hG]
  rw [hGset, ncard_coe_finset]
  constructor
  · -- every ball of radius `A / k` with centre near the origin contains a point
    have h2 := pow_le_card_of_forall_exists_mem (G := G) hA hMA hk0 hMk
      fun z hz ↦ by
        obtain ⟨b, hb, hzb⟩ := hmem k hk1 (Λ k) (hΛB k) (fun p hp ↦ (hsamp k hk1 p hp).2)
          (hsep' k hk1) z hz
        refine ⟨b, hΛB k hb, hzb, fun hbM ↦ Finset.mem_filter.2 ⟨hb, mem_ball_zero_iff.2 hbM⟩⟩
    refine le_trans ?_ h2
    rw [div_pow, inv_mul_le_iff₀ hC'0, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · -- disjoint balls around the points
    have h1 : (G.card : ℝ) ≤ (4 / δ) ^ n * M ^ n := by
      refine card_le_of_separated hδ0 hMδ.le hk0
        (fun b hb ↦ mem_ball_zero_iff.1 (Finset.mem_filter.1 hb).2) fun b hb c hc hbc ↦ ?_
      have hb' := Finset.mem_filter.1 hb
      have hc' := Finset.mem_filter.1 hc
      have h2 : ∀ z ∈ ball (0 : Rn n) (M / k), z ∈ closedBall (0 : Rn n) (1 / 2) := fun z hz ↦
        closedBall_subset_closedBall (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)
          (ball_subset_closedBall.trans (closedBall_subset_closedBall hMk) hz)
      have h3 := (hsep' k hk1 hb'.1 hc'.1 hbc).trans (hlip b (h2 b hb'.2) c (h2 c hc'.2))
      have e : δ / k = ε / k / C₁ := by rw [hδ]; ring
      change δ / k ≤ dist b c
      rw [e, div_le_iff₀' hC₁]
      exact h3
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end PolyInterp
