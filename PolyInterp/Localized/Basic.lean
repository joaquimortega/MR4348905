/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyInterp.Hilbert.PolySpace

/-!
# Anisotropic distances and Carleson measures

The common part of the proofs of Theorems 5, 6, 7 and of Lemma B: a set `S ⊆ ℝⁿ` with a distance
`ρ`, a measure `μ` and functions `V_k` such that the ball of radius `1 / k` centred at `x` has
measure comparable to `1 / V_k(x)`, and `V_k` varies slowly. It is applied to the unit ball with the
measure `μ_a`, and to a convex domain with Lebesgue measure. See `blueprint/D_localized.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

@[expose] public noncomputable section

namespace PolyInterp

variable {n : ℕ}

/-- The set `S` with the distance `ρ` and the measure `μ`; the ball of centre `x` and radius `1 / k`
has measure comparable to `1 / V_k(x)`. -/
structure IsLocalized (S : Set (Rn n)) (ρ : Rn n → Rn n → ℝ) (μ : Measure (Rn n))
    (V : ℕ → Rn n → ℝ) : Prop where
  measurableSet : MeasurableSet S
  measurable_dist : Measurable fun p : Rn n × Rn n ↦ ρ p.1 p.2
  measurable_size : ∀ k, Measurable (V k)
  isFiniteMeasure : IsFiniteMeasure μ
  dist_self : ∀ x ∈ S, ρ x x = 0
  dist_nonneg : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ ρ x y
  dist_comm : ∀ x ∈ S, ∀ y ∈ S, ρ x y = ρ y x
  dist_triangle : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ρ x z ≤ ρ x y + ρ y z
  size_pos : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S, 0 < V k x
  exists_size_le : ∃ C q : ℝ, 0 < C ∧ 0 ≤ q ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S, ∀ y ∈ S,
    V k y ≤ C * V k x * (1 + k * ρ x y) ^ q
  exists_measure_le : ∃ C Q : ℝ, 0 < C ∧ 0 ≤ Q ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S, ∀ R : ℝ, 1 ≤ R →
    μ (distBall ρ S x (R / k)) ≤ ENNReal.ofReal (C * R ^ Q / V k x)
  exists_le_measure : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S,
    ENNReal.ofReal (c / V k x) ≤ μ (distBall ρ S x (ε / k))

variable {S : Set (Rn n)} {ρ : Rn n → Rn n → ℝ} {μ : Measure (Rn n)} {V : ℕ → Rn n → ℝ}

/-- The balls of a localized space are measurable. -/
theorem IsLocalized.measurableSet_distBall (h : IsLocalized S ρ μ V) (x : Rn n) (r : ℝ) :
    MeasurableSet (distBall ρ S x r) :=
  h.measurableSet.inter (measurableSet_lt
    (h.measurable_dist.comp measurable_prodMk_left) measurable_const)

/-- Slow variation at bounded distance: if `k ρ(x, y) ≤ r`, then `V_k(y) ≤ M V_k(x)`. -/
private lemma IsLocalized.exists_size_le_mul (h : IsLocalized S ρ μ V) (r : ℝ) (hr : 0 ≤ r) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S, ∀ y ∈ S, k * ρ x y ≤ r →
      V k y ≤ M * V k x := by
  obtain ⟨C, q, hC, hq, hV⟩ := h.exists_size_le
  refine ⟨C * (1 + r) ^ q, by positivity, fun k hk x hx y hy hxy ↦ ?_⟩
  have h0 : (0 : ℝ) ≤ k * ρ x y := mul_nonneg k.cast_nonneg (h.dist_nonneg x hx y hy)
  have hVx := (h.size_pos k hk x hx).le
  calc V k y ≤ C * V k x * (1 + k * ρ x y) ^ q := hV k hk x hx y hy
    _ ≤ C * V k x * (1 + r) ^ q := by gcongr
    _ = C * (1 + r) ^ q * V k x := by ring

/-- **Lemma B**, abstract form. -/
theorem IsLocalized.exists_lintegral_le (h : IsLocalized S ρ μ V) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ≥ γ₀, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S,
      ∫⁻ y in S, ENNReal.ofReal (V k y ^ β / (1 + k * ρ x y) ^ γ) ∂μ ≤
        ENNReal.ofReal (C * V k x ^ (β - 1)) := by
  obtain ⟨C₁, q, hC₁, hq, hV⟩ := h.exists_size_le
  obtain ⟨C₂, Q, hC₂, hQ, hμ⟩ := h.exists_measure_le
  refine ⟨q * β + Q + 1, by positivity, fun γ hγ ↦ ?_⟩
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  set D : ℝ := C₁ ^ β * C₂ * 2 ^ (q * β + γ)
  refine ⟨D * 2, by positivity, fun k hk x hx ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hVx := h.size_pos k hk x hx
  -- the dyadic shells
  set T : ℕ → Set (Rn n) := fun l ↦
    {y ∈ S | k * ρ x y < 2 ^ l ∧ (2 : ℝ) ^ ((l : ℝ) - 1) ≤ 1 + k * ρ x y}
  have hcover : S ⊆ ⋃ l, T l := by
    intro y hy
    have h0 : (0 : ℝ) ≤ k * ρ x y := mul_nonneg hk0.le (h.dist_nonneg x hx y hy)
    have hex : ∃ l : ℕ, k * ρ x y < 2 ^ l := pow_unbounded_of_one_lt _ one_lt_two
    classical
    refine mem_iUnion.2 ⟨Nat.find hex, hy, Nat.find_spec hex, ?_⟩
    rcases hl : Nat.find hex with _ | m
    · refine le_trans ?_ (le_add_of_nonneg_right h0)
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
    · have hm := Nat.find_min hex (show m < Nat.find hex by omega)
      rw [Nat.cast_add_one, add_sub_cancel_right, Real.rpow_natCast]
      linarith [not_lt.1 hm]
  have hshell : ∀ l : ℕ, ∫⁻ y in T l, ENNReal.ofReal (V k y ^ β / (1 + k * ρ x y) ^ γ) ∂μ ≤
      ENNReal.ofReal (D * V k x ^ (β - 1) * (1 / 2) ^ l) := by
    intro l
    set B : ℝ := (C₁ * V k x * (2 ^ ((l : ℝ) + 1)) ^ q) ^ β / (2 ^ ((l : ℝ) - 1)) ^ γ
    have hbound : ∀ y ∈ T l, ENNReal.ofReal (V k y ^ β / (1 + k * ρ x y) ^ γ) ≤
        ENNReal.ofReal B := by
      rintro y ⟨hy, hlt, hge⟩
      have h0 : (0 : ℝ) ≤ k * ρ x y := mul_nonneg hk0.le (h.dist_nonneg x hx y hy)
      have h2 : 1 + k * ρ x y ≤ (2 : ℝ) ^ ((l : ℝ) + 1) := by
        rw [Real.rpow_add_one two_ne_zero, Real.rpow_natCast]
        linarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := l)]
      have hVy : V k y ≤ C₁ * V k x * (2 ^ ((l : ℝ) + 1)) ^ q :=
        (hV k hk x hx y hy).trans (by gcongr)
      have hVy0 := (h.size_pos k hk y hy).le
      exact ENNReal.ofReal_le_ofReal (by simp only [B]; gcongr)
    have hsub : T l ⊆ distBall ρ S x (2 ^ l / k) := fun y hy ↦
      ⟨hy.1, (lt_div_iff₀' hk0).2 hy.2.1⟩
    refine (setLIntegral_mono measurable_const hbound).trans ?_
    rw [setLIntegral_const]
    refine (mul_le_mul_right ((measure_mono hsub).trans
      (hμ k hk x hx _ (one_le_pow₀ one_le_two))) _).trans ?_
    have hB : 0 ≤ B := by positivity
    rw [← ENNReal.ofReal_mul hB]
    refine ENNReal.ofReal_le_ofReal ?_
    have key : B * (C₂ * (2 ^ l) ^ Q / V k x) =
        D * V k x ^ (β - 1) * 2 ^ ((l : ℝ) * (q * β + Q - γ)) := by
      have h2 : (0 : ℝ) < 2 := two_pos
      have e : (2 : ℝ) ^ (q * β + γ) * 2 ^ ((l : ℝ) * (q * β + Q - γ)) =
          2 ^ (((l : ℝ) + 1) * q * β) * 2 ^ ((l : ℝ) * Q) / 2 ^ (((l : ℝ) - 1) * γ) := by
        rw [← Real.rpow_add h2, ← Real.rpow_add h2, ← Real.rpow_sub h2]
        ring_nf
      simp only [B, D]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₁.le hVx.le,
        Real.rpow_sub_one hVx.ne', ← Real.rpow_natCast 2 l, ← Real.rpow_mul h2.le,
        ← Real.rpow_mul h2.le, ← Real.rpow_mul h2.le, ← Real.rpow_mul h2.le]
      linear_combination (-(C₁ ^ β * V k x ^ β * C₂ / V k x)) * e
    rw [key]
    gcongr
    rw [one_div, inv_pow, ← Real.rpow_natCast 2 l, ← Real.rpow_neg two_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : (0 : ℝ) ≤ l := l.cast_nonneg
    nlinarith
  have hsum : HasSum (fun l : ℕ ↦ D * V k x ^ (β - 1) * (1 / 2) ^ l)
      (D * V k x ^ (β - 1) * 2) := hasSum_geometric_two.mul_left _
  refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans ?_)
  refine (tsum_le_tsum hshell).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by positivity) hsum.summable, hsum.tsum_eq,
    mul_right_comm]

/-- The points of a finite `ε / k`-separated set in a ball of radius `R / k` are at most a constant
that depends on `ε` and `R`. -/
theorem IsLocalized.exists_card_le (h : IsLocalized S ρ μ V) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ Λ : Finset (Rn n), (Λ : Set (Rn n)) ⊆ S →
      ((Λ : Set (Rn n)).Pairwise fun a b ↦ ε / k ≤ ρ a b) → ∀ x ∈ S,
        ((Λ : Set (Rn n)) ∩ distBall ρ S x (R / k)).ncard ≤ N := by
  obtain ⟨M, hM, hsize⟩ := h.exists_size_le_mul |R| (abs_nonneg R)
  obtain ⟨C₂, Q, hC₂, -, hμ⟩ := h.exists_measure_le
  obtain ⟨c, hc, hlow⟩ := h.exists_le_measure (ε / 2) (half_pos hε)
  set R' : ℝ := max 1 (R + ε)
  refine ⟨⌈M * (C₂ * R' ^ Q) / c⌉₊, fun k hk Λ _ hsep x hx ↦ ?_⟩
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hVx := h.size_pos k hk x hx
  set T := Λ.filter (· ∈ distBall ρ S x (R / k)) with hT
  have hTcard : ((Λ : Set (Rn n)) ∩ distBall ρ S x (R / k)).ncard = T.card := by
    rw [← ncard_coe_finset, hT, Finset.coe_filter]
    rfl
  have hmem : ∀ b ∈ T, b ∈ Λ ∧ b ∈ S ∧ ρ x b < R / k := fun b hb ↦
    ⟨(Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2⟩
  have hdisj : (T : Set (Rn n)).PairwiseDisjoint fun b ↦ distBall ρ S b (ε / 2 / k) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 fun y hya hyb ↦ ?_
    obtain ⟨haΛ, haS, -⟩ := hmem a ha
    obtain ⟨hbΛ, hbS, -⟩ := hmem b hb
    have h1 := h.dist_triangle a haS y hya.1 b hbS
    rw [h.dist_comm y hya.1 b hbS] at h1
    have h2 := hsep haΛ hbΛ hab
    have h3 : ε / 2 / k + ε / 2 / k = ε / (k : ℝ) := by ring
    linarith [hya.2, hyb.2]
  have hsub : (⋃ b ∈ T, distBall ρ S b (ε / 2 / k)) ⊆ distBall ρ S x (R' / k) := by
    refine iUnion₂_subset fun b hb y hy ↦ ⟨hy.1, ?_⟩
    obtain ⟨-, hbS, hxb⟩ := hmem b hb
    have h1 := h.dist_triangle x hx b hbS y hy.1
    have h2 : R / k + ε / 2 / k ≤ R' / (k : ℝ) := by
      rw [← add_div]
      gcongr
      exact le_trans (by linarith) (le_max_right _ _)
    linarith [hy.2]
  have hsmall : ∀ b ∈ T, ENNReal.ofReal (c / (M * V k x)) ≤
      μ (distBall ρ S b (ε / 2 / k)) := by
    intro b hb
    obtain ⟨-, hbS, hxb⟩ := hmem b hb
    have hVb := h.size_pos k hk b hbS
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hlow k hk b hbS)
    refine div_le_div_of_nonneg_left hc.le hVb (hsize k hk x hx b hbS ?_)
    exact ((lt_div_iff₀' hk0).1 hxb).le.trans (le_abs_self R)
  have htot : (T.card : ℝ≥0∞) * ENNReal.ofReal (c / (M * V k x)) ≤
      ENNReal.ofReal (C₂ * R' ^ Q / V k x) := by
    refine le_trans ?_ (hμ k hk x hx R' (le_max_left _ _))
    refine le_trans ?_ (measure_mono hsub)
    rw [measure_biUnion_finset hdisj fun b _ ↦ h.measurableSet_distBall b _, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum T _ _ hsmall
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at htot
  have hcard : (T.card : ℝ) ≤ M * (C₂ * R' ^ Q) / c := by
    rw [le_div_iff₀ hc]
    have := mul_le_mul_of_nonneg_right htot (mul_pos hM hVx).le
    field_simp at this
    linarith
  rw [hTcard]
  exact_mod_cast hcard.trans (Nat.le_ceil _)

/-- A ball of radius `R / k` is covered by a bounded number of balls of radius `ε / k` with centres
in it: take a maximal `ε / k`-separated subset. -/
private lemma IsLocalized.exists_cover (h : IsLocalized S ρ μ V) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S, ∃ Λ : Finset (Rn n), Λ.card ≤ N ∧
      (Λ : Set (Rn n)) ⊆ distBall ρ S x (R / k) ∧
        distBall ρ S x (R / k) ⊆ ⋃ b ∈ Λ, distBall ρ S b (ε / k) := by
  obtain ⟨N, hN⟩ := h.exists_card_le hε R
  refine ⟨N, fun k hk x hx ↦ ?_⟩
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  let P : ℕ → Prop := fun m ↦ ∃ Λ : Finset (Rn n), Λ.card = m ∧
    (Λ : Set (Rn n)) ⊆ distBall ρ S x (R / k) ∧
      (Λ : Set (Rn n)).Pairwise fun a b ↦ ε / k ≤ ρ a b
  have hbound : ∀ m, P m → m ≤ N := by
    rintro m ⟨Λ, rfl, hsub, hsep⟩
    have := hN k hk Λ (hsub.trans fun _ hy ↦ hy.1) hsep x hx
    rwa [inter_eq_left.2 hsub, ncard_coe_finset] at this
  have h0 : P 0 := ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨Λ, hcard, hsub, hsep⟩ : P (Nat.findGreatest P N) :=
    Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨Λ, hcard ▸ Nat.findGreatest_le N, hsub, fun y hy ↦ ?_⟩
  by_contra hcon
  have hfar : ∀ b ∈ Λ, ε / k ≤ ρ b y := fun b hb ↦
    not_lt.1 fun hlt ↦ hcon (mem_iUnion₂.2 ⟨b, hb, hy.1, hlt⟩)
  have hyΛ : y ∉ Λ := fun hyΛ ↦ by
    have := hfar y hyΛ
    rw [h.dist_self y hy.1] at this
    exact this.not_gt (div_pos hε hk0)
  have hP : P (Λ.card + 1) := by
    refine ⟨insert y Λ, Finset.card_insert_of_notMem hyΛ, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hy hsub
    · rw [Finset.coe_insert]
      refine hsep.insert fun b hb _ ↦ ⟨?_, hfar b hb⟩
      rw [h.dist_comm y hy.1 b (hsub hb).1]
      exact hfar b hb
  have := Nat.le_findGreatest (hbound _ hP) hP
  omega

/-- A bound of the measure `ν` on the balls of radius `ε / k` gives a bound on the balls of radius
`R / k`. -/
theorem IsLocalized.exists_measure_ball_le (h : IsLocalized S ρ μ V) {ε : ℝ} (hε : 0 < ε)
    (R : ℝ) :
    ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ (ν : Measure (Rn n)) (A : ℝ≥0),
      (∀ x ∈ S, ν (distBall ρ S x (ε / k)) ≤ A * ENNReal.ofReal (V k x)⁻¹) →
        ∀ x ∈ S, ν (distBall ρ S x (R / k)) ≤ C * A * ENNReal.ofReal (V k x)⁻¹ := by
  obtain ⟨M, hM, hsize⟩ := h.exists_size_le_mul |R| (abs_nonneg R)
  obtain ⟨N, hN⟩ := h.exists_cover hε R
  refine ⟨N * M.toNNReal, fun k hk ν A hν x hx ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hVx := h.size_pos k hk x hx
  obtain ⟨Λ, hcard, hsub, hcov⟩ := hN k hk x hx
  have hterm : ∀ b ∈ Λ, ν (distBall ρ S b (ε / k)) ≤
      A * (ENNReal.ofReal M * ENNReal.ofReal (V k x)⁻¹) := by
    intro b hb
    have hbx := hsub hb
    have hVb := h.size_pos k hk b hbx.1
    refine (hν b hbx.1).trans (mul_le_mul_right ?_ _)
    rw [← ENNReal.ofReal_mul hM.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : V k x ≤ M * V k b := by
      refine hsize k hk b hbx.1 x hx ?_
      rw [h.dist_comm b hbx.1 x hx]
      exact ((lt_div_iff₀' hk0).1 hbx.2).le.trans (le_abs_self R)
    rw [← div_eq_mul_inv, le_div_iff₀ hVx, inv_mul_le_iff₀ hVb, mul_comm]
    exact hle
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_left (Nat.cast_le.2 hcard) _).trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_natCast, ← ENNReal.ofReal.eq_def]
  ring

/-- A measure that satisfies the Carleson condition is σ-finite on `S`. -/
private lemma IsLocalized.sigmaFinite_restrict (h : IsLocalized S ρ μ V) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k) {ν : Measure (Rn n)} {A : ℝ≥0}
    (hν : ∀ x ∈ S, ν (distBall ρ S x (ε / k)) ≤ A * ENNReal.ofReal (V k x)⁻¹) :
    SigmaFinite (ν.restrict S) := by
  rcases S.eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · rw [hS, Measure.restrict_empty]
    infer_instance
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine Measure.FiniteSpanningSetsIn.sigmaFinite (C := univ)
    ⟨fun m ↦ distBall ρ S x₀ (m / k) ∪ Sᶜ, fun _ ↦ trivial, fun m ↦ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := h.exists_measure_ball_le hε (m : ℝ)
    rw [Measure.restrict_apply' h.measurableSet, union_inter_distrib_right, compl_inter_self,
      union_empty]
    refine (measure_mono inter_subset_left).trans_lt ((hC k hk ν A hν x₀ hx₀).trans_lt ?_)
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
      ENNReal.ofReal_lt_top
  · refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ?_
    by_cases hy : y ∈ S
    · obtain ⟨m, hm⟩ := exists_nat_gt (k * ρ x₀ y)
      exact ⟨m, Or.inl ⟨hy, (lt_div_iff₀' hk0).2 hm⟩⟩
    · exact ⟨0, Or.inr hy⟩

/-- The kernel `V_k(x) (1 + k ρ(x, y))^{-γ}` is bounded by an integral over the ball of centre `x`
and radius `ε / k`: the average used in the proof of Theorem 6. -/
private lemma IsLocalized.exists_size_le_setLIntegral (h : IsLocalized S ρ μ V) {γ ε : ℝ}
    (hγ : 0 ≤ γ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 1 ≤ k → ∀ x ∈ S, ∀ y ∈ S,
      ENNReal.ofReal (V k x / (1 + k * ρ x y) ^ γ) ≤ ENNReal.ofReal D *
        ∫⁻ z in distBall ρ S x (ε / k), ENNReal.ofReal (V k z ^ 2 / (1 + k * ρ z y) ^ γ) ∂μ := by
  obtain ⟨M, hM, hsize⟩ := h.exists_size_le_mul ε hε.le
  obtain ⟨c, hc, hlow⟩ := h.exists_le_measure ε hε
  set D : ℝ := M ^ 2 * (1 + ε) ^ γ / c with hDdef
  have hD : 0 < D := by positivity
  refine ⟨D, hD, fun k hk x hx y hy ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hVx := h.size_pos k hk x hx
  have hxy : (0 : ℝ) ≤ k * ρ x y := mul_nonneg hk0.le (h.dist_nonneg x hx y hy)
  set w : ℝ := V k x / (1 + k * ρ x y) ^ γ with hw
  have : 0 ≤ w := by positivity
  set a : ℝ := w * (V k x / c) with ha
  have ha0 : 0 ≤ a := by positivity
  have h1 : ENNReal.ofReal w ≤ ENNReal.ofReal a * μ (distBall ρ S x (ε / k)) := by
    refine le_trans ?_ (mul_le_mul_right (hlow k hk x hx) _)
    rw [← ENNReal.ofReal_mul ha0]
    refine le_of_eq (congrArg _ ?_)
    rw [ha]
    field_simp
  have h2 : ∀ z ∈ distBall ρ S x (ε / k), ENNReal.ofReal a ≤
      ENNReal.ofReal D * ENNReal.ofReal (V k z ^ 2 / (1 + k * ρ z y) ^ γ) := by
    rintro z ⟨hz, hxz⟩
    have hzx : k * ρ z x ≤ ε := by
      rw [h.dist_comm z hz x hx]
      exact ((lt_div_iff₀' hk0).1 hxz).le
    have hVz := h.size_pos k hk z hz
    have hzy : (0 : ℝ) ≤ k * ρ z y := mul_nonneg hk0.le (h.dist_nonneg z hz y hy)
    have hV : V k x ≤ M * V k z := hsize k hk z hz x hx hzx
    have hdist : 1 + k * ρ z y ≤ (1 + ε) * (1 + k * ρ x y) := by
      have := mul_le_mul_of_nonneg_left (h.dist_triangle z hz x hx y hy) hk0.le
      nlinarith [mul_nonneg hε.le hxy]
    have hpow : (1 + k * ρ z y) ^ γ ≤ (1 + ε) ^ γ * (1 + k * ρ x y) ^ γ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      gcongr
    rw [← ENNReal.ofReal_mul hD.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : a = V k x ^ 2 / (c * (1 + k * ρ x y) ^ γ) := by
      rw [ha, hw]
      ring
    have e2 : D * (V k z ^ 2 / (1 + k * ρ z y) ^ γ) =
        (M * V k z) ^ 2 * (1 + ε) ^ γ / (c * (1 + k * ρ z y) ^ γ) := by
      rw [hDdef]
      ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    calc V k x ^ 2 * (c * (1 + k * ρ z y) ^ γ)
        ≤ (M * V k z) ^ 2 * (c * ((1 + ε) ^ γ * (1 + k * ρ x y) ^ γ)) := by gcongr
      _ = (M * V k z) ^ 2 * (1 + ε) ^ γ * (c * (1 + k * ρ x y) ^ γ) := by ring
  refine h1.trans ?_
  rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' (h.measurableSet_distBall _ _) h2

/-- The estimate of the integral in `x` of the kernel `V_k(x) (1 + k ρ(x, y))^{-γ}` against a
Carleson measure, used in the proof of Theorem 6. -/
private lemma IsLocalized.exists_lintegral_size_le (h : IsLocalized S ρ μ V) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ≥ γ₀, ∀ ε > (0 : ℝ), ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k →
      ∀ (ν : Measure (Rn n)) (A : ℝ≥0),
        (∀ x ∈ S, ν (distBall ρ S x (ε / k)) ≤ A * ENNReal.ofReal (V k x)⁻¹) →
          ∀ y ∈ S, ∫⁻ x in S, ENNReal.ofReal (V k x / (1 + k * ρ x y) ^ γ) ∂ν ≤ C * A := by
  obtain ⟨γ₀, hγ₀, hB⟩ := h.exists_lintegral_le zero_le_one
  refine ⟨γ₀, hγ₀, fun γ hγ ε hε ↦ ?_⟩
  have hγ0 : 0 ≤ γ := hγ₀.le.trans hγ
  obtain ⟨C₃, -, hI⟩ := hB γ hγ
  obtain ⟨D, hD, hav⟩ := h.exists_size_le_setLIntegral hγ0 hε
  refine ⟨(D * C₃).toNNReal, fun k hk ν A hν y hy ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have := h.isFiniteMeasure
  have := h.sigmaFinite_restrict hε hk hν
  set G : Rn n → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (V k z ^ 2 / (1 + k * ρ z y) ^ γ)
  have hG : Measurable G := by
    have h1 : Measurable fun z ↦ ρ z y :=
      h.measurable_dist.comp (measurable_id.prodMk measurable_const)
    have h2 := h.measurable_size k
    exact ((h2.pow_const 2).div ((measurable_const.add
      (measurable_const.mul h1)).pow_const γ)).ennreal_ofReal
  set E : Set (Rn n × Rn n) := {p | ρ p.1 p.2 < ε / k}
  have hE : MeasurableSet E := measurableSet_lt h.measurable_dist measurable_const
  set F : Rn n → Rn n → ℝ≥0∞ := fun x z ↦ E.indicator (fun p ↦ G p.2) (x, z)
  have hF : Measurable (Function.uncurry F) := (hG.comp measurable_snd).indicator hE
  -- the value at `x` is bounded by an average over the ball of centre `x`
  have hpoint : ∀ x ∈ S, ENNReal.ofReal (V k x / (1 + k * ρ x y) ^ γ) ≤
      ENNReal.ofReal D * ∫⁻ z in S, F x z ∂μ := by
    intro x hx
    refine (hav k hk x hx y hy).trans (mul_le_mul_right ?_ _)
    refine le_trans (le_of_eq ?_) (lintegral_mono_set fun z (hz : z ∈ distBall ρ S x (ε / k)) ↦
      hz.1)
    exact setLIntegral_congr_fun (h.measurableSet_distBall _ _) fun z hz ↦
      (indicator_of_mem (show (x, z) ∈ E from hz.2) fun p ↦ G p.2).symm
  have hFl : Measurable fun x ↦ ∫⁻ z in S, F x z ∂μ := hF.lintegral_prod_right'
  refine (setLIntegral_mono (hFl.const_mul _) hpoint).trans ?_
  rw [lintegral_const_mul _ hFl, lintegral_lintegral_swap hF.aemeasurable]
  -- integrate first in the variable of `ν`
  have hinner : ∀ z ∈ S, ∫⁻ x in S, F x z ∂ν ≤
      A * ENNReal.ofReal (V k z / (1 + k * ρ y z) ^ γ) := by
    intro z hz
    have hVz := h.size_pos k hk z hz
    have hB : MeasurableSet {x | ρ x z < ε / k} :=
      measurableSet_lt (h.measurable_dist.comp (measurable_id.prodMk measurable_const))
        measurable_const
    have e : (fun x ↦ F x z) = {x | ρ x z < ε / k}.indicator fun _ ↦ G z := rfl
    have hset : {x | ρ x z < ε / k} ∩ S = distBall ρ S z (ε / k) := by
      ext x
      refine ⟨fun hx ↦ ⟨hx.2, ?_⟩, fun hx ↦ ⟨?_, hx.1⟩⟩
      · rw [h.dist_comm z hz x hx.2]
        exact hx.1
      · change ρ x z < ε / k
        rw [h.dist_comm x hx.1 z hz]
        exact hx.2
    rw [e, lintegral_indicator_const hB, Measure.restrict_apply hB, hset]
    refine (mul_le_mul_right (hν z hz) _).trans_eq ?_
    have hzy : (0 : ℝ) ≤ k * ρ z y := mul_nonneg hk0.le (h.dist_nonneg z hz y hy)
    rw [mul_left_comm]
    simp only [G]
    rw [← ENNReal.ofReal_mul (by positivity), h.dist_comm y hy z hz]
    refine congrArg _ (congrArg _ ?_)
    field_simp
  refine (mul_le_mul_right (setLIntegral_mono' h.measurableSet hinner) _).trans ?_
  have hm : Measurable fun z ↦ ENNReal.ofReal (V k z / (1 + k * ρ y z) ^ γ) := by
    have h1 : Measurable fun z ↦ ρ y z := h.measurable_dist.comp measurable_prodMk_left
    exact ((h.measurable_size k).div ((measurable_const.add
      (measurable_const.mul h1)).pow_const γ)).ennreal_ofReal
  have hI' := hI k hk y hy
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at hI'
  rw [lintegral_const_mul _ hm]
  refine (mul_le_mul_right (mul_le_mul_right hI' _) _).trans_eq ?_
  rw [← ENNReal.ofReal.eq_def, ENNReal.ofReal_mul hD.le]
  ring

/-- **Sufficiency of the Carleson condition**, abstract form of the proof of Theorem 6: if a
function `f` is bounded by the integral of `g` against the kernel `V_k(x) (1 + k ρ(x, y))^{-γ}`, and
the measure `ν` satisfies `ν(B(x, ε / k)) ≤ A / V_k(x)`, then `∫ f dν ≤ C A ∫ g dμ`. -/
theorem IsLocalized.exists_lintegral_le_of_ball (h : IsLocalized S ρ μ V) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ≥ γ₀, ∀ ε > (0 : ℝ), ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k →
      ∀ (ν : Measure (Rn n)) (A : ℝ≥0),
        (∀ x ∈ S, ν (distBall ρ S x (ε / k)) ≤ A * ENNReal.ofReal (V k x)⁻¹) →
          ∀ f g : Rn n → ℝ≥0∞, Measurable g →
            (∀ x ∈ S, f x ≤ ∫⁻ y in S, ENNReal.ofReal (V k x / (1 + k * ρ x y) ^ γ) * g y ∂μ) →
              ∫⁻ x in S, f x ∂ν ≤ C * A * ∫⁻ y in S, g y ∂μ := by
  obtain ⟨γ₀, hγ₀, hB⟩ := h.exists_lintegral_size_le
  refine ⟨γ₀, hγ₀, fun γ hγ ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hB γ hγ ε hε
  refine ⟨C, fun k hk ν A hν f g hg hf ↦ ?_⟩
  have := h.isFiniteMeasure
  have := h.sigmaFinite_restrict hε hk hν
  set w : Rn n → Rn n → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (V k x / (1 + k * ρ x y) ^ γ)
  have hw : Measurable (Function.uncurry w) :=
    (((h.measurable_size k).comp measurable_fst).div ((measurable_const.add
      (measurable_const.mul h.measurable_dist)).pow_const γ)).ennreal_ofReal
  have hwg : Measurable (Function.uncurry fun x y ↦ w x y * g y) :=
    hw.mul (hg.comp measurable_snd)
  have hwl : Measurable fun x ↦ ∫⁻ y in S, w x y * g y ∂μ := hwg.lintegral_prod_right'
  refine (setLIntegral_mono hwl hf).trans ?_
  rw [lintegral_lintegral_swap hwg.aemeasurable, ← lintegral_const_mul _ hg]
  refine setLIntegral_mono (hg.const_mul _) fun y hy ↦ ?_
  have hwy : Measurable fun x ↦ w x y := hw.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_mul_const _ hwy]
  exact mul_le_mul_left (hC k hk ν A hν y hy) _

/-- The measures `∑ δ_a / β(a)` of separated finite sets satisfy the Carleson condition. -/
theorem IsLocalized.exists_sum_dirac_le (h : IsLocalized S ρ μ V) {ε c : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (R : ℝ) :
    ∃ A : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ (Λ : Finset (Rn n)) (β : Rn n → ℝ), (Λ : Set (Rn n)) ⊆ S →
      ((Λ : Set (Rn n)).Pairwise fun a b ↦ ε / k ≤ ρ a b) → (∀ a ∈ Λ, c * V k a ≤ β a) →
        ∀ x ∈ S, (∑ a ∈ Λ, ENNReal.ofReal (β a)⁻¹ • Measure.dirac a) (distBall ρ S x (R / k)) ≤
          A * ENNReal.ofReal (V k x)⁻¹ := by
  obtain ⟨M, hM, hsize⟩ := h.exists_size_le_mul |R| (abs_nonneg R)
  obtain ⟨N, hN⟩ := h.exists_card_le hε R
  refine ⟨N * (M / c).toNNReal, fun k hk Λ β hΛ hsep hβ x hx ↦ ?_⟩
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hVx := h.size_pos k hk x hx
  set B := distBall ρ S x (R / k)
  have hBm : MeasurableSet B := h.measurableSet_distBall _ _
  have hcard : (Λ.filter (· ∈ B)).card ≤ N := by
    refine le_trans (le_of_eq ?_) (hN k hk Λ hΛ hsep x hx)
    rw [← ncard_coe_finset, Finset.coe_filter]
    rfl
  have hterm : ∀ a ∈ Λ.filter (· ∈ B), ENNReal.ofReal (β a)⁻¹ ≤
      ENNReal.ofReal (M / c) * ENNReal.ofReal (V k x)⁻¹ := by
    intro a ha
    obtain ⟨haΛ, haB⟩ := Finset.mem_filter.1 ha
    have := h.size_pos k hk a haB.1
    have hle : V k x ≤ M * V k a := by
      refine hsize k hk a haB.1 x hx ?_
      rw [h.dist_comm a haB.1 x hx]
      exact ((lt_div_iff₀' hk0).1 haB.2).le.trans (le_abs_self R)
    have hβa : c * V k x / M ≤ β a := by
      refine le_trans ?_ (hβ a haΛ)
      rw [div_le_iff₀ hM, mul_assoc, mul_comm (V k a)]
      exact mul_le_mul_of_nonneg_left hle hc.le
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((inv_anti₀ (by positivity) hβa).trans_eq ?_)
    field_simp
  have hsum : (∑ a ∈ Λ, ENNReal.ofReal (β a)⁻¹ • Measure.dirac a) B =
      ∑ a ∈ Λ.filter (· ∈ B), ENNReal.ofReal (β a)⁻¹ := by
    rw [sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ hBm, smul_eq_mul]
    by_cases ha : a ∈ B <;> simp [ha]
  rw [hsum]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_left (Nat.cast_le.2 hcard) _).trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_natCast, ← ENNReal.ofReal.eq_def]
  ring

end PolyInterp
