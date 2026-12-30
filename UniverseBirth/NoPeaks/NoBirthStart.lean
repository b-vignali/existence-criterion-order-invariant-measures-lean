/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.BirthClock
public import UniverseBirth.Threshold.NoBirth.Departure
public import UniverseBirth.Threshold.NoBirth.LowSetTools

/-!
# The start of the descent

A down-set with about `e^J` elements, where `J` is slightly less than a level at which `ℓ` is not small, has its highest
elements at most a constant above `J`, and the volumes before them add up to `O(e^J)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

open RDep

variable {d : ℕ} {ξ : ℝ}

namespace NStart

/-- The largest index of the cells considered at the level `k`. -/
noncomputable def rad (h : ℝ) (k : ℕ) : ℕ := ⌈(2 * ((k : ℝ) + 2)) ^ 4 / h⌉₊

/-- The columns up to the level `k` over the cells of mesh `h` have enough events. -/
def Mn (U : Mon d ξ) (S : Set (Mink d)) (h : ℝ) (k : ℕ) : Prop :=
  ∀ j ∈ RDep.cells d (rad h k), ∀ n : ℕ, (S ∩ RDep.column (U.time k) h j).encard ≤ n → Real.exp k * h ^ d / 2 < n

lemma mass_ge {h : ℝ} {k : ℕ} (h1 : Real.exp (-(1 / (10 * ((d : ℝ) + 1)) * k)) ≤ h) :
    Real.exp (9 / 10 * k) ≤ Real.exp k * h ^ d := by
  have h3 := pow_le_pow_left₀ (Real.exp_pos _).le h1 d
  rw [← Real.exp_nat_mul] at h3
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h4 : -((k : ℝ) / 10) ≤ d * -(1 / (10 * ((d : ℝ) + 1)) * k) := by
    have : (d : ℝ) / (d + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h5 : d * -(1 / (10 * ((d : ℝ) + 1)) * k) = -(d / (d + 1) * (k / 10)) := by field_simp
    rw [h5]
    exact neg_le_neg (mul_le_of_le_one_left (by linarith) this)
  calc Real.exp (9 / 10 * k) = Real.exp k * Real.exp (-(k / 10)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 h4).trans h3) (Real.exp_pos _).le

lemma eventually_card : ∀ᶠ s : ℝ in atTop, ∀ h : ℝ, 0 < h → Real.exp (-(1 / (4 * ((d : ℝ) + 1)) * s)) ≤ h →
    ((RDep.cells d ⌈(2 * (s + 2)) ^ 4 / h⌉₊).card : ℝ) ≤ Real.exp s := by
  set ε : ℝ := 1 / (4 * (d + 1)) with hεd
  have hε : 0 < ε := by positivity
  have h1 := (isLittleO_pow_exp_pos_mul_atTop 4 hε).def (show (0 : ℝ) < 1 / 81 by norm_num)
  filter_upwards [h1, eventually_ge_atTop 4,
    eventually_ge_atTop (2 / ε)] with s h1 h3 h4 h hm h2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  rw [div_le_iff₀ hε] at h4
  set y := Real.exp (ε * s)
  have hy : 3 ≤ y := by linarith [Real.add_one_le_exp (ε * s)]
  have h5 : (2 * (s + 2)) ^ 4 ≤ y := by
    have := pow_le_pow_left₀ (by linarith) (show 2 * (s + 2) ≤ 3 * s by linarith) 4
    rw [mul_pow] at this; linarith
  have h6 : (2 * (s + 2)) ^ 4 / h ≤ y * y := by
    rw [div_le_iff₀ hm]
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at h2
    have : y * 1 ≤ y * (h * y) := mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have h7 : (⌈(2 * (s + 2)) ^ 4 / h⌉₊ : ℝ) ≤ y * y + 1 := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have h8 : 2 * (⌈(2 * (s + 2)) ^ 4 / h⌉₊ : ℝ) + 1 ≤ y ^ 4 := by nlinarith [mul_self_nonneg (y * y - 3)]
  rw [card_cells]
  push_cast
  calc (2 * (⌈(2 * (s + 2)) ^ 4 / h⌉₊ : ℝ) + 1) ^ d ≤ (y ^ 4) ^ d := pow_le_pow_left₀ (by positivity) h8 d
    _ = Real.exp (d / (d + 1) * s) := by
      rw [← pow_mul, ← Real.exp_nat_mul, hεd]; congr 1; push_cast; field_simp
    _ ≤ Real.exp s := Real.exp_le_exp.2 (mul_le_of_le_one_left (by linarith)
        ((div_le_one (by positivity)).2 (by linarith)))

/-- **Enough events in all the columns near the center**, almost surely, at large levels. -/
lemma ae_mn (U : Mon d ξ) {h : ℕ → ℝ} (hh : ∀ k, 0 < h k)
    (hl : ∀ᶠ k : ℕ in atTop, Real.exp (-(1 / (10 * ((d : ℝ) + 1)) * k)) ≤ h k)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)}
    (hX : IsPoissonProcess U.μ Pr X) : ∀ᵐ ω ∂Pr, ∀ᶠ k : ℕ in atTop, Mn U (X ω) (h k) k := by
  have hs : Summable fun k : ℕ => Real.exp (-(k : ℝ)) := Real.summable_exp_neg_nat
  have key : ∀ᵐ ω ∂Pr, ∀ᶠ k : ℕ in atTop, ω ∉ {ω | ∃ j ∈ RDep.cells d (rad (h k) k),
      (X ω ∩ RDep.column (U.time k) (h k) j).encard ≤ ⌊Real.exp k * h k ^ d / 2⌋₊} := by
    refine ae_eventually_not hs ?_
    have h1 := (isLittleO_pow_exp_pos_mul_atTop 1 (show (0 : ℝ) < 9 / 10 by norm_num)).def
      (show (0 : ℝ) < 1 / 16 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, hl,
      tendsto_natCast_atTop_atTop.eventually (eventually_card (d := d)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (U.v U.η₁))] with k h1 h2 h3 h4
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, pow_one] at h1
    have hk0 := hh k
    have h2' := mass_ge h2
    have h3' := h3 (h k) hk0 (le_trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) d])) (Nat.cast_nonneg k)))) h2)
    obtain ⟨m, hm'⟩ : ∃ m, m = Real.exp k * h k ^ d := ⟨_, rfl⟩
    rw [← hm'] at h2' ⊢
    have hm : 0 < m := (Real.exp_pos _).trans_le h2'
    have h5 : {ω | ∃ j ∈ RDep.cells d (rad (h k) k), (X ω ∩ RDep.column (U.time k) (h k) j).encard ≤ ⌊m / 2⌋₊} ⊆
        ⋃ j ∈ RDep.cells d (rad (h k) k), {ω | (X ω ∩ RDep.column (U.time k) (h k) j).encard ≤ ⌊m / 2⌋₊} := by
      rintro ω ⟨j, hj, h⟩
      exact mem_iUnion₂.2 ⟨j, hj, h⟩
    have h6 : ∀ j ∈ RDep.cells d (rad (h k) k), Pr {ω | (X ω ∩ RDep.column (U.time k) (h k) j).encard ≤ ⌊m / 2⌋₊}
        ≤ ENNReal.ofReal (Real.exp (-(2 * k))) := by
      intro j _
      have h7 : U.μ (RDep.column (U.time k) (h k) j) = ENNReal.ofReal m := by
        have h := U.vol _ (U.le_time_iff.2 h4) _ (RDep.measurableSet_cell hk0 j)
        rw [RDep.volume_cell hk0, U.v_time, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← hm'] at h
        exact h
      have h8 : (U.μ (RDep.column (U.time k) (h k) j)).toReal = m := by rw [h7, ENNReal.toReal_ofReal hm.le]
      refine (prob_few hX (RDep.measurableSet_column _ hk0 j) (h7 ▸ ENNReal.ofReal_lt_top) ?_).trans ?_
      · rw [h8]
        have := Nat.floor_le (show 0 ≤ m / 2 by positivity)
        linarith
      · rw [h8]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
    refine (measure_mono h5).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h6).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h3' (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  filter_upwards [key] with ω hω
  filter_upwards [hω] with k hk j hj n hn
  have h1 : ⌊Real.exp k * h k ^ d / 2⌋₊ < n := by
    by_contra hc
    exact hk ⟨j, hj, hn.trans (by exact_mod_cast not_lt.1 hc)⟩
  have := hh k
  exact (Nat.floor_lt (by positivity)).1 h1

/-- The time between two levels. -/
lemma gap (U : Mon d ξ) {k Γ : ℝ} (hΓ : 0 < Γ) (hg : ∀ t, U.time k ≤ t → t ≤ U.time (k + 1) → U.g t ≤ Γ) :
    1 / Γ ≤ U.time (k + 1) - U.time k := by
  have hle : U.time k ≤ U.time (k + 1) := U.time_strictMono.monotone (by linarith)
  have h2 := (convex_Icc (U.time k) (U.time (k + 1))).image_sub_le_mul_sub_of_deriv_le
    U.v_continuous.continuousOn (fun x _ => (U.deriv_v x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(U.deriv_v x).deriv]; exact hg x (interior_subset hx).1 (interior_subset hx).2)
    _ (left_mem_Icc.2 hle) _ (right_mem_Icc.2 hle) hle
  rw [U.v_time, U.v_time] at h2
  rw [div_le_iff₀ hΓ]; linarith

/-- The cell of `z`. -/
noncomputable def ix (h : ℝ) (z : Mink d) : Fin d → ℤ := fun i => ⌊z.x i / h⌋

variable {U : Mon d ξ} {S : Set (Mink d)}

open Classical in
/-- The past of an element of `D` has at least half of the expected number of events. -/
lemma Mn.le_card {h : ℝ} {k : ℕ} (hm : Mn U S h k) (hh : 0 < h) {D : Finset S} (hD : IsLowerSet (D : Set S)) {z : S}
    (hz : z ∈ D) (hk : (k : ℝ) + 1 ≤ U.v (z : Mink d).t) (hgap : √d * h ≤ U.time (k + 1) - U.time k)
    (hx : ‖(z : Mink d).x‖ ≤ (2 * ((k : ℝ) + 2)) ^ 4) :
    Real.exp k * h ^ d / 2 ≤ (D.filter fun w : S => (w : Mink d) ∈ RDep.column (U.time k) h (ix h (z : Mink d))).card := by
  refine (hm (ix h (z : Mink d)) (RDep.mem_cells hh ?_) _ ?_).le
  · exact le_trans (div_le_div_of_nonneg_right hx hh.le) (Nat.le_ceil _)
  · have h3 : S ∩ RDep.column (U.time k) h (ix h (z : Mink d)) ⊆ Subtype.val ''
        ((D.filter fun w : S => (w : Mink d) ∈ RDep.column (U.time k) h (ix h (z : Mink d)) : Finset S) : Set S) := by
      rintro w ⟨hw, hwc⟩
      refine ⟨⟨w, hw⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, hwc⟩), rfl⟩
      have h6 : U.time (k + 1) ≤ (z : Mink d).t := U.time_le_iff.2 hk
      have h7 : w ≤ (z : Mink d) := RDep.column_subset_Iic hh (fun i => rfl) (by linarith) hwc
      exact hD (show (⟨w, hw⟩ : S) ≤ z from h7) hz
    refine (encard_le_encard h3).trans ((encard_image_le _ _).trans ?_)
    rw [encard_coe_eq_coe_finsetCard]

/-- **The volumes before the highest elements.** -/
lemma tips {h L G J w : ℝ} {k₀ : ℕ} (hh : 0 < h) (hm : ∀ k : ℕ, k₀ ≤ k → Mn U S h k) (hG : 0 < G) (hw : U.g (U.time w) ≤ G)
    (hhL : √d * h * (Real.exp (L + 2) * G) ≤ 1) (hη : U.v U.η₁ + 2 ≤ w - L) (hk₀ : k₀ + 2 ≤ w - L) (hL : 0 ≤ L)
    {D : Finset S} (hD : IsLowerSet (D : Set S)) (hc : (D.card : ℝ) ≤ 2 * Real.exp J) {F : Finset S} (hF : F ⊆ D)
    (hF1 : ∀ x ∈ F, ∀ y ∈ F, ix h (x : Mink d) = ix h (y : Mink d) → x = y)
    (hF2 : ∀ x ∈ F, w - L ≤ U.v (x : Mink d).t ∧ ‖(x : Mink d).x‖ ≤ (2 * (w - L)) ^ 4) :
    ∑ x ∈ F, Real.exp (min (U.v (x : Mink d).t) w) ≤ 4 * Real.exp 2 / h ^ d * Real.exp J := by
  classical
  have h1le := U.one_le_v
  let kz : S → ℕ := fun x => ⌊min (U.v (x : Mink d).t) w⌋₊ - 1
  have hkz : ∀ x ∈ F, (kz x : ℝ) + 1 ≤ min (U.v (x : Mink d).t) w ∧ min (U.v (x : Mink d).t) w < kz x + 2 := fun x hx => by
    have h0 : w - L ≤ min (U.v (x : Mink d).t) w := le_min (hF2 x hx).1 (by linarith)
    have h1 : 1 ≤ ⌊min (U.v (x : Mink d).t) w⌋₊ := Nat.le_floor (by push_cast; linarith)
    have h2 : ((kz x : ℕ) : ℝ) = ⌊min (U.v (x : Mink d).t) w⌋₊ - 1 := by
      simp only [kz]; rw [Nat.cast_sub h1, Nat.cast_one]
    rw [h2]
    constructor
    · linarith [Nat.floor_le (show 0 ≤ min (U.v (x : Mink d).t) w by linarith)]
    · linarith [Nat.lt_floor_add_one (min (U.v (x : Mink d).t) w)]
  have hone : ∀ x ∈ F, Real.exp (min (U.v (x : Mink d).t) w) ≤ 2 * Real.exp 2 / h ^ d *
      (D.filter fun q : S => (q : Mink d) ∈ RDep.column (U.time (kz x)) h (ix h (x : Mink d))).card := by
    intro x hx
    obtain ⟨h1, h2⟩ := hkz x hx
    obtain ⟨h3, h4⟩ := hF2 x hx
    have h0 : w - L ≤ min (U.v (x : Mink d).t) w := le_min h3 (by linarith)
    have h5 : w - L - 2 ≤ kz x := by linarith
    have h6 : k₀ ≤ kz x := by have : (k₀ : ℝ) ≤ kz x := by linarith
                              exact_mod_cast this
    have hΓ : 0 < Real.exp (L + 2) * G := by positivity
    have hgap := gap U (k := kz x) hΓ (fun t ht1 ht2 => by
      have a1 := U.time_le_iff.1 ht1
      have a2 := U.le_time_iff.1 ht2
      have a3 := min_le_right (U.v (x : Mink d).t) w
      have a4 : U.η₁ ≤ t := U.v_strictMono.le_iff_le.1 (by linarith)
      have a5 := U.inv_g_le a4 (show t ≤ U.time w from U.le_time_iff.2 (by linarith))
      rw [U.v_time] at a5
      have a6 := U.g_pos t
      have a7 := U.g_pos (U.time w)
      rw [mul_one_div, div_le_div_iff₀ a7 a6, one_mul] at a5
      exact a5.trans (mul_le_mul (Real.exp_le_exp.2 (by linarith)) hw a7.le (Real.exp_pos _).le))
    have h7 := (hm _ h6).le_card hh hD (hF hx) (h1.trans (min_le_left _ _)) (le_trans (by
      rw [le_div_iff₀ hΓ]; exact hhL) hgap) (h4.trans (pow_le_pow_left₀ (by linarith) (by linarith) 4))
    have h8 : Real.exp (min (U.v (x : Mink d).t) w) ≤ Real.exp 2 * Real.exp (kz x) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * Real.exp 2 / h ^ d by positivity)
    refine h8.trans (le_trans (le_of_eq ?_) h9)
    field_simp
  have hdis : ∑ x ∈ F, (D.filter fun q : S => (q : Mink d) ∈ RDep.column (U.time (kz x)) h (ix h (x : Mink d))).card ≤ D.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun x _ => Finset.filter_subset _ _)
    · intro x hx y hy hxy
      refine Finset.disjoint_left.2 fun q hq1 hq2 => hxy (hF1 x hx y hy ?_)
      have b1 := (Finset.mem_filter.1 hq1).2.2
      have b2 := (Finset.mem_filter.1 hq2).2.2
      funext i; exact (b1 i).symm.trans (b2 i)
  have hdis' : ∑ x ∈ F, ((D.filter fun q : S => (q : Mink d) ∈ RDep.column (U.time (kz x)) h (ix h (x : Mink d))).card : ℝ) ≤ D.card := by
    exact_mod_cast hdis
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hdis'.trans hc) (by positivity)).trans (le_of_eq (by ring))

/-- **A down-set of at most `2 e^J` elements is low far from the center.** -/
lemma far {k₀ : ℕ} (hξ : 0 < ξ) (hm : ∀ k : ℕ, k₀ ≤ k → Mn U S (Real.exp (-(2 * ξ * k))) k)
    (hms : ∀ k : ℕ, k₀ ≤ k → Real.exp (9 / 10 * k) ≤ Real.exp k * Real.exp (-(2 * ξ * k)) ^ d ∧
      U.v U.η₁ ≤ k ∧ √d ≤ Real.exp (ξ * k - ξ)) {J : ℝ} (hJ8 : 8 ≤ J) (hJ : k₀ ≤ J)
    {D : Finset S} (hD : IsLowerSet (D : Set S)) (hc : (D.card : ℝ) ≤ 2 * Real.exp J) : U.Far J D := by
  classical
  intro z hz hx
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr'⟩ : ∃ r, r = ‖(z : Mink d).x‖ ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  rw [← hr'] at hcon
  have hx0 : 0 ≤ ‖(z : Mink d).x‖ := norm_nonneg _
  have hr0 : 0 ≤ r := hr' ▸ Real.rpow_nonneg hx0 _
  have hr : r ^ 3 = ‖(z : Mink d).x‖ := by
    rw [hr', ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hrJ : 2 * J < r := by
    by_contra h1
    have h2 := pow_le_pow_left₀ hr0 (not_lt.1 h1) 3
    have h3 : (2 * J) ^ 3 ≤ J ^ 4 := by
      have : 0 ≤ J ^ 3 * (J - 8) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊r⌋₊ - 1 := ⟨_, rfl⟩
  have h1 : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h2 : (k : ℝ) = ⌊r⌋₊ - 1 := by rw [hk, Nat.cast_sub h1, Nat.cast_one]
  have h3 := Nat.floor_le hr0
  have h4 := Nat.lt_floor_add_one r
  have hk0 : k₀ ≤ k := by have : (k₀ : ℝ) ≤ k := by linarith
                          exact_mod_cast this
  obtain ⟨m1, m2, m3⟩ := hms k hk0
  have hgap := gap U (k := k) (Real.exp_pos (ξ * (k + 1))) (fun t ht1 ht2 => by
    have a1 := U.time_le_iff.1 ht1
    have a2 := U.le_time_iff.1 ht2
    refine (U.g_le t (U.v_strictMono.le_iff_le.1 (by linarith))).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left a2 hξ.le)
  have h5 := (hm k hk0).le_card (Real.exp_pos _) hD hz (by linarith) (le_trans (by
      rw [one_div, ← Real.exp_neg]
      refine (mul_le_mul_of_nonneg_right m3 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)) hgap) (by
      rw [← hr]
      calc r ^ 3 ≤ (2 * ((k : ℝ) + 2)) ^ 3 := pow_le_pow_left₀ hr0 (by linarith) 3
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num))
  have h6 : ((D.filter fun w : S => (w : Mink d) ∈ RDep.column (U.time k) (Real.exp (-(2 * ξ * k)))
      (ix (Real.exp (-(2 * ξ * k))) (z : Mink d))).card : ℝ) ≤ D.card := by exact_mod_cast Finset.card_filter_le _ _
  have h7 : 4 * Real.exp J < Real.exp (9 / 10 * k) := by
    have e4 : (4 : ℝ) < Real.exp 4 := by linarith [Real.add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num)]
    calc 4 * Real.exp J < Real.exp 4 * Real.exp J := mul_lt_mul_of_pos_right e4 (Real.exp_pos _)
      _ = Real.exp (4 + J) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  linarith

end NStart

end UniverseBirth
