/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.BirthBar
public import UniverseBirth.Threshold.Birth.Existence

/-!
# Existence, for a nondecreasing density
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

namespace Stat

/-- **All the ceilings at once, for real levels**: the levels are those of a fine grid. -/
theorem ae_family_real {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)} 
    (m : ℕ) {R : ℝ → Set (Mink d)} {W : ℝ → Mink d → ℝ} 
    (hS : ∀ᶠ y : ℝ in atTop,
      Pr.real {ω | Real.exp (-Real.exp (y / 4)) < badProb (X ω ∩ R y) (W y) (1 / y ^ 4)} ≤ Real.exp (-Real.exp (y / 8))) :
    ∀ᵐ ω ∂Pr, ∀ᶠ y : ℝ in atTop, ∃ y', y ≤ y' ∧ y' ≤ y + (y ^ m)⁻¹ ∧ y' ≤ ⌊y⌋₊ + 1 ∧
      badProb (X ω ∩ R y') (W y') (1 / y' ^ 4) ≤ Real.exp (-Real.exp (y' / 4)) := by
  have hreal : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ J : ℕ in atTop, P J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  have key := ae_family (Pr := Pr) (X := X) (ι := fun n => Fin ((2 * n) ^ m + 1)) ?_
    (y := fun n i => (n : ℝ) + (i : ℕ) / ((2 * n) ^ m : ℕ)) (R := fun n i => R (n + (i : ℕ) / ((2 * n) ^ m : ℕ)))
    (W := fun n i => W (n + (i : ℕ) / ((2 * n) ^ m : ℕ)))
    (fun n i => le_add_of_nonneg_right (by positivity)) ?_
  · filter_upwards [key] with ω h1
    have h2 := (tendsto_nat_floor_atTop (α := ℝ)).eventually h1
    filter_upwards [h2, eventually_ge_atTop 1] with y h3 h4
    have hn := Nat.floor_le (by linarith : 0 ≤ y)
    have hn' := Nat.lt_floor_add_one y
    have hn1 : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff _).2 h4
    obtain ⟨n, hnd⟩ : ∃ n, n = ⌊y⌋₊ := ⟨_, rfl⟩
    rw [← hnd] at h3 hn hn' hn1 ⊢
    have hK : (0 : ℝ) < ((2 * n) ^ m : ℕ) := by exact_mod_cast pow_pos (by omega) m
    have h5 : 0 ≤ (y - n) * ((2 * n) ^ m : ℕ) := mul_nonneg (by linarith) hK.le
    have h6 : ⌈(y - n) * ((2 * n) ^ m : ℕ)⌉₊ ≤ (2 * n) ^ m := by
      refine Nat.ceil_le.2 (mul_le_of_le_one_left hK.le (by linarith))
    have h7 := Nat.le_ceil ((y - n) * ((2 * n) ^ m : ℕ))
    have h8 := Nat.ceil_lt_add_one h5
    obtain ⟨j, hj⟩ : ∃ j, j = ⌈(y - n) * ((2 * n) ^ m : ℕ)⌉₊ := ⟨_, rfl⟩
    rw [← hj] at h6 h7 h8
    refine ⟨n + (j : ℕ) / ((2 * n) ^ m : ℕ), ?_, ?_, ?_, h3 ⟨j, by omega⟩⟩
    · have := (le_div_iff₀ hK).2 h7; linarith
    · have h9 : (j : ℝ) / ((2 * n) ^ m : ℕ) ≤ (y - n) + (((2 * n) ^ m : ℕ) : ℝ)⁻¹ := by
        rw [div_le_iff₀ hK, add_mul, inv_mul_cancel₀ hK.ne']; exact h8.le
      have h10 : (((2 * n) ^ m : ℕ) : ℝ)⁻¹ ≤ (y ^ m)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        push_cast
        refine pow_le_pow_left₀ (by linarith) ?_ m
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      linarith
    · have : (j : ℝ) / ((2 * n) ^ m : ℕ) ≤ 1 := (div_le_one hK).2 (by exact_mod_cast h6)
      linarith
  · filter_upwards [hreal (eventually_exp_big (m + m + 1) (show (0 : ℝ) < 1 by norm_num)),
      hreal (eventually_ge_atTop 2), hreal (eventually_exp_big 1 (show (0 : ℝ) < 1 / 16 by norm_num))] with n h1 h2 h2'
    rw [Fintype.card_fin]
    rw [one_mul] at h1
    rw [pow_one, show 1 / 16 * (n : ℝ) = n / 16 by ring] at h2'
    refine le_trans ?_ (h1.trans (Real.exp_le_exp.2 h2'))
    push_cast
    have h3 : (2 * n : ℝ) ^ m ≤ (n : ℝ) ^ (m + m) := by
      rw [← two_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) m
    have h4 : (1 : ℝ) ≤ (n : ℝ) ^ (m + m) := one_le_pow₀ (by linarith)
    rw [pow_succ]; nlinarith
  · obtain ⟨y₀, h₀⟩ := eventually_atTop.1 hS
    filter_upwards [hreal (eventually_ge_atTop y₀)] with n hn i
    exact h₀ _ (hn.trans (le_add_of_nonneg_right (by positivity)))

end Stat

namespace BirthM

/-- The top level. -/
noncomputable def tp (z : ℝ) : ℝ := z + 1 / z
/-- The radius of the region. -/
noncomputable def ro (z : ℝ) : ℝ := z ^ 4 - z ^ 2
/-- The profile at the level `z`. -/
noncomputable def qz (d : ℕ) (κ z : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ := qq (ro z - 2 * (κ * z))
/-- The ceiling. -/
noncomputable def W (U : Mon d ξ) (A a κ z : ℝ) (p : Mink d) : ℝ :=
  Real.exp (U.v p.t - tp z) / bM U A a (qz d κ z) p
/-- The region. -/
noncomputable def H (U : Mon d ξ) (κ z : ℝ) : Set (Mink d) := U.cone (tp z) (κ * z) (ro z)
/-- The points under the ceiling. -/
noncomputable def R (U : Mon d ξ) (A a c κ z : ℝ) : Set (Mink d) :=
  {p | p ∈ H U κ z ∧ U.v p.t ≤ tp z + c ∧ W U A a κ z p ≤ 1}

/-- `z` is large. -/
structure Nice (U : Mon d ξ) (A a c κ z : ℝ) : Prop where
  late : U.Late A a
  blur : U.tail U.η₁ < ∞
  hc : 5 + 4 * A * (U.tail a).toReal ≤ c
  z30 : 30 ≤ z
  κ0 : 0 < κ
  κ1 : κ ≤ 1 / 2
  start : U.v a ≤ tp z - 3 / 2 * (κ * z)
  lg : 9 * ((d : ℝ) + 1) * Real.log z + 3 ≤ κ * z
  far : 33 ≤ U.g₀ ^ 3 * z
  cnt : c + 1 ≤ U.g₀ * z

lemma tp_bd {z : ℝ} (hz : 1 ≤ z) : z ≤ tp z ∧ tp z ≤ z + 1 := by
  have h1 : 1 / z ≤ 1 := (div_le_one (by linarith)).2 hz
  have h2 : 0 < 1 / z := by positivity
  rw [tp]; constructor <;> linarith

lemma qz_bd {κ z : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-((d + 1) * Real.log (1 + ‖x‖ ^ 2))) ≤ qz d κ z x ∧ Real.exp (‖x‖ - (ro z - 2 * (κ * z))) ≤ qz d κ z x := by
  have h1 := Real.exp_pos (-(((d : ℝ) + 1) * Real.log (1 + ‖x‖ ^ 2)))
  have h2 := Real.exp_pos (√(1 + ‖x‖ ^ 2) - (ro z - 2 * (κ * z)))
  have h3 : ‖x‖ ≤ √(1 + ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h4 := Real.exp_le_exp.2 (show ‖x‖ - (ro z - 2 * (κ * z)) ≤ √(1 + ‖x‖ ^ 2) - (ro z - 2 * (κ * z)) by linarith)
  rw [qz, qq]; constructor <;> linarith

/-- The function is a barrier at all the large levels. -/
lemma eventually_cond {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2) (hξ0 : 0 < ξ) (hξ : 64 * ξ ≤ κ) (U : Mon d ξ)
    {c K A a : ℝ} (hc : 0 ≤ c) (hK : 1 ≤ K)
    (hp : ∀ r : ℝ, ∃ G L, Prof (d := d) K (qq r) G L)
    (hA : A = 4 * (2 * (d * (K + K ^ 2)) + 7 * K ^ 2 + 4 * (K ^ 2 * (K + K ^ 2)))) (hT : U.tail U.η₁ < ∞)
    (hL : U.Late A a) (hg : ∀ t, a ≤ t → 4 * K ≤ U.g t) :
    ∀ᶠ z : ℝ in atTop, ∃ G L, BCond U A a K (qz d κ z) G L (tp z) c (κ * z) (ro z) := by
  filter_upwards [eventually_bigLam hκ0 hκ hξ0 hξ U hc, eventually_ge_atTop 30, eventually_ge_atTop (4 * U.v a),
    eventually_exp_big (13 * (d + 1)) (show 0 < κ / 16 by positivity), eventually_ge_atTop (K + K ^ 2),
    eventually_exp_big 1 (show 0 < κ / 8 by positivity), eventually_exp_big 3 (show 0 < κ / 4 by positivity),
    eventually_ge_atTop (c + 2)] with z h1 h30 h2 h3 h4 h5 h6 h7
  have hz0 : 0 < z := by linarith
  obtain ⟨t1, t2⟩ := tp_bd (show 1 ≤ z by linarith)
  have z2 : 900 ≤ z ^ 2 := by nlinarith
  have z4 : z ^ 4 = z ^ 2 * z ^ 2 := by ring
  have hκz : κ * z ≤ 1 / 2 * z := mul_le_mul_of_nonneg_right hκ hz0.le
  obtain ⟨hbig, hrad⟩ := h1 (tp z) (ro z) t1 t2 (by rw [ro, z4]; nlinarith) (by
    rw [ro]
    have : z ^ 4 ≤ z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith)
  obtain ⟨G, L, hGL⟩ := hp (ro z - 2 * (κ * z))
  refine ⟨G, L, hL, hT, hGL, hK, hA, hg, hbig, U.le_time_iff.2 (by linarith), fun p hp => ?_, ?_, fun x hx => ?_,
    fun t ht hv => ?_⟩
  · refine le_trans ?_ (qz_bd p.x).1
    have hx : ‖p.x‖ ≤ z ^ 6 := ((norm_snd_le (p : ℝ × EuclideanSpace ℝ (Fin d))).trans (slab_bdd hp)).trans (by linarith)
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have b1 : 1 + ‖p.x‖ ^ 2 ≤ z ^ 13 := by
      have b2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      have b3 : z ^ 13 = z * (z ^ 6) ^ 2 := by ring
      have b4 : 1 ≤ (z ^ 6) ^ 2 := one_le_pow₀ (one_le_pow₀ (by linarith))
      rw [b3]; nlinarith
    have b5 : (1 + ‖p.x‖ ^ 2) ^ (d + 1) ≤ Real.exp (κ / 16 * z) := by
      refine le_trans ?_ h3; rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) b1 _
    have b6 := Real.log_le_log (by positivity) b5
    rw [Real.log_exp, Real.log_pow] at b6
    push_cast at b6; linarith
  · rw [pow_one] at h5; refine h4.trans (h5.trans (Real.exp_le_exp.2 (by linarith)))
  · exact (Real.exp_le_exp.2 (by linarith)).trans (qz_bd x).2
  · have b1 := hL.v_ge ht
    have b2 : U.v t ^ 2 ≤ (2 * z) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have b3 : ((2 * z) ^ 2)⁻¹ ≤ (U.v t ^ 2)⁻¹ := inv_anti₀ (by positivity) b2
    have b4 : Real.exp (-(κ * z / 4)) ≤ (z ^ 3)⁻¹ := by
      rw [Real.exp_neg, show κ * z / 4 = κ / 4 * z by ring]; exact inv_anti₀ (by positivity) h6
    have b5 : (z ^ 3)⁻¹ ≤ ((2 * z) ^ 2)⁻¹ / 4 := by
      rw [div_eq_mul_inv, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      have : z ^ 3 = z * z ^ 2 := by ring
      nlinarith
    linarith

section Fixed

variable {U : Mon d ξ} {A a c κ z : ℝ} (hz : Nice U A a c κ z)
include hz

lemma Nice.z0 : 0 < z := by linarith [hz.z30]

lemma Nice.tp : z ≤ tp z ∧ tp z ≤ z + 1 := tp_bd (by linarith [hz.z30])

lemma Nice.lt {p : Mink d} (hp : p ∈ H U κ z) : a < p.t := (U.le_time_iff.2 hz.start).trans_lt hp.1

lemma Nice.κz : 0 < κ * z ∧ κ * z ≤ z / 2 := ⟨mul_pos hz.κ0 hz.z0, by nlinarith [hz.κ1, hz.z0]⟩

omit hz in
lemma v_start : U.v (U.start (BirthM.tp z) (κ * z)) = BirthM.tp z - 3 / 2 * (κ * z) := U.v_time _

/-- The events of the region that are far from the center are too late. -/
lemma not_far {q : Mink d} (hq : q ∈ H U κ z) (h1 : z ^ 4 - 1 ≤ ‖q.x‖)
    (h2 : U.v q.t ≤ ‖q.x‖ ^ (1 / 3 : ℝ)) : False := by
  have hz0 := hz.z0
  have h30 := hz.z30
  have hg := U.g₀_pos
  obtain ⟨u, hu⟩ : ∃ u, u = ‖q.x‖ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = u ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have z2 : 900 ≤ z ^ 2 := by nlinarith
  have hz4 : z ^ 4 = z ^ 2 * z ^ 2 := by ring
  rw [← hu] at h1 h2
  rw [← hw] at h2
  have hu0 : 0 < u := by nlinarith
  have hw0 : 0 < w := hw ▸ Real.rpow_pos_of_pos hu0 _
  have hw3 : w ^ 3 = u := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have h3 := U.v_sub_ge hq.1.le
  rw [v_start] at h3
  have h4 := hq.2
  rw [ro, ← hu] at h4
  have h5 := hz.tp.1
  have h6 := hz.κz.2
  have h7 := mul_le_mul_of_nonneg_left (show u - (z ^ 4 - z ^ 2) ≤ q.t - U.start (tp z) (κ * z) by linarith) hg.le
  have h8 : U.g₀ * (u - (z ^ 4 - z ^ 2)) ≤ w := by linarith
  have h9 : u ≤ 2 * z ^ 2 * (u - (z ^ 4 - z ^ 2)) := by nlinarith
  have h10 : U.g₀ * w ^ 3 ≤ 2 * z ^ 2 * w := by
    rw [hw3]
    calc U.g₀ * u ≤ U.g₀ * (2 * z ^ 2 * (u - (z ^ 4 - z ^ 2))) := mul_le_mul_of_nonneg_left h9 hg.le
      _ = 2 * z ^ 2 * (U.g₀ * (u - (z ^ 4 - z ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
  have h11 : U.g₀ * w ^ 2 ≤ 2 * z ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hw0
    linarith
  have h12 := pow_le_pow_left₀ (by positivity) h11 3
  have h13 : (U.g₀ * w ^ 2) ^ 3 = U.g₀ ^ 3 * u ^ 2 := by rw [← hw3]; ring
  rw [h13] at h12
  have h14 : (z ^ 4 / 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h15 := mul_le_mul_of_nonneg_left h14 (pow_pos hg 3).le
  have h16 : U.g₀ ^ 3 * z ^ 2 * z ^ 6 ≤ 32 * z ^ 6 := by linarith
  have h17 := le_of_mul_le_mul_right h16 (by positivity)
  have h18 := hz.far
  nlinarith [pow_pos hg 3]

lemma pow4_near {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) : z - 1 ≤ y ∧ z ^ 4 - 1 ≤ y ^ 4 := by
  have hz0 := hz.z0
  have h30 := hz.z30
  have h1 : (z ^ 5)⁻¹ * z ^ 3 ≤ 1 / 4 := by
    have e : (z ^ 5)⁻¹ * z ^ 3 = 1 / z ^ 2 := by field_simp
    rw [e]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h2 : 0 < (z ^ 5)⁻¹ := by positivity
  have h3 : 1 ≤ z ^ 3 := one_le_pow₀ (by linarith)
  have h4 : (z ^ 5)⁻¹ ≤ 1 := by nlinarith
  have hy0 : 0 ≤ y := by linarith
  refine ⟨by linarith, ?_⟩
  have e : z ^ 4 - y ^ 4 = (z - y) * ((z + y) * (z ^ 2 + y ^ 2)) := by ring
  have h5 : (z + y) * (z ^ 2 + y ^ 2) ≤ (2 * z) * (2 * z ^ 2) :=
    mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
  have h6 : (z - y) * ((z + y) * (z ^ 2 + y ^ 2)) ≤ (z ^ 5)⁻¹ * ((2 * z) * (2 * z ^ 2)) :=
    mul_le_mul (by linarith) h5 (by positivity) h2.le
  have h7 : (z ^ 5)⁻¹ * ((2 * z) * (2 * z ^ 2)) = 4 * ((z ^ 5)⁻¹ * z ^ 3) := by ring
  linarith

omit hz in
lemma bM_pos (p : Mink d) : 0 < bM U A a (qz d κ z) p :=
  mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le (qz_bd (κ := κ) (z := z) p.x).1)

/-- The events of `D` in the region are under the ceiling. -/
lemma det1 {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) {q : Mink d} (hq : q ∈ H U κ z)
    (h1 : ‖q.x‖ ≤ y ^ 4 → U.score (fun t => U.bt A a (max t a)) q ≤ y + 1 / y)
    (h2 : y ^ 4 < ‖q.x‖ → U.v q.t ≤ ‖q.x‖ ^ (1 / 3 : ℝ)) : q ∈ R U A a c κ z := by
  have hz0 := hz.z0
  have h30 := hz.z30
  obtain ⟨n1, n2⟩ := pow4_near hz hy hyz
  rcases lt_or_ge (y ^ 4) ‖q.x‖ with h | h
  · exact (not_far hz hq (by linarith) (h2 h)).elim
  have h3 := h1 h
  have hy0 : 0 < y := by linarith
  have h4 : y + 1 / y ≤ tp z := by
    have e : tp z - (y + 1 / y) = (z - y) * (1 - 1 / (y * z)) := by rw [tp]; field_simp; ring
    have h5 : 1 / (y * z) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    have := mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h5); linarith
  have ha := (hz.lt hq).le
  have h5 := (hz.late.bt_bd hz.blur ha).2.trans hz.hc
  have h6 : 0 ≤ (d + 1) * Real.log (1 + ‖q.x‖ ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith [sq_nonneg ‖q.x‖]))
  rw [Reg.score, max_eq_left ha] at h3
  refine ⟨hq, by linarith, (div_le_one (bM_pos q)).2 ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (qz_bd q.x).1 (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

set_option maxHeartbeats 800000 in
/-- The events above the next ceiling are in the region, and well above the threshold `1 / 2`. -/
lemma det2 {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) {q : Mink d} (h1 : ‖q.x‖ ≤ (y - Real.log 2) ^ 4)
    (h2 : y - Real.log 2 + 1 / (y - Real.log 2) < U.score (fun t => U.bt A a (max t a)) q) :
    q ∈ H U κ z ∧ 1 / 2 + 1 / y ^ 4 ≤ W U A a κ z q := by
  have hz0 := hz.z0
  have h30 := hz.z30
  have hz1 : 1 ≤ z := by linarith
  obtain ⟨n1, -⟩ := pow4_near hz hy hyz
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨s, hs⟩ : ∃ s, s = y - Real.log 2 := ⟨_, rfl⟩
  rw [← hs] at h1 h2
  have s1 : s ≤ z - 1 / 2 := by linarith
  have s2 : z - 2 ≤ s := by linarith
  have s0 : 0 < s := by linarith
  have hx : ‖q.x‖ ≤ (z - 1 / 2) ^ 4 := h1.trans (pow_le_pow_left₀ s0.le s1 4)
  have hx' : ‖q.x‖ ≤ z ^ 4 := hx.trans (pow_le_pow_left₀ (by linarith) (by linarith) 4)
  have hlog : Real.log (1 + ‖q.x‖ ^ 2) ≤ 9 * Real.log z := by
    have h1 : 1 + ‖q.x‖ ^ 2 ≤ z ^ 9 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg q.x) hx' 2
      have h3 : 1 ≤ z ^ 8 := one_le_pow₀ hz1
      have h4 : z ^ 9 = z * z ^ 8 := by ring
      have h5 : (z ^ 4) ^ 2 = z ^ 8 := by ring
      nlinarith
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at this
  have hlg := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ d + 1)
  have p1 : 0 < 1 / s := by positivity
  have hB := (hz.late.bt_bd hz.blur (le_max_right q.t a)).1
  have hgap : ‖q.x‖ - ro z ≤ -z ^ 2 := by
    rw [ro]
    have h5 : (z - 1 / 2) ^ 4 = z ^ 4 - 2 * z ^ 3 + 3 / 2 * z ^ 2 - 1 / 2 * z + 1 / 16 := by ring
    have h6 : z ^ 3 = z * z ^ 2 := by ring
    nlinarith [sq_nonneg z]
  have hH : q ∈ H U κ z := by
    have h3 : U.start (tp z) (κ * z) < q.t := by
      refine U.v_strictMono.lt_iff_lt.1 ?_
      rw [v_start]
      rw [Reg.score] at h2
      have h5 := hz.tp.2
      have h6 := hz.lg
      linarith [hz.κz.1]
    exact ⟨h3, by nlinarith [sq_nonneg z]⟩
  refine ⟨hH, ?_⟩
  have ha := (hz.lt hH).le
  rw [max_eq_left ha] at hB
  rw [Reg.score, max_eq_left ha] at h2
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = Real.exp (U.bt A a q.t - (d + 1) * Real.log (1 + ‖q.x‖ ^ 2)) := ⟨_, rfl⟩
  have hΦ0 : 0 < Φ := hΦ ▸ Real.exp_pos _
  obtain ⟨b, hb⟩ : ∃ b, b = (z ^ 2)⁻¹ := ⟨_, rfl⟩
  have a0 : 0 < b := by rw [hb]; positivity
  have a1 : b ≤ 1 / 900 := by
    rw [hb, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have ea : (z ^ 4)⁻¹ = b ^ 2 := by rw [hb]; field_simp
  -- the wall is negligible
  have h3 : bM U A a (qz d κ z) q ≤ Φ * (1 + 4 * b ^ 2) := by
    have c1 : Real.exp (√(1 + ‖q.x‖ ^ 2) - (ro z - 2 * (κ * z))) ≤
        Real.exp (-(((d : ℝ) + 1) * Real.log (1 + ‖q.x‖ ^ 2))) * b ^ 2 := by
      have c2 : √(1 + ‖q.x‖ ^ 2) ≤ 1 + ‖q.x‖ :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg q.x]⟩
      have c3 : b ^ 2 = Real.exp (-(4 * Real.log z)) := by
        rw [← ea, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hz0]; norm_cast
      rw [c3, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have c4 := hz.lg
      have c5 := hz.κz.2
      have c6 := Real.log_le_sub_one_of_pos hz0
      nlinarith
    have c2 : bM U A a (qz d κ z) q = Real.exp (U.bt A a q.t) *
        (Real.exp (-(((d : ℝ) + 1) * Real.log (1 + ‖q.x‖ ^ 2))) + Real.exp (√(1 + ‖q.x‖ ^ 2) - (ro z - 2 * (κ * z)))) := rfl
    have c3 : Φ = Real.exp (U.bt A a q.t) * Real.exp (-(((d : ℝ) + 1) * Real.log (1 + ‖q.x‖ ^ 2))) := by
      rw [hΦ, ← Real.exp_add, sub_eq_add_neg]
    have c4 := mul_le_mul_of_nonneg_left c1 (Real.exp_pos (U.bt A a q.t)).le
    have c5 := mul_nonneg hΦ0.le (sq_nonneg b)
    rw [c2, mul_add, ← c3]
    have c6 : Real.exp (U.bt A a q.t) * Real.exp (√(1 + ‖q.x‖ ^ 2) - (ro z - 2 * (κ * z))) ≤ Φ * b ^ 2 := by
      rw [c3, mul_assoc]; exact c4
    linarith
  rw [W, le_div_iff₀ (bM_pos q)]
  -- the gain
  have h4 : 1 / 2 * Φ * (1 + b / 4) ≤ Real.exp (U.v q.t - tp z) := by
    have h5 : -Real.log 2 + b / 4 ≤ s + 1 / s - tp z := by
      have h6 : b / 2 ≤ 1 / s - 1 / z := by
        have e : 1 / s - 1 / z = (z - s) / (s * z) := by field_simp
        rw [e, hb, le_div_iff₀ (by positivity)]
        have h7 : (z ^ 2)⁻¹ * (s * z) ≤ 1 := by
          rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
        linarith
      have h7 : (z ^ 5)⁻¹ ≤ b / 4 := by
        have e : (z ^ 5)⁻¹ = b * (z ^ 3)⁻¹ := by rw [hb]; field_simp
        have h8 : (z ^ 3)⁻¹ ≤ 1 / 4 := by
          rw [← one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have : z ^ 1 ≤ z ^ 3 := pow_le_pow_right₀ hz1 (by norm_num)
          linarith
        rw [e]; have := mul_le_mul_of_nonneg_left h8 a0.le; linarith
      rw [tp]; linarith
    have h6 : s + 1 / s + Real.log Φ < U.v q.t := by
      rw [hΦ, Real.log_exp]; linarith
    have h7 := Real.add_one_le_exp (b / 4)
    calc 1 / 2 * Φ * (1 + b / 4) ≤ 1 / 2 * Φ * Real.exp (b / 4) := by gcongr; linarith
      _ = Real.exp (-Real.log 2 + Real.log Φ + b / 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hΦ0, Real.exp_neg, Real.exp_log two_pos]; ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  refine le_trans ?_ h4
  have h5 : 1 / y ^ 4 ≤ 16 * b ^ 2 := by
    rw [← ea]
    have h6 : (z / 2) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h7 := one_div_le_one_div_of_le (by positivity) h6
    refine h7.trans (le_of_eq ?_)
    field_simp; norm_num
  have h6 : 0 ≤ 1 / y ^ 4 := by have : 0 < y := by linarith
                                positivity
  calc (1 / 2 + 1 / y ^ 4) * bM U A a (qz d κ z) q
      ≤ (1 / 2 + 16 * b ^ 2) * (Φ * (1 + 4 * b ^ 2)) :=
        mul_le_mul (by linarith) h3 (bM_pos q).le (by positivity)
    _ = Φ * ((1 / 2 + 16 * b ^ 2) * (1 + 4 * b ^ 2)) := by ring
    _ ≤ Φ * (1 / 2 * (1 + b / 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ hΦ0.le
        have h8 : b ^ 2 ≤ b / 900 := by nlinarith
        have h9 : b ^ 2 * b ^ 2 ≤ b ^ 2 := mul_le_of_le_one_right (sq_nonneg b) (by nlinarith)
        nlinarith
    _ = _ := by ring

/-- The region is in a fixed box. -/
lemma R_sub {n : ℝ} (hn : z ≤ n + 1) : R U A a c κ z ⊆
    {q : Mink d | q.t ≤ U.time (n + 2 + c) ∧ q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((n + 1) ^ 4)} := by
  intro q hq
  have hz0 := hz.z0
  have h1 := hq.2.1
  have h2 := hz.tp.2
  refine ⟨U.le_time_iff.2 (by linarith), ?_⟩
  rw [mem_closedBall_zero_iff]
  have h3 := hq.1.2
  rw [ro] at h3
  have h4 := U.v_sub_ge hq.1.1.le
  rw [v_start] at h4
  have h5 := mul_le_mul_of_nonneg_right hz.cnt hz0.le
  have h6 : q.t - U.start (tp z) (κ * z) ≤ z ^ 2 := by
    refine le_of_mul_le_mul_left (a := U.g₀) ?_ U.g₀_pos
    have hc : 0 ≤ c := (by have := mul_nonneg hz.late.A0 (ENNReal.toReal_nonneg (a := U.tail a)); linarith :
      (0 : ℝ) ≤ 5 + 4 * A * (U.tail a).toReal).trans hz.hc
    have := hz.κz.2
    nlinarith [hz.z30]
  have h7 : z ^ 4 ≤ (n + 1) ^ 4 := pow_le_pow_left₀ hz0.le hn 4
  linarith

end Fixed

/-- The number of events in the regions. -/
lemma ae_ncard (U : Reg d) {c : ℝ} (hc : 0 ≤ c) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) : ∀ᵐ ω ∂Pr, ∀ᶠ n : ℕ in atTop,
    (X ω ∩ {q : Mink d | q.t ≤ U.time (n + 2 + c) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)}).Finite ∧
    ((X ω ∩ {q : Mink d | q.t ≤ U.time (n + 2 + c) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)}).ncard : ℝ) ≤ Real.exp (2 * n) := by
  have hreal : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ J : ℕ in atTop, P J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  have key := ae_count hX (B := fun n : ℕ => {q : Mink d | q.t ≤ U.time (n + 2 + c) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)})
    (b := fun n : ℕ => Real.exp (n + 2 + c) * ((((n : ℝ) + 1) ^ 4) ^ d * (a + 1))) (fun n => ?_)
    (fun n => by positivity) ?_
  · filter_upwards [key] with ω h
    filter_upwards [h, hreal (eventually_exp_big (2 + 1 + 8 * d + 1) (show (0 : ℝ) < 1 / 2 by norm_num)),
      hreal (eventually_ge_atTop 2), hreal (eventually_ge_atTop (2 * (2 + c))), hreal (eventually_ge_atTop (a + 1))]
      with n h1 h2 h3 h4 h5
    refine ⟨h1.1, h1.2.trans ?_⟩
    have h6 : (((n : ℝ) + 1) ^ 4) ^ d ≤ (n : ℝ) ^ (8 * d) := by
      rw [← pow_mul, show 8 * d = 2 * (4 * d) by ring, pow_mul _ 2]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have hn0 : (0 : ℝ) < n := by linarith
    have h7 : Real.exp (n + 2 + c) ≤ Real.exp (n + n / 2) := Real.exp_le_exp.2 (by linarith)
    calc (n : ℝ) ^ 2 * (Real.exp (n + 2 + c) * ((((n : ℝ) + 1) ^ 4) ^ d * (a + 1)))
        ≤ (n : ℝ) ^ 2 * (Real.exp (n + n / 2) * ((n : ℝ) ^ (8 * d) * n)) := by
          gcongr
      _ = Real.exp (n + n / 2) * (n : ℝ) ^ (2 + 1 + 8 * d) := by ring
      _ ≤ Real.exp (n + n / 2) * (n : ℝ) ^ (2 + 1 + 8 * d + 1) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (Real.exp_pos _).le
      _ ≤ Real.exp (n + n / 2) * Real.exp (1 / 2 * n) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · have h1 : Measurable fun q : Mink d => q.t := measurable_fst
    have h2 : Measurable fun q : Mink d => q.x := measurable_snd
    exact (measurableSet_le h1 measurable_const).inter (h2 measurableSet_closedBall)
  · filter_upwards [hreal (eventually_ge_atTop (U.v U.η₁))] with n hn
    rw [U.vol _ (U.le_time_iff.2 (by linarith)) _ measurableSet_closedBall, U.v_time,
      Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace, Fintype.card_fin, ha,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr; linarith

/-- **One step under the explicit ceiling.** -/
theorem stepAt {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2)
    (hstep : ∀ (U : Mon d ξ) (c : ℝ), 0 ≤ c → ∀ᶠ y : ℝ in atTop, ∀ T ρ : ℝ, y ≤ T → T ≤ y + 1 → 2 ≤ ρ → ρ ≤ y ^ 5 →
      ∀ (S : Bar U.toReg T c (κ * y) ρ) (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω)
      [IsProbabilityMeasure Pr] (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
      Pr.real {ω | Real.exp (-Real.exp (y / 4)) < badProb (X ω ∩ S.under) S.W (1 / y ^ 4)} ≤
        Real.exp (-Real.exp (y / 8)))
    (hξ0 : 0 < ξ) (hξ : 64 * ξ ≤ κ) (U : Mon d ξ) (hT : U.tail U.η₁ < ∞) :
    ∃ B M, U.Bdd B M ∧ StepAt.{u} U.toReg B := by
  obtain ⟨K, hK, hp⟩ := exists_prof d
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * (2 * (d * (K + K ^ 2)) + 7 * K ^ 2 + 4 * (K ^ 2 * (K + K ^ 2))) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨a, hL, hℓ⟩ := U.exists_late hT hA0 (show 0 < 1 / (4 * K) by positivity)
  have hg : ∀ t, a ≤ t → 4 * K ≤ U.g t := fun t ht =>
    (one_div_le_one_div (U.g_pos t) (by linarith)).1 (hℓ t ht)
  obtain ⟨c, hc⟩ : ∃ c, c = 5 + 4 * A * (U.tail a).toReal := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨fun t => U.bt A a (max t a), c, ⟨fun t => (hL.bt_bd hT (le_max_right _ _)).1, fun t _ =>
    (hL.bt_bd hT (le_max_right _ _)).2.trans hc.ge⟩, ?_⟩
  intro Ω _ Pr _ X hX
  have hg0 := U.g₀_pos
  have hnice : ∀ᶠ z : ℝ in atTop, Nice U A a c κ z := by
    filter_upwards [eventually_ge_atTop 30, eventually_ge_atTop (4 * U.v a),
      Stat.mul_log_le (show (0 : ℝ) ≤ 9 * (d + 1) by positivity) (half_pos hκ0), eventually_ge_atTop (6 / κ),
      eventually_ge_atTop (33 / U.g₀ ^ 3), eventually_ge_atTop ((c + 1) / U.g₀)] with z h1 h2 h3 h4 h5 h6
    have ht := (tp_bd (show 1 ≤ z by linarith)).1
    have hκz : κ * z ≤ 1 / 2 * z := mul_le_mul_of_nonneg_right hκ (by linarith)
    rw [div_le_iff₀ (by positivity)] at h4 h5 h6
    exact ⟨hL, hT, hc.ge, h1, hκ0, hκ, by linarith, by linarith, by linarith, by linarith⟩
  have hS : ∀ᶠ z : ℝ in atTop, Pr.real {ω | Real.exp (-Real.exp (z / 4)) <
      badProb (X ω ∩ R U A a c κ z) (W U A a κ z) (1 / z ^ 4)} ≤ Real.exp (-Real.exp (z / 8)) := by
    filter_upwards [hstep U c hc0, eventually_cond hκ0 hκ hξ0 hξ U hc0 (by linarith) hp hA hT hL hg,
      eventually_ge_atTop 30] with z h1 h2 h30
    obtain ⟨G, L, h⟩ := h2
    have t := tp_bd (show 1 ≤ z by linarith)
    have z2 : 900 ≤ z ^ 2 := by nlinarith
    have z4 : z ^ 4 = z ^ 2 * z ^ 2 := by ring
    exact h1 (tp z) (ro z) t.1 t.2 (by rw [ro, z4]; nlinarith) (by
      rw [ro]
      have : z ^ 4 ≤ z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith) h.bar Ω Pr X hX
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.1 hnice
  filter_upwards [Stat.ae_family_real (Pr := Pr) (X := X) 6 hS, ae_ncard U.toReg hc0 hX] with ω h1 h2
  have h2' := (tendsto_nat_floor_atTop (α := ℝ)).eventually h2
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (h1.and (h2'.and ((eventually_ge_atTop z₀).and ((eventually_ge_atTop 40).and
    (eventually_exp_big 1 (show (0 : ℝ) < 1 by norm_num))))))
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.1 (eventually_exp_big 2 (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨max (max y₀ y₁) 2, le_max_right _ _, fun y hy D hD hs hf => ?_⟩
  have hyy := (le_max_left _ _).trans hy
  obtain ⟨⟨z, hyz, hz1, hz2, hb⟩, ⟨hfin, hcard⟩, hyz₀, hy40, -⟩ := hy₀ y ((le_max_left _ _).trans hyy)
  have hz := hz₀ z (hyz₀.trans hyz)
  have hy0 : 0 < y := by linarith
  have hyf := Nat.floor_le hy0.le
  -- the level of the grid is close to `y`
  have hclose : z - (z ^ 5)⁻¹ ≤ y := by
    have h3 : (y ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have h4 : z ^ 5 ≤ y ^ 6 := by
      have h5 : z ^ 5 ≤ (2 * y) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have h6 : (2 * y) ^ 5 = 32 * y ^ 5 := by ring
      have h7 : y ^ 6 = y * y ^ 5 := by ring
      have h8 : 0 < y ^ 5 := by positivity
      nlinarith
    have h5 := inv_anti₀ (by have := Nice.z0 hz; positivity) h4
    linarith
  have hsub := R_sub hz hz2
  have hRf : (X ω ∩ R U A a c κ z).Finite := hfin.subset (inter_subset_inter_right _ hsub)
  classical
  refine ⟨H U κ z, R U A a c κ z, fun q => if q ∈ R U A a c κ z then W U A a κ z q else 1, upper_cone, fun q hq => hq.1, hRf,
    ?_, fun x hx hxH => ?_, ?_, fun q hq => ?_⟩
  · refine le_trans ?_ (hcard.trans (Real.exp_le_exp.2 (by linarith)))
    exact_mod_cast ncard_le_ncard (inter_subset_inter_right _ hsub) hfin
  · exact det1 hz hclose hyz hxH (fun h => hs x hx h) (fun h => hf x hx h)
  · refine (Stat.badProb_mono (V := W U A a κ z) (g := 1 / z ^ 4) fun x hx => ?_).trans (hb.trans (Real.exp_le_exp.2 ?_))
    · rw [ite_eq_left hx.2]
      have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hy0.le hyz 4)
      linarith
    · have h3 := hy₁ y ((le_max_right _ _).trans hyy)
      have h4 : Real.exp (1 / 4 * y) ≤ Real.exp (z / 4) := Real.exp_le_exp.2 (by linarith)
      nlinarith
  · obtain ⟨h3, h4⟩ := det2 hz hclose hyz hq.1 hq.2
    refine ⟨h3, ?_⟩
    change _ ≤ if q ∈ R U A a c κ z then W U A a κ z q else 1
    by_cases h5 : q ∈ R U A a c κ z
    · rw [ite_eq_left h5]; exact h4
    · rw [ite_eq_right h5]
      have : 1 / y ^ 4 ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by
        have : y ≤ y ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        linarith)
      linarith

/-- **Existence**, for a nondecreasing density which is at most `V^{1+ξ}`. -/
theorem monBirth (d : ℕ) : ∃ ξ : ℝ, 0 < ξ ∧ MonBirth.{u} d ξ := by
  obtain ⟨κ₀, h0, h⟩ := barStep.{u} d
  have hκ0 : 0 < min κ₀ (1 / 2) := by positivity
  refine ⟨min κ₀ (1 / 2) / 64, by positivity, fun U hT => ?_⟩
  obtain ⟨B, M, hB, hS⟩ := stepAt.{u} hκ0 (min_le_right _ _)
    (h _ hκ0 (min_le_left _ _) _ (by positivity) (by linarith)) (by positivity) (by linarith) U hT
  exact Born.birthOfNear hB (Near.nearOfStep Half.halvingLaw hB hS)

end BirthM

end UniverseBirth
