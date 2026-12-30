/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthWalls

/-!
# One step under any of the barriers
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

namespace WPar

/-- The event `q` is under the barrier `F` at the level `y`. -/
def Und (U : Reg d) (F : Mink d → ℝ) (y : ℝ) (q : Mink d) : Prop :=
  U.v U.η₁ ≤ U.v q.t → Real.exp (U.v q.t) ≤ Real.exp (y + 1 / y) * F q

/-- The region under the barrier `M`. -/
def Rg (P : WPar) (U : Mon d ξ) (z : ℝ) (M : Mink d → ℝ) : Set (Mink d) :=
  {p | p ∈ U.cone (tz z) (P.κ * z) (BirthM.ro z) ∧ U.v p.t ≤ tz z + P.c₀ ∧ Real.exp (U.v p.t - tz z) / M p ≤ 1}

/-- The barriers at the level `z`. -/
def Hz (P : WPar) (U : Mon d ξ) (z : ℝ) : Set (Mink d → ℝ) :=
  {M | ∃ F s : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, IsTm U P.C P.e P.c (U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z)) F s ∧
    (∀ p, (z ^ P.p₀)⁻¹ ≤ F p ∧ F p ≤ P.CF) ∧ M = P.full U z F}

/-- More conditions on `z`. -/
structure Ne (P : WPar) (U : Mon d ξ) (z : ℝ) : Prop where
  nz : P.Nz U z
  κ0 : 0 < P.κ
  far : 33 ≤ U.g₀ ^ 3 * z
  lg : P.p₀ * Real.log z + 4 ≤ P.κ * z
  cnt : P.c₀ + 1 ≤ U.g₀ * z
  CFc : P.CF ≤ Real.exp P.c₀

variable {P : WPar} {U : Mon d ξ} {z : ℝ} (hz : P.Ne U z)
include hz

lemma Ne.z0 : 0 < z := hz.nz.z0
lemma Ne.z30 : 30 ≤ z := hz.nz.z30
lemma Ne.κz : P.κ * z ≤ z / 2 := by
  have := mul_le_mul_of_nonneg_right hz.nz.κ1 hz.z0.le; linarith

omit hz in
lemma v_st : U.v (U.start (tz z) (P.κ * z)) = tz z - 3 / 2 * (P.κ * z) := U.v_time _

/-- The events of the region that are far from the center are too late. -/
lemma Ne.not_far {q : Mink d} (hq : q ∈ U.cone (tz z) (P.κ * z) (BirthM.ro z)) (h1 : z ^ 4 - 1 ≤ ‖q.x‖)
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
  rw [show U.v (U.start (tz z) (P.κ * z)) = tz z - 3 / 2 * (P.κ * z) from U.v_time _] at h3
  have h4 := hq.2
  rw [BirthM.ro, ← hu] at h4
  have h5 := hz.nz.tz_bd.1
  have h6 := hz.κz
  have h7 := mul_le_mul_of_nonneg_left (show u - (z ^ 4 - z ^ 2) ≤ q.t - U.start (tz z) (P.κ * z) by linarith) hg.le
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

lemma Ne.pow4_near {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) : z - 1 ≤ y ∧ z ^ 4 - 1 ≤ y ^ 4 := by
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

/-- The elements of `D` in the region are under the ceiling. -/
lemma Ne.det1 {F g : Mink d → ℝ} (hF : ∀ p, (z ^ P.p₀)⁻¹ ≤ F p ∧ F p ≤ P.CF)
    (hg : ∀ p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z), |P.full U z F p - g p| ≤ (z ^ 5)⁻¹ / 2 * (z ^ P.p₀)⁻¹)
    {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) {q : Mink d} (hq : q ∈ U.cone (tz z) (P.κ * z) (BirthM.ro z))
    (h1 : ‖q.x‖ ≤ y ^ 4 → Und U.toReg F y q) (h2 : y ^ 4 < ‖q.x‖ → U.v q.t ≤ ‖q.x‖ ^ (1 / 3 : ℝ)) : q ∈ P.Rg U z g := by
  have hz0 := hz.z0
  have h30 := hz.z30
  obtain ⟨n1, n2⟩ := hz.pow4_near hy hyz
  rcases lt_or_ge (y ^ 4) ‖q.x‖ with h | h
  · exact (hz.not_far hq (by linarith) (h2 h)).elim
  have hb := U.v_strictMono.monotone hq.1.le
  rw [v_st] at hb
  have t1 := hz.nz.tz_bd; have t2 := hz.κz; have t3 := hz.nz.v₀z
  have h3 := h1 h (by linarith)
  have hy0 : 0 < y := by linarith
  have h4 : y + 1 / y ≤ z + 1 / z := by
    have e : z + 1 / z - (y + 1 / y) = (z - y) * (1 - 1 / (y * z)) := by field_simp; ring
    have h5 : 1 / (y * z) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    have := mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h5); linarith
  have hzp : 0 < (z ^ P.p₀)⁻¹ := by positivity
  have hFp : 0 < F q := hzp.trans_le (hF q).1
  have i1 : 0 < (z ^ 5)⁻¹ := by positivity
  have h5 : Real.exp (U.v q.t - tz z) ≤ Real.exp (-(z ^ 5)⁻¹) * F q := by
    have e : Real.exp (-(z ^ 5)⁻¹) = Real.exp (z + 1 / z) * Real.exp (-tz z) := by
      rw [← Real.exp_add, tz]; congr 1; ring
    rw [e, sub_eq_add_neg, Real.exp_add]
    have := mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h4) hFp.le)) (Real.exp_pos (-tz z)).le
    linarith
  have h6 : U.v q.t ≤ tz z + P.c₀ := by
    have h7 : Real.exp (U.v q.t - tz z) ≤ Real.exp P.c₀ := by
      refine h5.trans (le_trans ?_ ((hF q).2.trans hz.CFc))
      exact mul_le_of_le_one_left hFp.le (Real.exp_le_one_iff.2 (by linarith))
    linarith [Real.exp_le_exp.1 h7]
  have hs : q ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z) := ⟨hq, by change _ < _; linarith⟩
  refine ⟨hq, h6, ?_⟩
  have h7 := (abs_le.1 (hg q hs)).2
  have hw : F q ≤ P.full U z F q := by
    have a1 : 0 < P.w₁ U z q := Real.exp_pos _
    have a2 : 0 < P.w₂ U z q := Real.exp_pos _
    rw [show P.full U z F q = F q + P.w₂ U z q + P.w₁ U z q from rfl]; linarith
  have i2 : (z ^ 5)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have i3 : Real.exp (-(z ^ 5)⁻¹) ≤ 1 - (z ^ 5)⁻¹ / 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := -(z ^ 5)⁻¹) (by rw [abs_neg, abs_of_pos i1]; exact i2)
    have := (abs_le.1 this).2
    have i5 : (z ^ 5)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos ((show 2 ≤ z by linarith).trans (le_self_pow₀ (by linarith) (by norm_num)))
    nlinarith
  have i4 := mul_le_mul_of_nonneg_right i3 hFp.le
  have i6 := mul_le_mul_of_nonneg_left (hF q).1 (show 0 ≤ (z ^ 5)⁻¹ / 2 by positivity)
  have i7 := Real.exp_pos (U.v q.t - tz z)
  rw [div_le_one (by linarith)]
  linarith

set_option maxHeartbeats 1000000 in
/-- The events above the next barrier are in the region, and well above the threshold `1 / 2`. -/
lemma Ne.det2 {F g : Mink d → ℝ} (hF : ∀ p, (z ^ P.p₀)⁻¹ ≤ F p ∧ F p ≤ P.CF)
    (hg : ∀ p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z), |P.full U z F p - g p| ≤ (z ^ 5)⁻¹ / 2 * (z ^ P.p₀)⁻¹)
    {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) {q : Mink d}
    (h1 : ‖q.x‖ ≤ (y - Real.log 2) ^ 4) (h2 : ¬ Und U.toReg F (y - Real.log 2) q) :
    q ∈ U.cone (tz z) (P.κ * z) (BirthM.ro z) ∧ (q ∈ P.Rg U z g → 1 / 2 + 1 / y ^ 4 ≤ Real.exp (U.v q.t - tz z) / g q) := by
  have hz0 := hz.z0
  have h30 := hz.z30
  have hz1 : 1 ≤ z := by linarith
  obtain ⟨n1, -⟩ := hz.pow4_near hy hyz
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨s, hs⟩ : ∃ s, s = y - Real.log 2 := ⟨_, rfl⟩
  rw [← hs] at h1 h2
  unfold Und at h2
  push Not at h2
  obtain ⟨hv0, h2⟩ := h2
  have s1 : s ≤ z - 1 / 2 := by linarith
  have s2 : z - 2 ≤ s := by linarith
  have s0 : 0 < s := by linarith
  have hx : ‖q.x‖ ≤ (z - 1 / 2) ^ 4 := h1.trans (pow_le_pow_left₀ s0.le s1 4)
  have p1 : 0 < 1 / s := by positivity
  have t1 := hz.nz.tz_bd; have t2 := hz.κz; have t3 := hz.lg
  have hzp : 0 < (z ^ P.p₀)⁻¹ := by positivity
  have hFp : 0 < F q := hzp.trans_le (hF q).1
  have hκ := mul_pos hz.κ0 hz0
  have hH : q ∈ U.cone (tz z) (P.κ * z) (BirthM.ro z) := by
    have h3 : U.start (tz z) (P.κ * z) < q.t := by
      refine U.v_strictMono.lt_iff_lt.1 ?_
      rw [v_st]
      have h5 := (mul_le_mul_of_nonneg_left (hF q).1 (Real.exp_pos (s + 1 / s)).le).trans_lt h2
      have h6 := Real.log_lt_log (by positivity) h5
      rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_inv, Real.log_pow] at h6
      linarith
    refine ⟨h3, ?_⟩
    rw [BirthM.ro]
    have h5 : (z - 1 / 2) ^ 4 = z ^ 4 - 2 * z ^ 3 + 3 / 2 * z ^ 2 - 1 / 2 * z + 1 / 16 := by ring
    have h6 : z ^ 3 = z * z ^ 2 := by ring
    nlinarith [sq_nonneg z]
  refine ⟨hH, fun hR => ?_⟩
  have hsl : q ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z) := ⟨hH, by change _ < _; linarith [hR.2.1]⟩
  have h3 := hz.nz.small hsl hx
  have h8 := (abs_le.1 (hg q hsl)).1
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = F q := ⟨_, rfl⟩
  have hFq := (hF q).1
  rw [← hΦ] at h2 hFp hFq
  have hg0 : g q ≤ Φ + (P.w₁ U z q + P.w₂ U z q + (z ^ 5)⁻¹ / 2 * (z ^ P.p₀)⁻¹) := by
    rw [show P.full U z F q = F q + P.w₂ U z q + P.w₁ U z q from rfl, ← hΦ] at h8; linarith
  obtain ⟨W, hW⟩ : ∃ W, W = P.w₁ U z q + P.w₂ U z q + (z ^ 5)⁻¹ / 2 * (z ^ P.p₀)⁻¹ := ⟨_, rfl⟩
  have hw : 0 < W := by
    have a1 : 0 < P.w₁ U z q := Real.exp_pos _
    have a2 : 0 < P.w₂ U z q := Real.exp_pos _
    rw [hW]; positivity
  rw [← hW] at hg0
  have h3' : W ≤ 2 * ((z ^ 5)⁻¹ * Φ) := by
    have i6 := mul_le_mul_of_nonneg_left hFq (show 0 ≤ (z ^ 5)⁻¹ by positivity)
    rw [hW]; linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (z ^ 2)⁻¹ := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have a1 : a ≤ 1 / 900 := by
    rw [ha, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have ea : (z ^ 4)⁻¹ = a ^ 2 := by rw [ha]; field_simp
  have ea5 : (z ^ 5)⁻¹ ≤ a ^ 2 := by rw [← ea]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hz1 (by norm_num))
  have e5 : (z ^ 5)⁻¹ ≤ a / 8 := by
    have e : (z ^ 5)⁻¹ = a * (z ^ 3)⁻¹ := by rw [ha]; field_simp
    have h8 : (z ^ 3)⁻¹ ≤ 1 / 8 := by
      rw [← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : z ^ 1 ≤ z ^ 3 := pow_le_pow_right₀ hz1 (by norm_num)
      linarith
    rw [e]; have := mul_le_mul_of_nonneg_left h8 a0.le; linarith
  have ea6 : 2 * (z ^ 5)⁻¹ ≤ a ^ 2 := by
    rw [← ea, pow_succ z 4, mul_inv]
    have : z⁻¹ ≤ 1 / 2 := by rw [← one_div]; exact one_div_le_one_div_of_le two_pos (by linarith)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ (z ^ 4)⁻¹ by positivity)
    linarith
  -- the gain
  have h4 : 1 / 2 * Φ * (1 + a / 4) ≤ Real.exp (U.v q.t - tz z) := by
    have h5 : -Real.log 2 + a / 4 ≤ s + 1 / s - tz z := by
      have h6 : a / 2 ≤ 1 / s - 1 / z := by
        have e : 1 / s - 1 / z = (z - s) / (s * z) := by field_simp
        rw [e, ha, le_div_iff₀ (by positivity)]
        have h7 : (z ^ 2)⁻¹ * (s * z) ≤ 1 := by
          rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
        linarith
      rw [tz]; linarith
    have h7 := Real.add_one_le_exp (a / 4)
    calc 1 / 2 * Φ * (1 + a / 4) ≤ 1 / 2 * Φ * Real.exp (a / 4) := by gcongr; linarith
      _ = Real.exp (-Real.log 2 + a / 4) * Φ := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_log two_pos]; ring
      _ ≤ Real.exp (s + 1 / s - tz z) * Φ := by gcongr
      _ = Real.exp (-tz z) * (Real.exp (s + 1 / s) * Φ) := by rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ Real.exp (-tz z) * Real.exp (U.v q.t) := mul_le_mul_of_nonneg_left h2.le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h5 : 1 / y ^ 4 ≤ 16 * a ^ 2 := by
    rw [← ea]
    have h6 : (z / 2) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h7 := one_div_le_one_div_of_le (by positivity) h6
    refine h7.trans (le_of_eq ?_)
    field_simp; norm_num
  have hgp : 0 < g q := by
    have h9 := (abs_le.1 (hg q hsl)).2
    have i6 := mul_le_mul_of_nonneg_left hFq (show 0 ≤ (z ^ 5)⁻¹ / 2 by positivity)
    have a1 : 0 < P.w₁ U z q := Real.exp_pos _
    have a2 : 0 < P.w₂ U z q := Real.exp_pos _
    rw [show P.full U z F q = F q + P.w₂ U z q + P.w₁ U z q from rfl, ← hΦ] at h9
    have : (z ^ 5)⁻¹ / 2 * Φ ≤ 1 / 2 * Φ := mul_le_mul_of_nonneg_right (by nlinarith) hFp.le
    linarith
  rw [le_div_iff₀ hgp]
  refine le_trans ?_ h4
  have h12 : W ≤ a ^ 2 * Φ := by
    refine h3'.trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ea6 hFp.le
  refine (mul_le_mul_of_nonneg_left hg0 (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (show 1 / 2 + 1 / y ^ 4 ≤ 1 / 2 + 17 * a ^ 2 by nlinarith [sq_nonneg a]) (by linarith)).trans ?_
  calc (1 / 2 + 17 * a ^ 2) * (Φ + W) ≤ (1 / 2 + 17 * a ^ 2) * (Φ + a ^ 2 * Φ) := by gcongr
    _ = Φ * ((1 / 2 + 17 * a ^ 2) * (1 + a ^ 2)) := by ring
    _ ≤ Φ * (1 / 2 * (1 + a / 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ hFp.le
        have h8 : a ^ 2 ≤ a / 900 := by nlinarith
        have h9 : a ^ 2 * a ^ 2 ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg a) (by nlinarith)
        nlinarith
    _ = _ := by ring

/-- The region is in a fixed box. -/
lemma Ne.R_sub {n : ℝ} (hn : z ≤ n + 1) (g : Mink d → ℝ) : P.Rg U z g ⊆
    {q : Mink d | q.t ≤ U.time (n + 2 + P.c₀) ∧ q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((n + 1) ^ 4)} := by
  intro q hq
  have hz0 := hz.z0
  have h1 := hq.2.1
  have h2 := hz.nz.tz_bd.2
  refine ⟨U.le_time_iff.2 (by linarith), ?_⟩
  rw [mem_closedBall_zero_iff]
  have h3 := hq.1.2
  rw [BirthM.ro] at h3
  have h4 := U.v_sub_ge hq.1.1.le
  rw [v_st] at h4
  have h5 := mul_le_mul_of_nonneg_right hz.cnt hz0.le
  have h6 : q.t - U.start (tz z) (P.κ * z) ≤ z ^ 2 := by
    refine le_of_mul_le_mul_left (a := U.g₀) ?_ U.g₀_pos
    have hc : 0 ≤ P.c₀ := hz.nz.big.c0
    have := hz.κz
    nlinarith [hz.z30]
  have h7 : z ^ 4 ≤ (n + 1) ^ 4 := pow_le_pow_left₀ hz0.le hn 4
  linarith

end WPar

end UniverseBirth
