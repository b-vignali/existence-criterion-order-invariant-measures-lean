/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthBlocks

/-!
# One step under a barrier with growing heights

The barrier may be as large as `e^{κ z / 100}` at the level `z`. The top of the region is shifted by the same amount.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Dn

open WPar

variable {d : ℕ} {ξ : ℝ}

/-- The size used for the regularity. -/
noncomputable def Yz (κ z : ℝ) : ℝ := z + κ * z / 100
/-- The top of the region. -/
noncomputable def Tz (κ z : ℝ) : ℝ := tz z + κ * z / 100

/-- The region under a barrier. -/
def Rg (κ : ℝ) (U : Mon d ξ) (z : ℝ) (M : Mink d → ℝ) : Set (Mink d) :=
  {p | p ∈ U.cone (Tz κ z) (κ * Yz κ z) (BirthM.ro z) ∧ U.v p.t ≤ Tz κ z ∧ Real.exp (U.v p.t - tz z) / M p ≤ 1}

/-- The slab. -/
noncomputable def Sl (κ : ℝ) (U : Mon d ξ) (z : ℝ) : Set (Mink d) := U.slab (Tz κ z) 0 (κ * Yz κ z) (BirthM.ro z)

/-- The barriers at the level `z`. -/
def Hz (κ : ℝ) (a : ℕ) (U : Mon d ξ) (z : ℝ) : Set (Mink d → ℝ) :=
  {M | (∃ S : Bar U.toReg (Tz κ z) 0 (κ * Yz κ z) (BirthM.ro z), ∀ p, S.M p = Real.exp (-(κ * z / 100)) * M p) ∧
    Pb (Sl κ U z) (Real.exp (z / (64 * (a + 1)))) 1 M}

/-- What is needed at the level `z`. -/
structure Nd (κ : ℝ) (p₀ : ℕ) (U : Mon d ξ) (z : ℝ) : Prop where
  big : BigLam U (Tz κ z) 0 (κ * Yz κ z) (BirthM.ro z)
  z30 : 300 ≤ z
  κ0 : 0 < κ
  κ1 : κ ≤ 1 / 2
  far : 33 ≤ U.g₀ ^ 3 * z
  lg : p₀ * Real.log z + 4 ≤ κ * z
  g1 : 1 ≤ U.g₀ * z
  v₀z : U.v U.η₁ ≤ z / 8

variable {κ : ℝ} {p₀ : ℕ} {U : Mon d ξ} {z : ℝ}

lemma tz_bd (h : 30 ≤ z) : z ≤ tz z ∧ tz z ≤ z + 1 := by
  have h1 : 1 / z ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have h2 : (z ^ 5)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le two_pos ((show 2 ≤ z by linarith).trans (le_self_pow₀ (by linarith) (by norm_num)))
  have h3 : 0 < 1 / z := by positivity
  have h4 : 0 < (z ^ 5)⁻¹ := by positivity
  rw [tz]; constructor <;> linarith

section Nd

variable (hz : Nd κ p₀ U z)
include hz

lemma Nd.z0 : 0 < z := by linarith [hz.z30]

lemma Nd.sh : 0 < κ * z / 100 ∧ κ * z / 100 ≤ z / 200 ∧ κ * Yz κ z ≤ 51 / 50 * (κ * z) ∧ κ * z ≤ z / 2 ∧ κ * z ≤ κ * Yz κ z := by
  have h0 := hz.z0
  have h1 := mul_pos hz.κ0 h0
  have h2 := mul_le_mul_of_nonneg_right hz.κ1 h0.le
  have h3 : κ * Yz κ z = κ * z + κ * (κ * z) / 100 := by rw [Yz]; ring
  have h4 := mul_le_mul_of_nonneg_right hz.κ1 h1.le
  have h5 := mul_pos hz.κ0 h1
  refine ⟨by positivity, by linarith, by linarith, by linarith, by linarith⟩

lemma Nd.st0 : 0 ≤ Tz κ z - 3 / 2 * (κ * Yz κ z) := by
  have h1 := hz.sh; have h2 := (tz_bd (by linarith [hz.z30] : 30 ≤ z)).1; have := hz.z30
  rw [Tz]; linarith

/-- The events of the region that are far from the center are too late. -/
lemma Nd.not_far {q : Mink d} (hq : q ∈ U.cone (Tz κ z) (κ * Yz κ z) (BirthM.ro z)) (h1 : z ^ 4 - 1 ≤ ‖q.x‖)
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
  rw [show U.v (U.start (Tz κ z) (κ * Yz κ z)) = Tz κ z - 3 / 2 * (κ * Yz κ z) from U.v_time _] at h3
  have hst := hz.st0
  have h4 := hq.2
  rw [BirthM.ro, ← hu] at h4
  have h7 := mul_le_mul_of_nonneg_left (show u - (z ^ 4 - z ^ 2) ≤ q.t - U.start (Tz κ z) (κ * Yz κ z) by linarith) hg.le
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

lemma Nd.pow4_near {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) : z - 1 ≤ y ∧ z ^ 4 - 1 ≤ y ^ 4 := by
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
lemma Nd.det1 {F M g : Mink d → ℝ} (hF : ∀ p, (z ^ p₀)⁻¹ ≤ F p)
    (hM : ∀ p ∈ Sl κ U z, ‖p.x‖ ≤ z ^ 4 → F p ≤ M p)
    (hg : ∀ p ∈ Sl κ U z, |M p - g p| ≤ (z ^ 5)⁻¹ / 8 * (z ^ p₀)⁻¹)
    {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) (hup : ∀ q, Und U.toReg F y q → U.v q.t ≤ y + κ * y / 100)
    {q : Mink d} (hq : q ∈ U.cone (Tz κ z) (κ * Yz κ z) (BirthM.ro z))
    (h1 : ‖q.x‖ ≤ y ^ 4 → Und U.toReg F y q) (h2 : y ^ 4 < ‖q.x‖ → U.v q.t ≤ ‖q.x‖ ^ (1 / 3 : ℝ)) : q ∈ Rg κ U z g := by
  have hz0 := hz.z0
  have h30 := hz.z30
  obtain ⟨n1, n2⟩ := hz.pow4_near hy hyz
  rcases lt_or_ge (y ^ 4) ‖q.x‖ with h | h
  · exact (hz.not_far hq (by linarith) (h2 h)).elim
  have hb := U.v_strictMono.monotone hq.1.le
  rw [show U.v (U.start (Tz κ z) (κ * Yz κ z)) = Tz κ z - 3 / 2 * (κ * Yz κ z) from U.v_time _, Tz] at hb
  have t1 := tz_bd (by linarith : 30 ≤ z); have t2 := hz.sh; have t3 := hz.v₀z
  have hU := h1 h
  have h3 := hU (by linarith)
  have hy0 : 0 < y := by linarith
  have h4 : y + 1 / y ≤ z + 1 / z := by
    have e : z + 1 / z - (y + 1 / y) = (z - y) * (1 - 1 / (y * z)) := by field_simp; ring
    have h5 : 1 / (y * z) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    have := mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h5); linarith
  have hzp : 0 < (z ^ p₀)⁻¹ := by positivity
  have hFp : 0 < F q := hzp.trans_le (hF q)
  have i1 : 0 < (z ^ 5)⁻¹ := by positivity
  have h5 : Real.exp (U.v q.t - tz z) ≤ Real.exp (-(z ^ 5)⁻¹) * F q := by
    have e : Real.exp (-(z ^ 5)⁻¹) = Real.exp (z + 1 / z) * Real.exp (-tz z) := by
      rw [← Real.exp_add, tz]; congr 1; ring
    rw [e, sub_eq_add_neg, Real.exp_add]
    have := mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h4) hFp.le)) (Real.exp_pos (-tz z)).le
    linarith
  have h6 : U.v q.t ≤ Tz κ z := by
    have h7 := hup q hU
    have := mul_le_mul_of_nonneg_left hyz hz.κ0.le
    rw [Tz]; linarith
  have hs : q ∈ Sl κ U z := ⟨hq, by change _ < _; linarith⟩
  refine ⟨hq, h6, ?_⟩
  have h7 := (abs_le.1 (hg q hs)).2
  have h8 := hM q hs (h.trans (pow_le_pow_left₀ hy0.le hyz 4))
  have i2 : (z ^ 5)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have i3 : Real.exp (-(z ^ 5)⁻¹) ≤ 1 - (z ^ 5)⁻¹ / 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := -(z ^ 5)⁻¹) (by rw [abs_neg, abs_of_pos i1]; exact i2)
    have := (abs_le.1 this).2
    have i5 : (z ^ 5)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos ((show 2 ≤ z by linarith).trans (le_self_pow₀ (by linarith) (by norm_num)))
    nlinarith
  have i4 := mul_le_mul_of_nonneg_right i3 hFp.le
  have i6 := mul_le_mul_of_nonneg_left (hF q) (show 0 ≤ (z ^ 5)⁻¹ / 8 by positivity)
  have i7 := Real.exp_pos (U.v q.t - tz z)
  have i8 := mul_pos i1 hFp
  rw [div_le_one (by linarith)]
  linarith

set_option maxHeartbeats 1000000 in
/-- The events above the next barrier are in the region, and well above the threshold `1 / 2`. -/
lemma Nd.det2 {F M g : Mink d → ℝ} (hF : ∀ p, (z ^ p₀)⁻¹ ≤ F p)
    (hM' : ∀ p ∈ Sl κ U z, ‖p.x‖ ≤ z ^ 4 → F p ≤ M p)
    (hM : ∀ p ∈ Sl κ U z, ‖p.x‖ ≤ (z - 1 / 2) ^ 4 → M p ≤ F p + (z ^ 5)⁻¹ / 8 * F p)
    (hg : ∀ p ∈ Sl κ U z, |M p - g p| ≤ (z ^ 5)⁻¹ / 8 * (z ^ p₀)⁻¹)
    {y : ℝ} (hy : z - (z ^ 5)⁻¹ ≤ y) (hyz : y ≤ z) {q : Mink d}
    (h1 : ‖q.x‖ ≤ (y - Real.log 2) ^ 4) (h2 : ¬ Und U.toReg F (y - Real.log 2) q) :
    q ∈ U.cone (Tz κ z) (κ * Yz κ z) (BirthM.ro z) ∧ (q ∈ Rg κ U z g → 1 / 2 + 1 / y ^ 4 ≤ Real.exp (U.v q.t - tz z) / g q) := by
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
  have t1 := tz_bd (by linarith : 30 ≤ z); have t2 := hz.sh; have t3 := hz.lg
  have hzp : 0 < (z ^ p₀)⁻¹ := by positivity
  have hFp : 0 < F q := hzp.trans_le (hF q)
  have hH : q ∈ U.cone (Tz κ z) (κ * Yz κ z) (BirthM.ro z) := by
    have h3 : U.start (Tz κ z) (κ * Yz κ z) < q.t := by
      refine U.v_strictMono.lt_iff_lt.1 ?_
      rw [show U.v (U.start (Tz κ z) (κ * Yz κ z)) = Tz κ z - 3 / 2 * (κ * Yz κ z) from U.v_time _, Tz]
      have h5 := (mul_le_mul_of_nonneg_left (hF q) (Real.exp_pos (s + 1 / s)).le).trans_lt h2
      have h6 := Real.log_lt_log (by positivity) h5
      rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_inv, Real.log_pow] at h6
      linarith
    refine ⟨h3, ?_⟩
    rw [BirthM.ro]
    have h5 : (z - 1 / 2) ^ 4 = z ^ 4 - 2 * z ^ 3 + 3 / 2 * z ^ 2 - 1 / 2 * z + 1 / 16 := by ring
    have h6 : z ^ 3 = z * z ^ 2 := by ring
    nlinarith [sq_nonneg z]
  refine ⟨hH, fun hR => ?_⟩
  have hsl : q ∈ Sl κ U z := ⟨hH, by change _ < _; linarith [hR.2.1]⟩
  have h8 := (abs_le.1 (hg q hsl)).1
  have h9 := hM q hsl hx
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = F q := ⟨_, rfl⟩
  have hFq := hF q
  rw [← hΦ] at h2 hFp hFq h9
  have i6 := mul_le_mul_of_nonneg_left hFq (show 0 ≤ (z ^ 5)⁻¹ / 8 by positivity)
  obtain ⟨W, hW⟩ : ∃ W, W = (z ^ 5)⁻¹ / 4 * Φ := ⟨_, rfl⟩
  have hw : 0 < W := by rw [hW]; positivity
  have hg0 : g q ≤ Φ + W := by rw [hW]; linarith [h9]
  have h3' : W ≤ 2 * ((z ^ 5)⁻¹ * Φ) := by
    have : 0 < (z ^ 5)⁻¹ * Φ := by positivity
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
    have h10 := (abs_le.1 (hg q hsl)).2
    have : (z ^ 5)⁻¹ / 4 * Φ ≤ 1 / 2 * Φ := mul_le_mul_of_nonneg_right (by nlinarith) hFp.le
    have h11 := hM' q hsl (hx.trans (pow_le_pow_left₀ (by linarith) (by linarith) 4))
    rw [← hΦ] at h11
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

end Nd

/-- The number of events in the boxes. -/
lemma ae_ncard2 (U : Reg d) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess U.μ Pr X) : ∀ᵐ ω ∂Pr, ∀ᶠ n : ℕ in atTop,
    (X ω ∩ {q : Mink d | q.t ≤ U.time (5 / 4 * n + 4) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)}).Finite ∧
    ((X ω ∩ {q : Mink d | q.t ≤ U.time (5 / 4 * n + 4) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)}).ncard : ℝ) ≤ Real.exp (2 * n) := by
  have hreal : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ J : ℕ in atTop, P J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  have key := ae_count hX (B := fun n : ℕ => {q : Mink d | q.t ≤ U.time (5 / 4 * n + 4) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((n : ℝ) + 1) ^ 4)})
    (b := fun n : ℕ => Real.exp (5 / 4 * n + 4) * ((((n : ℝ) + 1) ^ 4) ^ d * (a + 1))) (fun n => ?_)
    (fun n => by positivity) ?_
  · filter_upwards [key] with ω h
    filter_upwards [h, hreal (eventually_exp_big (2 + 1 + 8 * d + 1) (show (0 : ℝ) < 1 / 2 by norm_num)),
      hreal (eventually_ge_atTop 2), hreal (eventually_ge_atTop (4 * 4 : ℝ)), hreal (eventually_ge_atTop (a + 1))]
      with n h1 h2 h3 h4 h5
    refine ⟨h1.1, h1.2.trans ?_⟩
    have h6 : (((n : ℝ) + 1) ^ 4) ^ d ≤ (n : ℝ) ^ (8 * d) := by
      rw [← pow_mul, show 8 * d = 2 * (4 * d) by ring, pow_mul _ 2]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have hn0 : (0 : ℝ) < n := by linarith
    have h7 : Real.exp (5 / 4 * n + 4) ≤ Real.exp (n + n / 2) := Real.exp_le_exp.2 (by linarith)
    calc (n : ℝ) ^ 2 * (Real.exp (5 / 4 * n + 4) * ((((n : ℝ) + 1) ^ 4) ^ d * (a + 1)))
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
    rw [U.vol _ (U.le_time_iff.2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) _ measurableSet_closedBall, U.v_time,
      Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace, Fintype.card_fin, ha,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr; linarith


/-- **One step under any of the barriers.** -/
theorem ae_blocks {a : ℕ} (hξ0 : 0 < ξ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hξκ : 64 * ξ ≤ κ)
    (ha : ∃ J₀ : ℝ, 2 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ s : Set (Mink d), (∀ z ∈ s, ‖z‖ ≤ J ^ 1) →
      ∀ 𝓗 : Set (Mink d → ℝ), (∀ h ∈ 𝓗, Pb s J 1 h) →
      ∃ 𝓖 : Finset (Mink d → ℝ), (∀ g ∈ 𝓖, g ∈ 𝓗) ∧ (𝓖.card : ℝ) ≤ Real.exp (J ^ a) ∧
      ∀ h ∈ 𝓗, ∃ g ∈ 𝓖, ∀ z ∈ s, |h z - g z| ≤ (J ^ 1)⁻¹)
    (hstep : ∀ᶠ y : ℝ in atTop, ∀ T ρ : ℝ, y ≤ T → T ≤ y + 1 → 2 ≤ ρ → ρ ≤ y ^ 5 →
      ∀ (S : Bar U.toReg T 0 (κ * y) ρ) (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω)
      [IsProbabilityMeasure Pr] (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
      Pr.real {ω | Real.exp (-Real.exp (y / 4)) < badProb (X ω ∩ S.under) S.W (1 / y ^ 4)} ≤
        Real.exp (-Real.exp (y / 8))) (p₀ : ℕ)
    {Ω : Type u} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)}
    (hX : IsPoissonProcess U.μ Pr X) :
    ∀ᵐ ω ∂Pr, ∃ y₀ : ℝ, 300 ≤ y₀ ∧ ∀ y, y₀ ≤ y → ∀ F : Mink d → ℝ, (∀ p, (y ^ p₀)⁻¹ ≤ F p) →
      (∀ q, Und U.toReg F y q → U.v q.t ≤ y + κ * y / 100) →
      (∀ z, y ≤ z → z ≤ y + 1 → ∃ M ∈ Hz κ a U z, (∀ p ∈ Sl κ U z, ‖p.x‖ ≤ z ^ 4 → F p ≤ M p) ∧
        ∀ p ∈ Sl κ U z, ‖p.x‖ ≤ (z - 1 / 2) ^ 4 → M p ≤ F p + (z ^ 5)⁻¹ / 8 * F p) →
      ∀ D : Finset (X ω), (∀ q ∈ D, ‖(q : Mink d).x‖ ≤ y ^ 4 → Und U.toReg F y (q : Mink d)) → U.Far y D →
      Blocks (X ω) y D {q | ‖q.x‖ ≤ (y - Real.log 2) ^ 4 ∧ ¬ Und U.toReg F (y - Real.log 2) q} := by
  have hY : Tendsto (Yz κ) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with z h
    have := mul_nonneg hκ0.le h
    unfold Yz; simp only [id]; linarith
  have hTY : ∀ z, 30 ≤ z → Yz κ z ≤ Tz κ z ∧ Tz κ z ≤ Yz κ z + 1 := fun z h => by
    have := tz_bd h
    rw [Yz, Tz]; constructor <;> linarith
  have hro : ∀ z, 30 ≤ z → 2 ≤ BirthM.ro z ∧ BirthM.ro z ≤ Yz κ z ^ 5 := fun z h => by
    have z2 : 900 ≤ z ^ 2 := by nlinarith
    have z4 : z ^ 4 = z ^ 2 * z ^ 2 := by ring
    have h1 : z ^ 4 ≤ z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : z ^ 5 ≤ Yz κ z ^ 5 := by
      refine pow_le_pow_left₀ (by linarith) ?_ 5
      have : 0 ≤ κ * z := by positivity
      rw [Yz]; linarith
    rw [BirthM.ro]; constructor
    · rw [z4]; nlinarith
    · linarith
  have hne : ∀ᶠ z : ℝ in atTop, Nd κ p₀ U z ∧ U.rad (Tz κ z) 0 (κ * Yz κ z) (BirthM.ro z) + 3 ≤ Yz κ z ^ 6 := by
    have hg := U.g₀_pos
    filter_upwards [hY.eventually (eventually_bigLam hκ0 hκ1 hξ0 hξκ U le_rfl), eventually_ge_atTop 300,
      Stat.mul_log_le (show (0 : ℝ) ≤ p₀ by positivity) (show 0 < κ / 2 by positivity), eventually_ge_atTop (8 / κ),
      eventually_ge_atTop (33 / U.g₀ ^ 3), eventually_ge_atTop (1 / U.g₀), eventually_ge_atTop (8 * U.v U.η₁)]
      with z h1 h2 h3 h4 h5 h6 h7
    rw [div_le_iff₀ (by positivity)] at h4 h5 h6
    obtain ⟨b1, b2⟩ := h1 (Tz κ z) (BirthM.ro z) (hTY z (by linarith)).1 (hTY z (by linarith)).2 (hro z (by linarith)).1 (hro z (by linarith)).2
    exact ⟨⟨b1, h2, hκ0, hκ1, by linarith, by linarith, by linarith, by linarith⟩, b2⟩
  have hS : ∀ᶠ z : ℝ in atTop, ∀ h ∈ Hz κ a U z, Pr.real {ω | Real.exp (-Real.exp (z / 4)) <
      badProb (X ω ∩ Rg κ U z h) (fun p => Real.exp (U.v p.t - tz z) / h p) (1 / z ^ 4)} ≤ Real.exp (-Real.exp (z / 8)) := by
    filter_upwards [hY.eventually hstep, eventually_ge_atTop 300] with z h1 h30
    rintro M ⟨⟨S, hS⟩, -⟩
    have h0 : 0 < z := by linarith
    have hYz : z ≤ Yz κ z := by
      have : 0 ≤ κ * z := by positivity
      rw [Yz]; linarith
    have h2 := h1 (Tz κ z) (BirthM.ro z) (hTY z (by linarith)).1 (hTY z (by linarith)).2 (hro z (by linarith)).1 (hro z (by linarith)).2 S Ω Pr X hX
    have e1 : S.W = fun p => Real.exp (U.v p.t - tz z) / M p := by
      funext p
      rw [Bar.W, hS, Tz, show U.v p.t - (tz z + κ * z / 100) = -(κ * z / 100) + (U.v p.t - tz z) by ring, Real.exp_add,
        mul_div_mul_left _ _ (Real.exp_pos _).ne']
    have e2 : S.under = Rg κ U z M := by rw [Bar.under, e1, add_zero]; rfl
    rw [e1, e2] at h2
    refine (measureReal_mono fun ω hω => ?_).trans (h2.trans (Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 (by linarith)))))
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 (by linarith)))) (lt_of_lt_of_le hω ?_)
    refine Stat.badProb_mono fun x _ => ?_
    have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le hYz 4)
    linarith
  have hG : ∀ᶠ z : ℝ in atTop, ∃ G : Finset (Mink d → ℝ), (∀ g ∈ G, g ∈ Hz κ a U z) ∧ (G.card : ℝ) ≤ Real.exp (Real.exp (z / 64)) ∧
      ∀ h ∈ Hz κ a U z, ∃ g ∈ G, ∀ p ∈ Sl κ U z, |h p - g p| ≤ (z ^ 5)⁻¹ / 8 * (z ^ p₀)⁻¹ := by
    obtain ⟨J₀, -, hJ⟩ := ha
    have ha1 : (0 : ℝ) < 1 / (64 * (a + 1)) := by positivity
    filter_upwards [hne, eventually_exp_big 1 ha1, eventually_ge_atTop J₀, eventually_exp_big (6 + p₀) ha1,
      eventually_exp_big 7 ha1] with z hz h1 h2 h3 h4
    obtain ⟨hz, hrad⟩ := hz
    have h0 := hz.z0
    have h30 := hz.z30
    have eJ : 1 / (64 * (a + 1)) * z = z / (64 * ((a : ℝ) + 1)) := by ring
    rw [eJ] at h1 h3 h4
    rw [pow_one] at h1
    obtain ⟨G, g1, g2, g3⟩ := hJ (Real.exp (z / (64 * (a + 1)))) (h2.trans h1) (Sl κ U z) (fun p hp => by
      rw [pow_one]
      have b1 := slab_bdd hp
      have b2 : Yz κ z ^ 6 ≤ z ^ 7 := by
        have b3 : Yz κ z ≤ 2 * z := by have := hz.sh; rw [Yz]; linarith
        have b4 : 0 ≤ Yz κ z := by have := hz.sh; rw [Yz]; linarith
        calc _ ≤ (2 * z) ^ 6 := pow_le_pow_left₀ b4 b3 6
          _ = 64 * z ^ 6 := by ring
          _ ≤ z * z ^ 6 := by gcongr; linarith
          _ = _ := by ring
      linarith) (Hz κ a U z) (fun h hh => hh.2)
    refine ⟨G, g1, g2.trans (Real.exp_le_exp.2 ?_), fun h hh => ?_⟩
    · rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    · obtain ⟨g, hg, hh⟩ := g3 h hh
      refine ⟨g, hg, fun p hp => (hh p hp).trans ?_⟩
      rw [pow_one]
      refine (inv_anti₀ (by positivity) h3).trans ?_
      have e6 : (z ^ (6 + p₀))⁻¹ = (z ^ 5)⁻¹ * z⁻¹ * (z ^ p₀)⁻¹ := by rw [← mul_inv, ← mul_inv]; congr 1; ring
      rw [e6, div_eq_mul_inv]
      have : z⁻¹ ≤ 8⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      gcongr
  filter_upwards [ae_net (Pr := Pr) (X := X) 6 hS hG, ae_ncard2 U.toReg hX] with ω h1 h2
  have h2' := (tendsto_nat_floor_atTop (α := ℝ)).eventually h2
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.1 hne
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (h1.and (h2'.and ((eventually_ge_atTop z₀).and
    (eventually_exp_big 2 (show (0 : ℝ) < 1 / 4 by norm_num)))))
  refine ⟨max y₀ 300, le_max_right _ _, fun y hy F hF hup hFk D hs hf => ?_⟩
  have hy40 := (le_max_right _ _).trans hy
  obtain ⟨⟨z, hyz, hz1, hz2, hb⟩, ⟨hfin, hcard⟩, hyz₀, h3e⟩ := hy₀ y ((le_max_left _ _).trans hy)
  have hz := (hz₀ z (hyz₀.trans hyz)).1
  have hy0 : 0 < y := by linarith
  have hyf := Nat.floor_le hy0.le
  have h3 : (y ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨M, hMz, hMF⟩ := hFk z hyz (by linarith)
  have hFz : ∀ p, (z ^ p₀)⁻¹ ≤ F p := fun p => (inv_anti₀ (by positivity) (pow_le_pow_left₀ hy0.le hyz _)).trans (hF p)
  obtain ⟨g, -, hg, hbad⟩ := hb _ hMz
  have hclose : z - (z ^ 5)⁻¹ ≤ y := by
    have h4 : z ^ 5 ≤ y ^ 6 := by
      have h5 : z ^ 5 ≤ (2 * y) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have h6 : (2 * y) ^ 5 = 32 * y ^ 5 := by ring
      have h7 : y ^ 6 = y * y ^ 5 := by ring
      have h8 : 0 < y ^ 5 := by positivity
      nlinarith
    have h5 := inv_anti₀ (by have := hz.z0; positivity) h4
    linarith
  have hsub : Rg κ U z g ⊆ {q : Mink d | q.t ≤ U.time (5 / 4 * (⌊y⌋₊ : ℝ) + 4) ∧
      q.x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (((⌊y⌋₊ : ℝ) + 1) ^ 4)} := by
    intro q hq
    have hz0 := hz.z0
    have a1 := hq.2.1
    have a2 := tz_bd (by linarith [hz.z30] : 30 ≤ z)
    have a3 := hz.sh
    have a1' := a1
    rw [Tz] at a1
    have a0 : (0 : ℝ) ≤ ⌊y⌋₊ := Nat.cast_nonneg _
    refine ⟨U.le_time_iff.2 (by linarith), ?_⟩
    rw [mem_closedBall_zero_iff]
    have b3 := hq.1.2
    rw [BirthM.ro] at b3
    have b4 := U.v_sub_ge hq.1.1.le
    rw [show U.v (U.start (Tz κ z) (κ * Yz κ z)) = Tz κ z - 3 / 2 * (κ * Yz κ z) from U.v_time _] at b4
    have b6 : q.t - U.start (Tz κ z) (κ * Yz κ z) ≤ z ^ 2 := by
      refine le_of_mul_le_mul_left (a := U.g₀) ?_ U.g₀_pos
      have := mul_le_mul_of_nonneg_right hz.g1 hz0.le
      linarith
    have b7 : z ^ 4 ≤ ((⌊y⌋₊ : ℝ) + 1) ^ 4 := pow_le_pow_left₀ hz0.le hz2 4
    linarith
  have hRf : (X ω ∩ Rg κ U z g).Finite := hfin.subset (inter_subset_inter_right _ hsub)
  classical
  refine ⟨U.cone (Tz κ z) (κ * Yz κ z) (BirthM.ro z), Rg κ U z g,
    fun q => if q ∈ Rg κ U z g then Real.exp (U.v q.t - tz z) / g q else 1,
    upper_cone, fun q hq => hq.1, hRf, ?_, fun x hx hxH => ?_, ?_, fun q hq => ?_⟩
  · refine le_trans ?_ (hcard.trans (Real.exp_le_exp.2 (by linarith)))
    exact_mod_cast ncard_le_ncard (inter_subset_inter_right _ hsub) hfin
  · exact hz.det1 hFz hMF.1 hg hclose hyz hup hxH (fun h => hs x hx h) (fun h => hf x hx h)
  · refine (Stat.badProb_mono (V := fun q => Real.exp (U.v q.t - tz z) / g q) (g := 1 / z ^ 4) fun x hx => ?_).trans
      (hbad.trans (Real.exp_le_exp.2 ?_))
    · rw [ite_eq_left hx.2]
      have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hy0.le hyz 4)
      linarith
    · have h4 : Real.exp (1 / 4 * y) ≤ Real.exp (z / 4) := Real.exp_le_exp.2 (by linarith)
      nlinarith
  · obtain ⟨h3, h4⟩ := hz.det2 hFz hMF.1 hMF.2 hg hclose hyz hq.1 hq.2
    refine ⟨h3, ?_⟩
    change _ ≤ if q ∈ Rg κ U z g then _ else (1 : ℝ)
    by_cases h5 : q ∈ Rg κ U z g
    · rw [ite_eq_left h5]; exact h4 h5
    · rw [ite_eq_right h5]
      have : 1 / y ^ 4 ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by
        have : y ≤ y ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        linarith)
      linarith

end UniverseBirth.Dn
