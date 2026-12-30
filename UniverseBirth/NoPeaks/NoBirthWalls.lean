/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthFamily

/-!
# The two walls at the level `z`

The first wall is large near the side of the region, and very small near the center. The second one is small and nearly
constant: it makes the barrier active everywhere.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

/-- The parameters of the walls. -/
structure WPar where
  (C e c c₀ CF b κ : ℝ)
  p₀ : ℕ

namespace WPar

variable (P : WPar) (U : Mon d ξ) (z : ℝ)

/-- The top level. -/
noncomputable def tz (z : ℝ) : ℝ := z + 1 / z + (z ^ 5)⁻¹
noncomputable def Kz : ℝ := U.si (U.time (tz z + P.c₀ + 1))
noncomputable def w₁ (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (wn U (P.Kz U z) (3 * (P.κ * z) - P.b * (BirthM.ro z - 2)) P.b p)
noncomputable def w₂ (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (wn U (P.Kz U z) (-(P.κ * z / 32)) (z ^ 5)⁻¹ p)

/-- The argument of the walls. -/
noncomputable def ag (U : Mon d ξ) (K : ℝ) (p : Mink d) : ℝ := √(1 + ‖p.x‖ ^ 2) + (d + 6) * ta U K p.t + U.Ja p.t

/-- A bound of the width of the slab. -/
noncomputable def Bz : ℝ := (3 / 2 * (P.κ * z) + P.c₀ + 1) * (U.g₀⁻¹ + (d + 6) * U.g₀⁻¹ ^ 2) + 2 * U.g₀⁻¹ ^ 2 + 1

/-- `z` is large. -/
structure Nz : Prop where
  big : BigLam U (tz z) P.c₀ (P.κ * z) (BirthM.ro z)
  z30 : 30 ≤ z
  κ1 : P.κ ≤ 1 / 2
  b0 : 0 < P.b
  b1 : P.b ≤ 1
  hbz : (z ^ 5)⁻¹ ≤ P.b
  sm : Sm d P.C P.e P.c
  C18 : 18 * ((d : ℝ) + 6) ^ 2 ≤ P.C
  c8 : P.c ≤ 1 / 8
  hbe : 108 * ((d : ℝ) + 6) ^ 3 * (P.b * (3 * U.g₀⁻¹ ^ 2)) ≤ P.e
  hbe1 : 72 * ((d : ℝ) + 6) ^ 2 * (P.b * (3 * U.g₀⁻¹ ^ 2)) ≤ 1
  B1 : P.b * (P.Bz U z + 2) ≤ P.κ * z
  B2 : (z ^ 5)⁻¹ * (z ^ 4 + P.Bz U z) ≤ P.κ * z / 64
  B3 : 4 * (P.κ * z) - P.b * z ^ 2 ≤ -((5 + P.p₀) * Real.log z + Real.log 2)
  B4 : -(P.κ * z / 64) ≤ -((5 + P.p₀) * Real.log z + Real.log 2)
  side : Real.log 16 + P.c₀ + 1 ≤ 2 * (P.κ * z)
  CF0 : 0 ≤ P.CF
  last : Real.exp (-(P.κ * z / 4)) * (P.CF * Real.exp (P.κ * z / 32) + 1) ≤ P.c / 2 * ((z ^ 5)⁻¹ * (Real.exp (-(P.κ * z / 8)) / 3))
  v₀z : U.v U.η₁ ≤ z / 4

variable {P U z} (hz : P.Nz U z)
include hz

lemma Nz.z0 : 0 < z := by linarith [hz.z30]

lemma Nz.tz_bd : z ≤ tz z ∧ tz z ≤ z + 1 := by
  have h0 := hz.z0
  have h30 := hz.z30
  have h1 : 1 / z ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have h2 : (z ^ 5)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le two_pos ((show 2 ≤ z by linarith).trans (le_self_pow₀ (by linarith) (by norm_num)))
  have h3 : 0 < 1 / z := by positivity
  have h4 : 0 < (z ^ 5)⁻¹ := by positivity
  rw [tz]; constructor <;> linarith

/-- The arguments of the walls. -/
lemma Nz.arg {p : Mink d} (hp : p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z)) :
    0 ≤ ta U (P.Kz U z) p.t ∧ ‖p.x‖ ≤ ag U (P.Kz U z) p ∧
    ag U (P.Kz U z) p ≤ ‖p.x‖ + (P.Bz U z - (3 / 2 * (P.κ * z) + P.c₀ + 1) * U.g₀⁻¹) ∧
    ‖p.x‖ ≤ BirthM.ro z + (3 / 2 * (P.κ * z) + P.c₀ + 1) * U.g₀⁻¹ := by
  obtain ⟨a1, a2⟩ := slab_after hz.big hp
  have h1 := Mon.si_mono a1.le a2.le
  have h2 := Mon.si_bd a1.le a2.le
  have h3 := U.v_strictMono.monotone hp.1.1.le
  rw [show U.v (U.start (tz z) (P.κ * z)) = tz z - 3 / 2 * (P.κ * z) from U.v_time _] at h3
  rw [U.v_time] at h2
  have hJ := Mon.Ja_bd a1.le
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hH : 0 < U.g₀⁻¹ := inv_pos.2 U.g₀_pos
  have hτ : 0 ≤ ta U (P.Kz U z) p.t := sub_nonneg.2 h1
  have hτ2 : ta U (P.Kz U z) p.t ≤ U.g₀⁻¹ ^ 2 * (3 / 2 * (P.κ * z) + P.c₀ + 1) := by
    refine h2.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  have hx : ‖p.x‖ ≤ √(1 + ‖p.x‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hx2 : √(1 + ‖p.x‖ ^ 2) ≤ 1 + ‖p.x‖ := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg p.x]⟩
  have h9 : 0 ≤ ((d : ℝ) + 6) * ta U (P.Kz U z) p.t := mul_nonneg (by linarith) hτ
  refine ⟨hτ, by rw [ag]; linarith [hJ.1], ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hτ2 (show 0 ≤ (d : ℝ) + 6 by linarith)
    rw [Bz, ag]; linarith [hJ.2]
  · have h4 := hp.1.2
    have h5 := U.v_sub_ge hp.1.1.le
    rw [show U.v (U.start (tz z) (P.κ * z)) = tz z - 3 / 2 * (P.κ * z) from U.v_time _] at h5
    have h6 : U.v p.t < tz z + P.c₀ + 1 := hp.2
    have h7 : p.t - U.start (tz z) (P.κ * z) ≤ (3 / 2 * (P.κ * z) + P.c₀ + 1) * U.g₀⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ U.g₀_pos]; linarith
    linarith

lemma Nz.w₁_le {p : Mink d} (hp : p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z)) : P.w₁ U z p ≤ Real.exp (4 * (P.κ * z)) := by
  obtain ⟨-, -, h1, h2⟩ := hz.arg hp
  refine Real.exp_le_exp.2 ?_
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (show _ ≤ BirthM.ro z + P.Bz U z by linarith)) hz.b0.le
  have h4 := hz.B1
  change 3 * (P.κ * z) - P.b * (BirthM.ro z - 2) + P.b * ag U (P.Kz U z) p ≤ _
  linarith

lemma Nz.w₂_le {p : Mink d} (hp : p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z)) : P.w₂ U z p ≤ Real.exp (-(P.κ * z / 64)) := by
  obtain ⟨-, -, h1, h2⟩ := hz.arg hp
  refine Real.exp_le_exp.2 ?_
  have h0 := hz.z0
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (show _ ≤ z ^ 4 + P.Bz U z by
    rw [BirthM.ro] at h2; linarith [sq_nonneg z])) (show 0 ≤ (z ^ 5)⁻¹ by positivity)
  have h4 := hz.B2
  change -(P.κ * z / 32) + (z ^ 5)⁻¹ * ag U (P.Kz U z) p ≤ _
  linarith

lemma Nz.w₂_ge {p : Mink d} (hp : p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z)) : Real.exp (-(P.κ * z / 32)) ≤ P.w₂ U z p := by
  obtain ⟨-, h1, -, -⟩ := hz.arg hp
  refine Real.exp_le_exp.2 (le_add_of_nonneg_right ?_)
  have h0 := hz.z0
  exact mul_nonneg (by positivity) ((norm_nonneg _).trans h1)

lemma Nz.w₁_side {p : Mink d} (hp : p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z)) (hx : BirthM.ro z - 2 ≤ ‖p.x‖) :
    16 * Real.exp (P.κ * z + P.c₀ + 1) ≤ P.w₁ U z p := by
  obtain ⟨-, h1, -, -⟩ := hz.arg hp
  have h2 := mul_le_mul_of_nonneg_left (hx.trans h1) hz.b0.le
  have h3 := hz.side
  have e : (16 : ℝ) = Real.exp (Real.log 16) := (Real.exp_log (by norm_num)).symm
  rw [e, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  change _ ≤ 3 * (P.κ * z) - P.b * (BirthM.ro z - 2) + P.b * ag U (P.Kz U z) p
  linarith

/-- The walls are negligible near the center. -/
lemma Nz.small {p : Mink d} (hp : p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z)) (hx : ‖p.x‖ ≤ (z - 1 / 2) ^ 4) :
    P.w₁ U z p + P.w₂ U z p ≤ (z ^ 5)⁻¹ * (z ^ P.p₀)⁻¹ := by
  have h0 := hz.z0
  have h30 := hz.z30
  have e : (z ^ 5)⁻¹ * (z ^ P.p₀)⁻¹ = 2 * Real.exp (-((5 + P.p₀) * Real.log z + Real.log 2)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos, Real.exp_neg, mul_comm (5 + (P.p₀ : ℝ)),
      Real.exp_mul, Real.exp_log h0, ← mul_inv, ← pow_add]
    norm_cast; field_simp
  have h1 := (hz.w₂_le hp).trans (Real.exp_le_exp.2 hz.B4)
  have h2 : P.w₁ U z p ≤ Real.exp (-((5 + P.p₀) * Real.log z + Real.log 2)) := by
    refine Real.exp_le_exp.2 ?_
    obtain ⟨-, -, a1, a2⟩ := hz.arg hp
    have hg0 : 0 ≤ (3 / 2 * (P.κ * z) + P.c₀ + 1) * U.g₀⁻¹ := by
      have := hz.big.lam_ge; have := hz.big.c0
      exact mul_nonneg (by linarith) (inv_pos.2 U.g₀_pos).le
    have h4 : ‖p.x‖ - BirthM.ro z ≤ -z ^ 2 := by
      have h5 : (z - 1 / 2) ^ 4 = z ^ 4 - 2 * z ^ 3 + 3 / 2 * z ^ 2 - 1 / 2 * z + 1 / 16 := by ring
      have h6 : z ^ 3 = z * z ^ 2 := by ring
      rw [BirthM.ro]
      nlinarith [sq_nonneg z]
    have h5 := mul_le_mul_of_nonneg_left (a1.trans (show _ ≤ BirthM.ro z - z ^ 2 + P.Bz U z by linarith)) hz.b0.le
    have h6 := hz.B1
    have h7 := hz.B3
    change 3 * (P.κ * z) - P.b * (BirthM.ro z - 2) + P.b * ag U (P.Kz U z) p ≤ _
    linarith
  rw [e]; linarith

/-- A barrier with the two walls. -/
noncomputable def full (P : WPar) (U : Mon d ξ) (z : ℝ) (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : Mink d) : ℝ :=
  F p + P.w₂ U z p + P.w₁ U z p

lemma Nz.wall_tm {a₀ b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ P.b) :
    IsTm U P.C P.e P.c (U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z)) (fun p => Real.exp (wn U (P.Kz U z) a₀ b p))
      (fun p => Real.exp (wn U (P.Kz U z) a₀ b p) * (b * (U.La p.1 + U.Ja p.1))) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hH : 0 ≤ 3 * U.g₀⁻¹ ^ 2 := by positivity
  have key := fun (p : ℝ × EuclideanSpace ℝ (Fin d)) (hp : U.η₁ ≤ p.1) =>
    wn_act (U := U) (K₀ := P.Kz U z) (a₀ := a₀) (b := b) (t := p.1) (x := p.2) hp hb0 (hb.trans hz.b1)
      (e := P.b * (3 * U.g₀⁻¹ ^ 2)) hz.hbe1 (by
        have h1 := Mon.La_le hp
        have h2 := (Mon.Ja_bd hp).2
        have h3 := (Mon.Ja_bd hp).1
        have h4 := Mon.La_pos hp
        exact mul_le_mul hb (by linarith) (by linarith) hz.b0.le)
  have hη : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z) → U.η₁ ≤ p.1 :=
    fun p hp => (slab_after hz.big hp).1.le
  refine IsTm.of_pt (fun w => Real.exp (wn U (P.Kz U z) a₀ b w) * (b * (-((d + 6 : ℝ) - 1) * U.La w.1 - 1 / 2 * U.Ja w.1)))
    (fun w => Real.exp (wn U (P.Kz U z) a₀ b w) • (b * (√(1 + ‖w.2‖ ^ 2))⁻¹) • w.2) fun p hp => ?_
  obtain ⟨b', Q, H, h1, h2⟩ := key p (hη p hp)
  exact ⟨b', Q, H, h1, h2.mono hz.C18 hz.hbe hz.c8⟩

/-- **The barrier with the two walls.** -/
theorem Nz.bar {F s : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsTm U P.C P.e P.c (U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z)) F s) (hF0 : ∀ p, 0 < F p) (hF1 : ∀ p, F p ≤ P.CF) :
    ∃ S : Bar U.toReg (tz z) P.c₀ (P.κ * z) (BirthM.ro z), (∀ p : Mink d, S.M p = P.full U z F p) ∧
      ∀ p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z), ∃ D : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ,
        HasFDerivAt (P.full U z F) D p ∧ ‖D‖ ≤ U.g p.t * P.full U z F p := by
  have hη : ∀ p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z), U.η₁ ≤ (p : ℝ × EuclideanSpace ℝ (Fin d)).1 :=
    fun p hp => (slab_after hz.big hp).1.le
  have h0 := hz.z0
  have hC : 0 ≤ P.C := by linarith [hz.sm.C1]
  have h1 := (hF.add hC hz.sm.e0 hη (hz.wall_tm (a₀ := -(P.κ * z / 32)) (b := (z ^ 5)⁻¹) (by positivity) hz.hbz)).add hC hz.sm.e0 hη
    (hz.wall_tm (a₀ := 3 * (P.κ * z) - P.b * (BirthM.ro z - 2)) (b := P.b) hz.b0.le le_rfl)
  have hw : ∀ p, 0 < P.w₁ U z p ∧ 0 < P.w₂ U z p := fun p => ⟨Real.exp_pos _, Real.exp_pos _⟩
  refine h1.bar hz.sm hz.big (fun p hp => ?_) ⟨P.CF + Real.exp (-(P.κ * z / 64)) + Real.exp (4 * (P.κ * z)), fun p hp =>
    add_le_add (add_le_add (hF1 _) (hz.w₂_le hp)) (hz.w₁_le hp)⟩ (fun p hp hx => ?_) (fun p hp => ?_)
  · have h2 := hz.w₂_ge hp
    have h3 : Real.exp (-(P.κ * z / 16)) ≤ Real.exp (-(P.κ * z / 32)) :=
      Real.exp_le_exp.2 (by linarith [hz.big.lam_ge])
    change _ ≤ F p + P.w₂ U z p + P.w₁ U z p
    linarith [hF0 p, (hw p).1]
  · have h2 := hz.w₁_side hp hx
    change _ ≤ F p + P.w₂ U z p + P.w₁ U z p
    linarith [hF0 p, (hw p).2]
  · change _ * (F p + P.w₂ U z p + P.w₁ U z p) ≤ P.c / 2 * (s p + P.w₂ U z p * ((z ^ 5)⁻¹ * (U.La p.t + U.Ja p.t)) +
      P.w₁ U z p * (P.b * (U.La p.t + U.Ja p.t)))
    obtain ⟨a1, a2⟩ := slab_after hz.big hp
    have hs0 : 0 ≤ s p := by
      obtain ⟨_, _, _, _, _, h⟩ := hF
      exact (h p hp).2.s0
    have hJ := (Mon.Ja_bd a1.le).1
    have hL : Real.exp (-(P.κ * z / 8)) / 3 ≤ U.La p.t := by
      have h2 := Mon.el_le_La a1.le
      have h3 := hz.big.g_up _ a1.le (le_of_lt hp.2)
      have h4 := pow_le_pow_left₀ (Real.exp_pos _).le (inv_anti₀ (U.g_pos p.t) h3 |>.trans' (le_of_eq (Real.exp_neg _))) 2
      rw [← Real.exp_nat_mul] at h4
      rw [show -(P.κ * z / 8) = ((2 : ℕ) : ℝ) * -(P.κ * z / 16) by push_cast; ring]
      have h5 : ((U.g p.t)⁻¹) ^ 2 = U.el p.t := rfl
      linarith
    have hLJ := hL.trans (le_add_of_nonneg_right hJ)
    have hz5 : 0 < (z ^ 5)⁻¹ := by positivity
    obtain ⟨w1, w2⟩ := hw p
    have h3 := hz.w₂_ge hp
    have q1 := mul_le_mul_of_nonneg_left hLJ hz5.le
    have q2 := q1.trans (mul_le_mul_of_nonneg_right hz.hbz ((by positivity : 0 ≤ Real.exp (-(P.κ * z / 8)) / 3).trans hLJ))
    have q3 := mul_le_mul_of_nonneg_left q1 w2.le
    have q4 := mul_le_mul_of_nonneg_left q2 w1.le
    have q5 := mul_le_mul_of_nonneg_right hz.last (add_pos w1 w2).le
    have hc := hz.sm.c0
    have q6 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs0 q3) q4) (show 0 ≤ P.c / 2 by linarith)
    refine le_trans ?_ (q5.trans (le_trans (le_of_eq (by ring)) q6))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have q7 : 1 ≤ Real.exp (P.κ * z / 32) * (P.w₁ U z p + P.w₂ U z p) := by
      have := mul_le_mul_of_nonneg_left (h3.trans (le_add_of_nonneg_left w1.le)) (Real.exp_pos (P.κ * z / 32)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have q8 := mul_le_mul_of_nonneg_left q7 hz.CF0
    linarith [hF1 p]

end WPar

end UniverseBirth
