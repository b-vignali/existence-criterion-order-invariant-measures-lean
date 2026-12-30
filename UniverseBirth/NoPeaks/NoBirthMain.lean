/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthDescent
public import UniverseBirth.NoPeaks.BarStep
public import UniverseBirth.Threshold.NoBirth.FiniteNet
public import UniverseBirth.Threshold.NoBirth.LightConeCount

/-!
# No list when the blur diverges and `ℓ` does not tend to zero
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

namespace NDesc

open NStart

/-- The parameters of the barrier. -/
lemma exists_par (hd : 1 ≤ d) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (a : ℕ) : ∃ ξ : ℝ, 0 < ξ ∧ 20 * ((d : ℝ) + 1) * ξ ≤ 1 ∧
    ∀ (U : Mon d ξ) (CF c₀ : ℝ), 0 < CF → 0 ≤ c₀ → CF ≤ Real.exp c₀ → ∃ (P : WPar) (e₀ : ℝ), P.Good U a ∧ P.κ ≤ κ₀ ∧ 64 * ξ ≤ P.κ ∧
      P.CF = CF ∧ P.c₀ = c₀ ∧ P.p₀ = d + 5 ∧ 0 < e₀ ∧ 400000 * e₀ ≤ 1 ∧ 3 * 200 ^ 2 ≤ P.C ∧
      18 * 200 ^ 3 * (4000 * e₀) ≤ P.e ∧ P.c = 1 / 3072 := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (min κ₀ (1 / 2)) (min (1 / (384 * ((a : ℝ) + 1))) (1 / (20 * ((d : ℝ) + 1)))) := ⟨_, rfl⟩
  have h0 : 0 < κ := by rw [hκ]; positivity
  have h1 : κ ≤ κ₀ := hκ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have h2 : κ ≤ 1 / 2 := hκ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have h3 : κ ≤ 1 / (384 * ((a : ℝ) + 1)) := hκ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have h4 : κ ≤ 1 / (20 * ((d : ℝ) + 1)) := hκ ▸ (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h3 h4
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨κ / 64, by positivity, by nlinarith, fun U CF c₀ hCF hc₀ hC => ?_⟩
  obtain ⟨C, hC'⟩ : ∃ C, C = max (3 * 200 ^ 2) (18 * ((d : ℝ) + 6) ^ 2) := ⟨_, rfl⟩
  have c1 : 3 * 200 ^ 2 ≤ C := hC' ▸ le_max_left _ _
  have c2 : 18 * ((d : ℝ) + 6) ^ 2 ≤ C := hC' ▸ le_max_right _ _
  obtain ⟨e, he0, hsm⟩ := exists_sm d (C := C) (c := 1 / 3072) (by linarith) (by norm_num) (by norm_num)
  have hg := inv_pos.2 U.g₀_pos
  obtain ⟨A₁, hA₁⟩ : ∃ x, x = 108 * ((d : ℝ) + 6) ^ 3 * (3 * U.g₀⁻¹ ^ 2) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ x, x = 72 * ((d : ℝ) + 6) ^ 2 * (3 * U.g₀⁻¹ ^ 2) := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ x, x = 3 * (U.g₀⁻¹ + ((d : ℝ) + 6) * U.g₀⁻¹ ^ 2) := ⟨_, rfl⟩
  have a1 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have a2 : 0 ≤ A₂ := by rw [hA₂]; positivity
  have a3 : 0 ≤ A₃ := by rw [hA₃]; positivity
  obtain ⟨b, hb⟩ : ∃ b, b = min e 1 / (1 + A₁ + A₂ + A₃) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hbA : b * (1 + A₁ + A₂ + A₃) = min e 1 := by rw [hb]; field_simp
  have hbe := min_le_left e 1
  have hb1 := min_le_right e 1
  have q1 := mul_nonneg hb0.le a1
  have q2 := mul_nonneg hb0.le a2
  have q3 := mul_nonneg hb0.le a3
  have hbA' : b + b * A₁ + b * A₂ + b * A₃ = min e 1 := by rw [← hbA]; ring
  refine ⟨⟨C, e, 1 / 3072, c₀, CF, b, κ, d + 5⟩, min (1 / 400000) (e / (18 * 200 ^ 3 * 4000)), ?_, h1, by simp; linarith, rfl, rfl, rfl,
    by positivity, ?_, c1, ?_, rfl⟩
  · refine ⟨by positivity, by simp; linarith, h2, ?_, hc₀, hb0, by simp; linarith, hsm, c2, by norm_num, ?_, ?_, ?_, hCF.le, hC⟩
    · simp only; nlinarith
    · calc _ = b * A₁ := by rw [hA₁]; ring
        _ ≤ e := by linarith
    · calc _ = b * A₂ := by rw [hA₂]; ring
        _ ≤ 1 := by linarith
    · calc _ = b * A₃ := by rw [hA₃]; ring
        _ ≤ 1 := by linarith
  · have := min_le_left (1 / 400000) (e / (18 * 200 ^ 3 * 4000)); linarith
  · have h := min_le_right (1 / 400000) (e / (18 * 200 ^ 3 * 4000))
    rw [le_div_iff₀ (by norm_num)] at h
    linarith

lemma v_tendsto (U : Reg d) : Tendsto U.v atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (U.time b)).mono fun _ h => U.time_le_iff.1 h

lemma time_tendsto (U : Reg d) : Tendsto U.time atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (U.v b)).mono fun _ h => U.le_time_iff.2 h

/-- The levels that are large enough. -/
lemma ev_lev (U : Reg d) (c₀ : ℝ) : ∀ᶠ y : ℝ in atTop, 2 ≤ Real.log y ∧ 2 * U.v U.η₁ ≤ y ∧ y / 2 ≤ y - (d + 3) * Real.log y ∧
    y + 1 + c₀ ≤ (y - Real.log 2) ^ (4 / 3 : ℝ) := by
  have h1 : Tendsto (fun y : ℝ => (y - 1) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (2 * U.v U.η₁),
    Stat.mul_log_le (show (0 : ℝ) ≤ d + 3 by positivity) (show (0 : ℝ) < 1 / 2 by norm_num), h1.eventually_ge_atTop 2,
    eventually_ge_atTop (3 + c₀), eventually_ge_atTop 2] with y a1 a2 a3 a4 a5 a6
  refine ⟨a1, a2, by linarith, ?_⟩
  have hl := Real.log_two_lt_d9
  have h10 : (y - 1) ^ (4 / 3 : ℝ) ≤ (y - Real.log 2) ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h11 : (y - 1) ^ (4 / 3 : ℝ) = (y - 1) * (y - 1) ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Low sets**, when `ℓ` does not tend to zero. -/
theorem lowAt (d : ℕ) (hd : 1 ≤ d) : ∃ ξ : ℝ, 0 < ξ ∧ ∀ U : Mon d ξ, U.tail U.η₁ = ∞ →
    (∃ G, ∃ᶠ η in atTop, U.g η ≤ G) → LowAt.{u} U.toReg := by
  obtain ⟨κ₀, hκ₀, hstep⟩ := UniverseBirth.barStep.{u} d
  obtain ⟨a, hnet⟩ := JNet.finiteNet d 1
  obtain ⟨ξ, hξ, hξd, hpar⟩ := exists_par hd hκ₀ a
  refine ⟨ξ, hξ, fun U htail ⟨G₀, hG₀⟩ Ω _ Pr _ X hX => ?_⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨G, hG⟩ : ∃ G, G = max G₀ 1 := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  have hfr : ∃ᶠ η in atTop, U.g η ≤ G := hG₀.mono fun η h => h.trans (hG ▸ le_max_left _ _)
  -- the mesh of the first count
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (√d * (Real.exp (0 + 2) * G))
  let hh : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hhp : ∀ n, 0 < hh n := fun n => by positivity
  obtain ⟨C₁, hC₁⟩ : ∃ x, x = 4 * Real.exp 2 / hh n₀ ^ d := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; have := hhp n₀; positivity
  obtain ⟨CF, hCF⟩ : ∃ x, x = 4 * Real.exp C₁ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ x, x = C₁ + 2 := ⟨_, rfl⟩
  have hCF0 : 0 < CF := by rw [hCF]; positivity
  have hCF4 : 4 ≤ CF := by rw [hCF]; linarith [Real.one_le_exp hC₁0.le]
  have he2 : 4 ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hCFc : CF ≤ Real.exp c₀ := by
    rw [hCF, hc₀, Real.exp_add, mul_comm]; exact mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le
  obtain ⟨P, e₀, hP, hPκ, hPξ, hPF, hPc, hPp, he₀, he₀1, hPC, hPe, hPc'⟩ := hpar U CF c₀ hCF0 (by linarith) hCFc
  obtain ⟨H, hH⟩ : ∃ H, H = U.g₀⁻¹ ^ 2 := ⟨_, rfl⟩
  have hH0 : 0 < H := by rw [hH]; have := U.g₀_pos; positivity
  obtain ⟨T₀, hT₀⟩ : ∃ T, T = max 1 (3 * H / e₀) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T₀ := hT₀ ▸ le_max_left _ _
  have hTe : 3 * U.g₀⁻¹ ^ 2 ≤ e₀ * T₀ := by
    have : 3 * H / e₀ ≤ T₀ := hT₀ ▸ le_max_right _ _
    rw [div_le_iff₀ he₀] at this
    rw [← hH]; linarith
  -- the almost sure events
  have ev1 := hP.ae_blocks (hnet) (hstep P.κ hP.κ0 hPκ ξ hξ hPξ U P.c₀ hP.c0) hX
  have hsml : 2 * ξ ≤ 1 / (10 * ((d : ℝ) + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have ev2 := ae_mn U (h := fun k => Real.exp (-(2 * ξ * k))) (fun k => Real.exp_pos _)
    (Eventually.of_forall fun k => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hsml (Nat.cast_nonneg k)))) hX
  have ev3 : ∀ᵐ ω ∂Pr, ∀ n : ℕ, ∀ᶠ k : ℕ in atTop, Mn U (X ω) (hh n) k := by
    refine ae_all_iff.2 fun n => ae_mn U (h := fun _ => hh n) (fun _ => hhp n) ?_ hX
    have : Tendsto (fun k : ℕ => Real.exp (-(1 / (10 * ((d : ℝ) + 1)) * k))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    exact (this.eventually (gt_mem_nhds (hhp n))).mono fun k h => h.le
  have hms : ∀ᶠ k : ℕ in atTop, Real.exp (9 / 10 * k) ≤ Real.exp k * Real.exp (-(2 * ξ * k)) ^ d ∧
      U.v U.η₁ ≤ k ∧ √d ≤ Real.exp (ξ * k - ξ) := by
    have h1 : Tendsto (fun k : ℕ => Real.exp (ξ * k - ξ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hξ))
    filter_upwards [h1.eventually_ge_atTop (√d), tendsto_natCast_atTop_atTop.eventually_ge_atTop (U.v U.η₁)] with k h1 h2
    exact ⟨mass_ge (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hsml (Nat.cast_nonneg k)))), h2, h1⟩
  filter_upwards [ev1, ev2, ev3] with ω hω1 hω2 hω3
  obtain ⟨y₀, hy₀, hω1⟩ := hω1
  obtain ⟨kf, hkf⟩ := eventually_atTop.1 (hω2.and hms)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (hω3 n₀)
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.1 ((ev_lev U.toReg c₀).and hP.eventually_ne)
  refine ⟨max (max y₀ y₁) kf, by linarith [le_max_left (max y₀ y₁) (kf : ℝ), le_max_left y₀ y₁], fun v hv => ?_⟩
  obtain ⟨⟨hv1, hv2⟩, hv3⟩ : (y₀ ≤ v ∧ y₁ ≤ v) ∧ (kf : ℝ) ≤ v := by simpa only [max_le_iff] using hv
  have hv300 : 300 ≤ v := hy₀.trans hv1
  have hv0 : 0 < v := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl9 := Real.log_two_lt_d9
  -- the height of the constant part of the barrier
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (v ^ (d + 4))⁻¹ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨Lδ, hLδ⟩ : ∃ x, x = Real.log (2 / δ) := ⟨_, rfl⟩
  have hLδ0 : 0 ≤ Lδ := by rw [hLδ]; exact Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hLe : Real.exp (-Lδ) = δ / 2 := by rw [hLδ, ← Real.log_inv, Real.exp_log (by positivity), inv_div]
  obtain ⟨L, hL⟩ : ∃ x, x = C₁ + 1 + Lδ := ⟨_, rfl⟩
  -- the mesh of the second count
  obtain ⟨n, hn⟩ := exists_nat_ge (√d * (Real.exp (L + 2) * G) + √d)
  have hs0 := Real.sqrt_nonneg (d : ℝ)
  have hn1 : √d * hh n ≤ 1 := by
    have : 0 ≤ √d * (Real.exp (L + 2) * G) := by positivity
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hn2 : √d * hh n * (Real.exp (L + 2) * G) ≤ 1 := by
    rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  have hn3 : √d * hh n₀ * (Real.exp (0 + 2) * G) ≤ 1 := by
    rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 (hω3 n)
  obtain ⟨M, hM⟩ : ∃ x, x = 4 * Real.exp 2 / hh n ^ d := ⟨_, rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ x, x = T₀ + H * (c₀ + 3 + Lδ) := ⟨_, rfl⟩
  obtain ⟨Θ', hΘ'2, hΘ'0, hΘ'⟩ : ∃ Θ', 2 * U.g₀⁻¹ ^ 2 ≤ Θ' ∧ 0 < Θ' ∧
      2 * Real.exp (Real.log Θ / 64 + 1) * M * Real.exp (1 - Real.log Θ' / 64) ≤ δ := by
    have h1 : Tendsto (fun x : ℝ => 2 * Real.exp (Real.log Θ / 64 + 1) * M * Real.exp (1 - Real.log x / 64)) atTop (𝓝 0) := by
      rw [← mul_zero (2 * Real.exp (Real.log Θ / 64 + 1) * M)]
      refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
      have := tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.atTop_div_const (show (0 : ℝ) < 64 by norm_num))
      exact tendsto_atBot_add_const_left _ 1 this
    obtain ⟨x, h2, h3, h4⟩ := ((h1.eventually (gt_mem_nhds hδ0)).and ((eventually_ge_atTop (2 * U.g₀⁻¹ ^ 2)).and
      (eventually_gt_atTop 0))).exists
    exact ⟨x, h3, h4, h2.le⟩
  -- the level where `ℓ` is not small
  have hsi := (Mon.tendsto_si htail).comp (time_tendsto U.toReg)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hsi.eventually_ge_atTop (Θ' + U.si (U.time (v + 1 + c₀))))
  obtain ⟨η, hηG, hη1, hη2, hη3, hη4, hη5, hη6, hη7⟩ := (hfr.and_eventually ((v_tendsto U.toReg).eventually ((eventually_ge_atTop (s₀ + C₁ + 1)).and
    ((eventually_ge_atTop (U.v U.η₁ + 2 + L)).and ((eventually_ge_atTop (k₂ + 2 + L)).and ((eventually_ge_atTop ((k₁ : ℝ) + 2)).and
    ((eventually_ge_atTop (v + C₁ + 1)).and ((eventually_ge_atTop (2 * L)).and (eventually_ge_atTop (U.v U.η₁ + 2)))))))))).exists
  obtain ⟨w, hw⟩ : ∃ w, w = U.v η := ⟨_, rfl⟩
  rw [← hw] at hη1 hη2 hη3 hη4 hη5 hη6 hη7
  have hgw : U.g (U.time w) ≤ G := by
    rwa [show U.time w = η from U.v_strictMono.injective (by rw [U.v_time, hw])]
  -- the first scale
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊(w - C₁ - v) / Real.log 2⌋₊ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = v + m * Real.log 2 := ⟨_, rfl⟩
  have hJw : J ≤ w - C₁ := by
    have h1 := Nat.floor_le (show 0 ≤ (w - C₁ - v) / Real.log 2 from div_nonneg (by linarith) hl.le)
    rw [← hm, le_div_iff₀ hl] at h1; linarith
  have hJw' : w - C₁ - 1 ≤ J := by
    have h1 := Nat.lt_floor_add_one ((w - C₁ - v) / Real.log 2)
    rw [← hm, div_lt_iff₀ hl] at h1; linarith
  have hvJ : v ≤ J := by rw [hJ]; have : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
                         linarith
  have hK : 0 < ⌈Real.exp J⌉₊ := Nat.ceil_pos.2 (Real.exp_pos _)
  refine ⟨⌈Real.exp J⌉₊, hK, fun D hD hDc B => ?_⟩
  have hc1 : Real.exp J ≤ D.card := by rw [hDc]; exact Nat.le_ceil _
  have hc2 : (D.card : ℝ) ≤ Real.exp J + 1 := by rw [hDc]; exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hJ1 : 1 ≤ Real.exp J := Real.one_le_exp (by linarith)
  have hfar : U.Far J D := NStart.far hξ (fun k hk => (hkf k hk).1) (fun k hk => (hkf k hk).2) (by linarith) (by linarith) hD (by linarith)
  -- no element far above
  have hVw : ∀ x ∈ D, ‖(x : Mink d).x‖ ≤ J ^ 4 → U.v (x : Mink d).t < w := fun x hx hxJ => by
    by_contra hcon
    have h1 := tips (hhp n₀) hk₁ hG0 hgw hn3 (by linarith) (by linarith) le_rfl hD (by linarith : (D.card : ℝ) ≤ 2 * Real.exp J)
      (F := {x}) (Finset.singleton_subset_iff.2 hx) (by simp) (fun y hy => by
        rw [Finset.mem_singleton.1 hy]
        exact ⟨by linarith, hxJ.trans (pow_le_pow_left₀ (by linarith) (by linarith) 4)⟩)
    rw [Finset.sum_singleton, min_eq_right (not_lt.1 hcon), ← hC₁] at h1
    have h2 : C₁ < Real.exp C₁ := by linarith [Real.add_one_le_exp C₁]
    have h3 : Real.exp (C₁ + J) ≤ Real.exp w := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_add] at h3
    exact absurd (h3.trans h1) (not_le.2 (mul_lt_mul_of_pos_right h2 (Real.exp_pos _)))
  -- the highest elements
  classical
  obtain ⟨Dn, hDn⟩ : ∃ Dn : Finset (X ω), Dn = D.filter fun x : X ω => ‖(x : Mink d).x‖ ≤ J ^ 4 ∧ J - Lδ ≤ U.v (x : Mink d).t := ⟨_, rfl⟩
  have hDn' : ∀ x ∈ Dn, x ∈ D ∧ ‖(x : Mink d).x‖ ≤ J ^ 4 ∧ J - Lδ ≤ U.v (x : Mink d).t := fun x hx => by
    rw [hDn] at hx; exact Finset.mem_filter.1 hx
  obtain ⟨F₀, hF₀, hF₁, hF₂⟩ := LowB.pick Dn (fun x => ix (hh n) (x : Mink d)) (fun x => U.v (x : Mink d).t)
  have hsum : ∑ x ∈ F₀, Real.exp (U.v (x : Mink d).t - J) ≤ M := by
    have h1 := tips (hhp n) hk₂ hG0 hgw hn2 (by linarith) (by linarith) (by linarith) hD (by linarith : (D.card : ℝ) ≤ 2 * Real.exp J)
      (F := F₀) (fun x hx => (hDn' x (hF₀ hx)).1) hF₁ (fun y hy => by
        obtain ⟨-, h2, h3⟩ := hDn' y (hF₀ hy)
        exact ⟨by linarith, h2.trans (pow_le_pow_left₀ (by linarith) (by linarith) 4)⟩)
    rw [← hM] at h1
    have h2 : ∀ x ∈ F₀, Real.exp (U.v (x : Mink d).t - J) = Real.exp (min (U.v (x : Mink d).t) w) * Real.exp (-J) := fun x hx => by
      obtain ⟨h1, h2, -⟩ := hDn' x (hF₀ hx)
      rw [min_eq_left (hVw x h1 h2).le, ← Real.exp_add]; rfl
    rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  -- the barrier
  obtain ⟨K₀, hK₀⟩ : ∃ x, x = T₀ + U.si (U.time (J + c₀ + 3)) := ⟨_, rfl⟩
  have hta : ∀ t, U.η₁ ≤ t → U.v t ≤ J + c₀ + 3 → T₀ ≤ ta U K₀ t := fun t h1 h2 => by
    have := Mon.si_mono h1 (U.le_time_iff.2 h2)
    rw [ta, hK₀]; linarith
  obtain ⟨f, hf⟩ : ∃ f : Mink d → ℝ, f = Fb U K₀ δ CF (F₀.map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun p => 2 * Real.exp (Real.log Θ / 64 + 1) * Real.exp (U.v p.t - J)) := ⟨_, rfl⟩
  have hS : ∀ p, δ ≤ Sm₀ U K₀ δ (F₀.map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun p => 2 * Real.exp (Real.log Θ / 64 + 1) * Real.exp (U.v p.t - J)) p := fun p => le_Sm₀ (fun x _ => by positivity) p
  have hf1 : ∀ p, δ / 2 ≤ f p := fun p => by
    rw [hf]; exact cap_ge hCF0 (by linarith) (by linarith [hS p]) (by linarith)
  have hf2 : ∀ p, f p ≤ CF := fun p => by rw [hf]; exact (cap_le hCF0 (hδ0.le.trans (hS p))).1
  have hund : ∀ z ∈ D, ‖(z : Mink d).x‖ ≤ J ^ 4 → WPar.Und U.toReg f J (z : Mink d) := fun z hz hzx _ => by
    have h1 : Real.exp (U.v (z : Mink d).t - J) ≤ f z := by
      rcases le_or_gt (J - Lδ) (U.v (z : Mink d).t) with h | h
      · have hzn : z ∈ Dn := by rw [hDn]; exact Finset.mem_filter.2 ⟨hz, hzx, h⟩
        rw [hf]
        refine start_und (hhp n) hn1 hδ0 hCF0 hF₂ (fun x hx => ?_) hzn ?_
        · obtain ⟨g1, g2, g3⟩ := hDn' x hx
          have g4 := hVw x g1 g2
          have g5 : U.η₁ ≤ (x : Mink d).t := U.v_strictMono.le_iff_le.1 (by linarith)
          have g6 := hta _ g5 (by linarith)
          refine ⟨g5, hT1.trans g6, ?_⟩
          have g7 := Mon.si_bd g5 (U.le_time_iff.2 (show U.v (x : Mink d).t ≤ J + c₀ + 3 by linarith))
          rw [U.v_time, ← hH] at g7
          have g8 := mul_le_mul_of_nonneg_left (show J + c₀ + 3 - U.v (x : Mink d).t ≤ c₀ + 3 + Lδ by linarith) hH0.le
          rw [ta, hK₀, hΘ]; linarith
        · have g1 := hVw z hz hzx
          have g2 : Real.exp (U.v (z : Mink d).t - J) ≤ Real.exp (C₁ + Real.log 2) := by
            refine Real.exp_le_exp.2 ?_
            have h1 := Nat.lt_floor_add_one ((w - C₁ - v) / Real.log 2)
            rw [← hm, div_lt_iff₀ hl] at h1; linarith
          rw [Real.exp_add, Real.exp_log two_pos] at g2
          rw [hCF]; linarith
      · refine le_trans ?_ (hf1 _)
        rw [← hLe]; exact Real.exp_le_exp.2 (by linarith)
    have hf0 : 0 < f z := by linarith [hf1 z]
    calc Real.exp (U.v (z : Mink d).t) = Real.exp J * Real.exp (U.v (z : Mink d).t - J) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (J + 1 / J) * f z := mul_le_mul (Real.exp_le_exp.2 (by
          have : 0 ≤ 1 / J := by have : 0 < J := by linarith
                                 positivity
          linarith)) h1 (Real.exp_pos _).le (Real.exp_pos _).le
  have hbd : ∀ y, v ≤ y → ∀ p, (y ^ P.p₀)⁻¹ ≤ f p ∧ f p ≤ P.CF := fun y hy p => by
    refine ⟨le_trans ?_ (hf1 p), hPF ▸ hf2 p⟩
    rw [hPp, hδ]
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ hv0.le hy _)).trans ?_
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ two_pos (by linarith)) (by positivity)
  have htm : ∀ z, v ≤ z → z ≤ J + 1 → ∃ s, IsTm U P.C P.e P.c (U.slab (WPar.tz z) P.c₀ (P.κ * z) (BirthM.ro z)) f s := fun z z1 z2 => by
      have hNe := (hy₁ z (hv2.trans z1)).2
      have hz0 := hNe.z0
      have hz30 := hNe.z30
      obtain ⟨s, hs⟩ := Fb_tm (U := U) (K₀ := K₀) (δ := δ) (CF := CF) (F := F₀.map ⟨Subtype.val, Subtype.val_injective⟩)
        (m := fun p => 2 * Real.exp (Real.log Θ / 64 + 1) * Real.exp (U.v p.t - J))
        (Ω := U.slab (WPar.tz z) P.c₀ (P.κ * z) (BirthM.ro z)) hd hδ0 hCF0 (fun x _ => by positivity) he₀1 (zero_lt_one.trans_le hT1) hTe
        (fun p hp => by
          obtain ⟨i1, i2⟩ := slab_after hNe.nz.big (z := p) hp
          refine ⟨i1.le, hta _ i1.le ?_⟩
          have i3 := U.le_time_iff.1 i2.le
          have i4 : 1 / z ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
          have i5 : (z ^ 5)⁻¹ ≤ 1 / 2 := by
            rw [one_div]; refine inv_anti₀ two_pos ?_
            calc (2 : ℝ) ≤ z ^ 1 := by linarith
              _ ≤ z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
          rw [hPc, WPar.tz] at i3
          exact i3.trans (by linarith))
      rw [← hf] at hs
      exact ⟨s, hs.mono hPC hPe hPc'.le⟩
  obtain ⟨A', hA'D, hA', hmass⟩ := steps' (U := U.toReg) (f := f) hv300 m (D := D) (by
      rw [← hJ]
      refine ⟨hD, hfar, hund, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      have := Real.one_le_exp (show 0 ≤ 7 / 8 * J by linarith)
      linarith)
    (fun y g1 g2 D' hD' => hω1 y (hv1.trans g1) f (hbd y g1) (fun z z1 z2 => htm z (by linarith) (by rw [← hJ] at g2; linarith)) D' hD'.under hD'.far)
    (fun y g1 g2 z hz => (und_le (c₀ := c₀) (by linarith) (by linarith) (by linarith [(hy₁ y (hv2.trans g1)).1.2.1, U.one_le_v])
      (fun p => (hf2 p).trans hCFc) hz).trans (hy₁ y (hv2.trans g1)).1.2.2.2) B
  have n2 := (LowB.exp_num hv300).2
  have hc := (abs_le.1 hA'.card).1
  refine ⟨A', hA'D, hA'.lower, by linarith [Real.exp_pos v], hmass.trans (add_le_add le_rfl ?_), hA'.far, fun z hz hzx => ?_⟩
  · have h3 : 3 ≤ Real.exp (v / 4) := by linarith [Real.add_one_le_exp (v / 4)]
    rw [show -(v / 4) = -(v / 2) + v / 4 by ring, Real.exp_add]
    nlinarith [Real.exp_pos (-(v / 2))]
  · obtain ⟨⟨q1, q2, q3, -⟩, -⟩ := hy₁ v hv2
    have g1 := hA'.under z hz hzx
    rcases lt_or_ge (U.v (z : Mink d).t) (U.v U.η₁) with h | h
    · linarith
    have g2 := und_le (c₀ := c₀) (by linarith) (by linarith) (by linarith [U.one_le_v]) (fun p => (hf2 p).trans hCFc) g1
    have g3 : U.η₁ ≤ (z : Mink d).t := U.v_strictMono.le_iff_le.1 h
    have g4 := Mon.si_mono g3 (U.le_time_iff.2 g2)
    have g5 : Θ' + U.si (U.time (v + 1 + c₀)) ≤ U.si (U.time J) := hs₀ J (by linarith)
    have g6 : U.si (U.time J) ≤ U.si (U.time (J + c₀ + 3)) := Mon.si_mono
      (U.le_time_iff.2 (by linarith)) (U.time_strictMono.monotone (by linarith))
    have g7 := Fb_low (U := U) (K₀ := K₀) (Θ := Θ) hδ0 hCF0 hsum hΘ'0 hΘ'2 g3 (by rw [ta, hK₀]; linarith)
    rw [← hf] at g7
    exact low_end (by linarith) q1 (by rw [← hδ]; linarith) (g1 h)

/-- **No faithful list**, in conformal coordinates, when `ℓ` does not tend to zero. -/
theorem monNoBirth_of_frequently (d : ℕ) (hd : 1 ≤ d) : ∃ ξ : ℝ, 0 < ξ ∧ ∀ U : Mon d ξ, U.tail U.η₁ = ∞ →
    (∃ G, ∃ᶠ η in atTop, U.g η ≤ G) → NoBirthAt.{u} U.toReg := by
  obtain ⟨ξ, h0, h⟩ := lowAt.{u} d hd
  exact ⟨ξ, h0, fun U h1 h2 => RDep.noBirthOfLowAt (h U h1 h2)⟩

end NDesc

end UniverseBirth
