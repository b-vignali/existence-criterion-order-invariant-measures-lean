/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthFull3
public import UniverseBirth.NoPeaks.NoBirthDown

/-!
# The size of the walls
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Fu

open JMix Sel Hx

variable {d : ℕ} {ξ : ℝ}

lemma rd (r : ℝ) : ∃ j : ℤ, |(j : ℝ)| ≤ |r| ∧ |r - j| ≤ 1 := by
  rcases le_total 0 r with h | h
  · refine ⟨⌊r⌋, ?_, ?_⟩
    · rw [abs_of_nonneg h, abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.2 h)]; exact Int.floor_le r
    · rw [abs_le]; constructor <;> linarith [Int.floor_le r, Int.lt_floor_add_one r]
  · refine ⟨⌈r⌉, ?_, ?_⟩
    · have : ((⌈r⌉ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.2 (by simpa using h)
      rw [abs_of_nonpos h, abs_of_nonpos this]; linarith [Int.le_ceil r]
    · rw [abs_le]; constructor <;> linarith [Int.le_ceil r, Int.ceil_lt_add_one r]

/-- A finite set of directions. -/
lemma grid (d : ℕ) {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 0 < m) : ∃ Gr : Finset (EuclideanSpace ℝ (Fin d)), (∀ u ∈ Gr, ‖u‖ ≤ b) ∧
    (Gr.card : ℝ) ≤ (2 * m + 1) ^ d ∧ ∀ x : EuclideanSpace ℝ (Fin d), ∃ u ∈ Gr, b * ‖x‖ - b * d / m * ‖x‖ ≤ ⟪u, x⟫ := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let φ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun j => WithLp.toLp 2 fun i => b / m * (j i : ℝ)
  refine ⟨((Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m).image φ).filter fun u => ‖u‖ ≤ b, fun u hu => (Finset.mem_filter.1 hu).2, ?_, fun x => ?_⟩
  · have h1 := (Finset.card_filter_le ((Fintype.piFinset fun _ : Fin d => Finset.Icc (-(m : ℤ)) m).image φ) fun u => ‖u‖ ≤ b).trans Finset.card_image_le
    rw [Fintype.card_piFinset] at h1
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    rw [show ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 by omega] at h1
    exact_mod_cast h1
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨0, ?_, ?_⟩, by simpa using hb.le⟩, by simp⟩
    · simp [Fintype.mem_piFinset]
    · ext i; simp [φ]
  have hx0 := norm_pos_iff.2 hx
  have hxi : ∀ i, |x i| ≤ ‖x‖ := fun i => by simpa using PiLp.norm_apply_le x i
  choose j hj1 hj2 using fun i => rd (m * (x i / ‖x‖))
  have k1 : ∀ i, |(j i : ℝ)| ≤ m := fun i => by
    refine (hj1 i).trans ?_
    rw [abs_mul, abs_of_pos hm', abs_div, abs_of_pos hx0]
    exact mul_le_of_le_one_right hm'.le ((div_le_one hx0).2 (hxi i))
  have k2 : ‖φ j‖ ≤ b := by
    refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero hb.le ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, (φ j i) ^ 2 ≤ ∑ i, (b / ‖x‖) ^ 2 * (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
          change (b / m * (j i : ℝ)) ^ 2 ≤ _
          rw [← mul_pow]
          refine sq_le_sq.2 ?_
          rw [abs_mul, abs_of_pos (by positivity : 0 < b / m)]
          refine (mul_le_mul_of_nonneg_left (hj1 i) (by positivity)).trans (le_of_eq ?_)
          rw [abs_mul, abs_of_pos hm', abs_div, abs_mul, abs_div, abs_of_pos hx0, abs_of_pos hb]; field_simp
      _ = (b / ‖x‖) ^ 2 * ‖x‖ ^ 2 := by rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
      _ = b ^ 2 := by field_simp
  refine ⟨φ j, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, ?_, rfl⟩, k2⟩, ?_⟩
  · rw [Fintype.mem_piFinset]; intro i
    have := abs_le.1 (k1 i)
    rw [Finset.mem_Icc]; constructor
    · have := this.1; exact_mod_cast this
    · have := this.2; exact_mod_cast this
  · rw [PiLp.inner_apply]
    have h1 : ∀ i, b / ‖x‖ * (x i) ^ 2 - b / m * ‖x‖ ≤ ⟪φ j i, x i⟫ := fun i => by
      have e : ⟪φ j i, x i⟫ = b / m * (j i : ℝ) * x i := by simp [φ, mul_comm]
      rw [e]
      have h2 : (m * (x i / ‖x‖) - j i) * x i ≤ 1 * ‖x‖ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul (hj2 i) (hxi i) (abs_nonneg _) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ b / m by positivity)
      have e2 : b / m * ((m * (x i / ‖x‖) - j i) * x i) = b / ‖x‖ * (x i) ^ 2 - b / m * (j i : ℝ) * x i := by field_simp
      linarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => h1 i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

lemma v_low (U : Mon d ξ) {s t : ℝ} (h : s ≤ t) : t - s ≤ (U.v t - U.v s) * U.g₀⁻¹ := by
  have h1 := U.v_sub_ge h
  have hg := U.g₀_pos
  rw [← div_eq_mul_inv, le_div_iff₀ hg]; linarith

set_option maxHeartbeats 2000000 in
/-- **The walls**: large near the side of the region, very small well inside. -/
theorem walls_ex (U : Mon d ξ) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hξ : 2000 * ξ ≤ κ) {L E C₁ K₀ Cp : ℝ} (P : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ T lam : ℝ, z ≤ T → T ≤ 51 / 50 * z + 1 → κ * z ≤ lam → lam ≤ 51 / 50 * (κ * z) → BigLam U T 0 lam (BirthM.ro z) →
      ∀ {N : ℝ} {k₀ n : ℕ}, Ctx U L E k₀ N n → (k₀ : ℝ) + 1 ≤ z / 5 → T + 1 ≤ N + 2 → ∀ δ : ℝ, (z ^ P)⁻¹ ≤ δ →
      ∃ (Xx b Ew s₀ : ℝ) (Gr : Finset (EuclideanSpace ℝ (Fin d))), Wk U L E N n C₁ K₀ Cp δ T lam (BirthM.ro z) Xx b Ew s₀ Gr ∧
        (∀ p : Mink d, p ∈ U.slab T 0 lam (BirthM.ro z) → ‖p.x‖ ≤ (z - 1 / 2) ^ 4 → wa Ew s₀ Gr (TT U (KN U L N) p.t, p.x) ≤ (z ^ P)⁻¹) ∧
        (∀ p : Mink d, p ∈ U.slab T 0 lam (BirthM.ro z) → wa Ew s₀ Gr (TT U (KN U L N) p.t, p.x) ≤ Real.exp (2 * (κ * z))) ∧
        ∀ p : Mink d, p ∈ U.slab T 0 lam (BirthM.ro z) → BirthM.ro z - 2 ≤ ‖p.x‖ → 32 * Real.exp (lam + κ * z / 100 + 1) ≤ wa Ew s₀ Gr (TT U (KN U L N) p.t, p.x) := by
  have hg0 := U.g₀_pos
  have k8 : 0 < κ / 800 := by positivity
  have hlin : ∀ c : ℝ, 0 < c → Tendsto (fun z : ℝ => Real.exp (c * z)) atTop atTop := fun c hc =>
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)
  obtain ⟨A, hA⟩ : ∃ A, A = 32 * Real.exp (3 + d) * 4 ^ d := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  filter_upwards [eventually_ge_atTop (100 : ℝ), (hlin _ k8).eventually_ge_atTop 2, (hlin _ k8).eventually_ge_atTop (11 * Cp),
    (hlin _ k8).eventually_ge_atTop K₀, (hlin _ k8).eventually_ge_atTop (Real.exp (16 * C₁ * (E + 2))),
    (hlin (κ / 10000) (by positivity)).eventually_ge_atTop 4, eventually_exp_big 3 (show 0 < κ / 4 by positivity),
    eventually_exp_big (P + 1) (show 0 < κ / 16 by positivity), eventually_ge_atTop (2 * U.g₀⁻¹),
    eventually_exp_big (5 * d + P + 1) (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop A,
    eventually_exp_big (5 * d + 1) (show 0 < κ / 2 by positivity), eventually_ge_atTop (32 * Real.exp (3 + d + U.g₀⁻¹) * 4 ^ d)]
    with z z100 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  intro T lam hT1 hT2 hl1 hl2 hB N k₀ n X hk₀ hTN δ hδ
  have z0 : 0 < z := by linarith
  have hκz : κ * z ≤ z / 2 := by nlinarith
  have hl0 : 0 < lam := lt_of_lt_of_le (by positivity) hl1
  have hsl : ∀ p ∈ U.slab T 0 lam (BirthM.ro z), (k₀ : ℝ) + 1 ≤ U.v p.t ∧ U.v p.t ≤ T + 1 := fun p hp => by
    have h1 := U.v_strictMono hp.1.1
    rw [show U.v (U.start T lam) = T - 3 / 2 * lam from U.v_time _] at h1
    have h2 : U.v p.t < T + 0 + 1 := hp.2
    constructor <;> linarith
  have hv0 : ∀ p ∈ U.slab T 0 lam (BirthM.ro z), 0 < U.v p.t ∧ U.v p.t ≤ 11 / 10 * z := fun p hp => by
    have := hsl p hp; have h2 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
    constructor <;> linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈z ^ 5⌉₊ := ⟨_, rfl⟩
  have m1 : z ^ 5 ≤ m := by rw [hm]; exact Nat.le_ceil _
  have m2 : (m : ℝ) ≤ z ^ 5 + 1 := by rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have z5 : 1 ≤ z ^ 5 := one_le_pow₀ (by linarith)
  have m0 : (0 : ℝ) < m := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = 1 / (2 * z) := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  have b1 : b ≤ 1 := by rw [hb, div_le_one (by positivity)]; linarith
  have bz : b * z = 1 / 2 := by rw [hb]; field_simp
  obtain ⟨Gr, G1, G2, G3⟩ := grid d b0 (show 0 < m by exact_mod_cast m0)
  obtain ⟨R, hR⟩ : ∃ R, R = BirthM.ro z := ⟨_, rfl⟩
  rw [← hR] at hB hsl hv0 ⊢
  have eR : R = z ^ 4 - z ^ 2 := by rw [hR]; rfl
  have hx5 : ∀ p : Mink d, p ∈ U.slab T 0 lam R → ‖p.x‖ ≤ z ^ 5 := fun p hp => by
    have h1 : ‖p.x‖ < R + (p.t - U.start T lam) := hp.1.2
    have h2 := v_low U hp.1.1.le
    rw [show U.v (U.start T lam) = T - 3 / 2 * lam from U.v_time _] at h2
    have h3 := (hsl p hp).2
    have h4 : (U.v p.t - (T - 3 / 2 * lam)) * U.g₀⁻¹ ≤ z * (z / 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) z0.le
    have h5 : z ^ 4 ≤ z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hxR : ∀ p : Mink d, p ∈ U.slab T 0 lam R → b * ‖p.x‖ ≤ b * R + U.g₀⁻¹ := fun p hp => by
    have h1 : ‖p.x‖ < R + (p.t - U.start T lam) := hp.1.2
    have h2 := v_low U hp.1.1.le
    rw [show U.v (U.start T lam) = T - 3 / 2 * lam from U.v_time _] at h2
    have h3 := (hsl p hp).2
    have h4 : (U.v p.t - (T - 3 / 2 * lam)) * U.g₀⁻¹ ≤ (2 * z) * U.g₀⁻¹ := by gcongr; linarith
    have h5 := mul_le_mul_of_nonneg_left (show ‖p.x‖ ≤ R + (2 * z) * U.g₀⁻¹ by linarith) b0.le
    have e : b * (R + (2 * z) * U.g₀⁻¹) = b * R + 2 * (b * z) * U.g₀⁻¹ := by ring
    rw [e, bz] at h5; linarith
  have hG : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ z ^ 5 → ∃ u ∈ Gr, b * ‖x‖ - d ≤ ⟪u, x⟫ := fun x hx => by
    obtain ⟨u, hu, h⟩ := G3 x
    refine ⟨u, hu, le_trans ?_ h⟩
    have : b * d / m * ‖x‖ ≤ d := by
      rw [div_mul_eq_mul_div, div_le_iff₀ m0]
      calc b * d * ‖x‖ ≤ 1 * d * m := by gcongr; exact hx.trans m1
        _ = _ := by ring
    linarith
  obtain ⟨Ew, hEw⟩ : ∃ Ew, Ew = 32 * Real.exp (lam + κ * z / 100 + 1 + d - b * (R - 2)) := ⟨_, rfl⟩
  have Ew0 : 0 < Ew := by rw [hEw]; positivity
  have b2 : b ^ 2 * (3 / 2 * lam + 1) ≤ 1 := by
    have e : b ^ 2 * (4 * z ^ 2) = 1 := by
      calc _ = 4 * (b * z) ^ 2 := by ring
        _ = 1 := by rw [bz]; norm_num
    rw [← e]; gcongr; nlinarith
  have hTT : ∀ p ∈ U.slab T 0 lam R, 0 ≤ TT U (KN U L N) p.t - TT U (KN U L N) (U.time (T + 1)) ∧
      TT U (KN U L N) p.t - TT U (KN U L N) (U.time (T + 1)) ≤ 3 / 2 * lam + 1 := fun p hp => by
    obtain ⟨h1, h2⟩ := hsl p hp
    have h3 : p.t ≤ U.time (T + 1) := U.v_strictMono.le_iff_le.1 (by rw [U.v_time]; exact h2)
    have h4 := X.after (t := p.t) (by linarith)
    refine ⟨by linarith [TT_mono U (KN U L N) h4 h3], ?_⟩
    have h5 := (si_sub (U := U) (A := 1) h3).1 fun r r1 r2 => X.La1 r (by linarith [U.v_strictMono.monotone r1])
    rw [U.v_time] at h5
    have h6 := U.v_strictMono hp.1.1
    rw [show U.v (U.start T lam) = T - 3 / 2 * lam from U.v_time _] at h6
    simp only [TT]; linarith
  have hX : Real.exp (κ / 800 * z) ≤ Real.exp (lam / 800) := Real.exp_le_exp.2 (by linarith)
  have hneg : ∀ {a c : ℝ} {k : ℕ}, z ^ (k + 1) ≤ Real.exp (a * z) → c ≤ z → c * z ^ k ≤ Real.exp (a * z) := fun {a c k} h1 h2 => by
    refine le_trans ?_ h1
    rw [pow_succ, mul_comm]; gcongr
  have hside : ∀ p : Mink d, p ∈ U.slab T 0 lam R → R - 2 ≤ ‖p.x‖ → 32 * Real.exp (lam + κ * z / 100 + 1) ≤ wa Ew (TT U (KN U L N) (U.time (T + 1))) Gr (TT U (KN U L N) p.t, p.x) := fun p hp hx => by
    obtain ⟨u, hu, h⟩ := hG p.x (hx5 p hp)
    have h1 : wl Ew (TT U (KN U L N) (U.time (T + 1))) u (TT U (KN U L N) p.t, p.x) ≤ wa Ew (TT U (KN U L N) (U.time (T + 1))) Gr (TT U (KN U L N) p.t, p.x) :=
      Finset.single_le_sum (f := fun u => wl Ew (TT U (KN U L N) (U.time (T + 1))) u (TT U (KN U L N) p.t, p.x)) (fun u _ => by unfold wl; positivity) hu
    refine le_trans ?_ h1
    rw [wl, hEw, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have h2 := mul_nonneg (sq_nonneg ‖u‖) (hTT p hp).1
    have h3 := mul_le_mul_of_nonneg_left hx b0.le
    change lam + κ * z / 100 + 1 ≤ _ + (⟪u, p.x⟫ + ‖u‖ ^ 2 * (TT U (KN U L N) p.t - TT U (KN U L N) (U.time (T + 1))))
    linarith
  refine ⟨Real.exp (lam / 800), b, Ew, TT U (KN U L N) (U.time (T + 1)), Gr,
    ⟨hB, Ew0, b0.le, G1, fun p hp => ?_, e2.trans hX, e3.trans hX, e4.trans hX, fun p hp => ?_, e5.trans hX, ?_, fun p hp => ?_, le_trans ?_ hδ, fun p hp hx => ?_⟩, fun p hp hx => ?_, fun p hp => ?_, hside⟩
  · obtain ⟨h1, h2⟩ := hsl p hp
    have h3 := (X.rho h1 (h2.trans hTN)).2
    have h4 := hv0 p hp
    have h5 : b ^ 2 * 2 ≤ (U.v p.t ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by have := h4.1; positivity)]
      calc b ^ 2 * 2 * U.v p.t ^ 2 ≤ b ^ 2 * 2 * (11 / 10 * z) ^ 2 := by have := h4.1; gcongr; exact h4.2
        _ = 2 * (11 / 10) ^ 2 * (b * z) ^ 2 := by ring
        _ ≤ 1 := by rw [bz]; norm_num
    linarith
  · have h1 := U.g_le p.t (X.after (by linarith [(hsl p hp).1]))
    have h2 : U.g p.t ^ 2 ≤ Real.exp (11 / 10000 * κ * z) := by
      calc _ ≤ Real.exp (ξ * U.v p.t) ^ 2 := pow_le_pow_left₀ (U.g_pos _).le h1 2
        _ = Real.exp (2 * (ξ * U.v p.t)) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ _ := Real.exp_le_exp.2 (by
          have h4 := hv0 p hp
          have h5 : ξ * U.v p.t ≤ κ / 2000 * (11 / 10 * z) := mul_le_mul (by linarith) h4.2 h4.1.le (by positivity)
          linarith)
    have h3 : 1 ≤ Real.exp (11 / 10000 * κ * z) := Real.one_le_exp (by positivity)
    calc 3 * U.g p.t ^ 2 + 1 ≤ 4 * Real.exp (11 / 10000 * κ * z) := by linarith
      _ ≤ Real.exp (κ / 10000 * z) * Real.exp (11 / 10000 * κ * z) := by gcongr
      _ = Real.exp (12 / 10000 * κ * z) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (κ / 800 * z) := Real.exp_le_exp.2 (by have : 0 < κ * z := by positivity
                                                          linarith)
      _ ≤ _ := hX
  · rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  · have h4 := hv0 p hp
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    calc U.v p.t ^ 2 ≤ (11 / 10 * z) ^ 2 := pow_le_pow_left₀ h4.1.le h4.2 2
      _ = 121 / 100 * z ^ 2 := by ring
      _ ≤ Real.exp (κ / 4 * z) := hneg e7 (by linarith)
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc 2 * z ^ P ≤ Real.exp (κ / 16 * z) := hneg e8 (by linarith)
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [mul_pos hκ0 z0])) (by norm_num)).trans (hside p hp hx)
  · have h1 : ∀ u ∈ Gr, wl Ew (TT U (KN U L N) (U.time (T + 1))) u (TT U (KN U L N) p.t, p.x) ≤ 32 * Real.exp (3 + d) * Real.exp (-z) := fun u hu => by
      rw [wl, hEw, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      have h2 : ‖u‖ ^ 2 * (TT U (KN U L N) p.t - TT U (KN U L N) (U.time (T + 1))) ≤ b ^ 2 * (3 / 2 * lam + 1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (G1 u hu) 2) (hTT p hp).2 (hTT p hp).1 (by positivity)
      have h3 : ⟪u, p.x⟫ ≤ b * (z - 1 / 2) ^ 4 := (real_inner_le_norm _ _).trans (mul_le_mul (G1 u hu) hx (norm_nonneg _) b0.le)
      have h4 : z ^ 3 ≤ R - 2 - (z - 1 / 2) ^ 4 := by
        rw [eR]
        have e : z ^ 4 - z ^ 2 - 2 - (z - 1 / 2) ^ 4 = 2 * (z * z ^ 2) - 5 / 2 * z ^ 2 + 1 / 2 * z - 33 / 16 := by ring
        rw [e]; nlinarith [mul_le_mul_of_nonneg_right z100 (sq_nonneg z)]
      have h5 := mul_le_mul_of_nonneg_left h4 b0.le
      have h6 : b * z ^ 3 = z ^ 2 / 2 := by
        calc _ = (b * z) * z ^ 2 := by ring
          _ = _ := by rw [bz]; ring
      change _ + (⟪u, p.x⟫ + ‖u‖ ^ 2 * (TT U (KN U L N) p.t - TT U (KN U L N) (U.time (T + 1)))) ≤ _
      nlinarith
    calc wa Ew (TT U (KN U L N) (U.time (T + 1))) Gr (TT U (KN U L N) p.t, p.x) ≤ Gr.card • (32 * Real.exp (3 + d) * Real.exp (-z)) := Finset.sum_le_card_nsmul _ _ _ h1
      _ ≤ (4 * z ^ 5) ^ d * (32 * Real.exp (3 + d) * Real.exp (-z)) := by
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (G2.trans (pow_le_pow_left₀ (by positivity) ?_ d)) (by positivity)
        have : 100 * z ^ 4 ≤ z ^ 5 := by rw [pow_succ' z 4]; gcongr
        have : 1 ≤ z ^ 4 := one_le_pow₀ (by linarith)
        linarith
      _ = (A * z ^ (5 * d + P)) * (Real.exp (1 * z))⁻¹ * (z ^ P)⁻¹ := by
        rw [hA, one_mul, ← Real.exp_neg, mul_pow, ← pow_mul, pow_add]; field_simp
      _ ≤ 1 * (z ^ P)⁻¹ := by
        gcongr
        rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
        exact hneg e10 e11
      _ = _ := one_mul _
  · have h1 : ∀ u ∈ Gr, wl Ew (TT U (KN U L N) (U.time (T + 1))) u (TT U (KN U L N) p.t, p.x) ≤ 32 * Real.exp (3 + d + U.g₀⁻¹) * Real.exp (3 / 2 * (κ * z)) := fun u hu => by
      rw [wl, hEw, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      have h2 : ‖u‖ ^ 2 * (TT U (KN U L N) p.t - TT U (KN U L N) (U.time (T + 1))) ≤ b ^ 2 * (3 / 2 * lam + 1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (G1 u hu) 2) (hTT p hp).2 (hTT p hp).1 (by positivity)
      have h3 : ⟪u, p.x⟫ ≤ b * ‖p.x‖ := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (G1 u hu) (norm_nonneg _))
      have h4 := hxR p hp
      change _ + (⟪u, p.x⟫ + ‖u‖ ^ 2 * (TT U (KN U L N) p.t - TT U (KN U L N) (U.time (T + 1)))) ≤ _
      have : 0 < κ * z := by positivity
      have e : b * (R - 2) = b * R - b * 2 := by ring
      have b3 : b * 2 ≤ 1 / 2 := by rw [← bz]; gcongr; linarith
      rw [e]; linarith
    calc wa Ew (TT U (KN U L N) (U.time (T + 1))) Gr (TT U (KN U L N) p.t, p.x) ≤ Gr.card • (32 * Real.exp (3 + d + U.g₀⁻¹) * Real.exp (3 / 2 * (κ * z))) := Finset.sum_le_card_nsmul _ _ _ h1
      _ ≤ (4 * z ^ 5) ^ d * (32 * Real.exp (3 + d + U.g₀⁻¹) * Real.exp (3 / 2 * (κ * z))) := by
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (G2.trans (pow_le_pow_left₀ (by positivity) ?_ d)) (by positivity)
        have : 100 * z ^ 4 ≤ z ^ 5 := by rw [pow_succ' z 4]; gcongr
        have : 1 ≤ z ^ 4 := one_le_pow₀ (by linarith)
        linarith
      _ = (32 * Real.exp (3 + d + U.g₀⁻¹) * 4 ^ d * z ^ (5 * d)) * Real.exp (3 / 2 * (κ * z)) := by
        rw [mul_pow, ← pow_mul]; ring
      _ ≤ Real.exp (κ / 2 * z) * Real.exp (3 / 2 * (κ * z)) := by gcongr; exact hneg e12 e13
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end UniverseBirth.Fu
