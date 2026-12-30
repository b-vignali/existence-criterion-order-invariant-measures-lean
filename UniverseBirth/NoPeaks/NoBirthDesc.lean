/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthProf
public import UniverseBirth.NoPeaks.BarStep

/-!
# The descents under the heat barrier
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

universe u

namespace UniverseBirth.Fu

open JMix Sel Hx WPar Dn

variable {d : ℕ} {ξ : ℝ}

/-- The constants of `bar_ex`. -/
structure Cst (d : ℕ) (K₀ C₀ Cg Cp : ℝ) : Prop where
  K1 : 1 ≤ K₀
  KC : K₀ ≤ C₀
  Cg1 : 1 ≤ Cg
  Cp1 : 1 ≤ Cp
  bar : ∀ {ξ : ℝ} {U : Mon d ξ} {L E N : ℝ} {k₀ n I : ℕ}
    (_ : 0 < E) (_ : √(110 / L) * ll E ^ 2 ≤ 1) (_ : 40 * (110 / L) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2) (_ : 40 * (1 / (k₀ : ℝ)) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2)
    (_ : Ctx U L E k₀ N n) {δ : ℝ} {Q : Finset (Mink d)} {m : Mink d → ℝ} (_ : 0 < δ) (_ : ∀ q ∈ Q, 0 < m q) (_ : 3 ≤ I)
    (_ : ∑ q ∈ Q, m q * Jt.fl d (ww U L E N n) (ss U L N) n I ≤ δ),
    (∀ t x, (k₀ : ℝ) + 1 ≤ U.v t → U.v t ≤ N + 2 →
      Th U (16 * C₀ * 10 ^ 17) (ee U L N) n N t * hb U L E N n I δ Q m (TT U (KN U L N) t, x) / 2 ≤ Ph U L E N n (16 * C₀ * 10 ^ 17) K₀ (hb U L E N n I δ Q m) (t, x) ∧
      Ph U L E N n (16 * C₀ * 10 ^ 17) K₀ (hb U L E N n I δ Q m) (t, x) ≤
        2 * (Th U (16 * C₀ * 10 ^ 17) (ee U L N) n N t * hb U L E N n I δ Q m (TT U (KN U L N) t, x))) ∧
    ∀ {T lam ρ Xx b Ew s₀ : ℝ} {Gr : Finset (EuclideanSpace ℝ (Fin d))}, (k₀ : ℝ) + 1 ≤ T - 3 / 2 * lam → T + 1 ≤ N + 2 →
      Wk U L E N n (16 * C₀ * 10 ^ 17) K₀ Cp δ T lam ρ Xx b Ew s₀ Gr →
      ∃ S : Bar U.toReg T 0 lam ρ, (∀ z : Mink d, S.M z = Ph U L E N n (16 * C₀ * 10 ^ 17) K₀ (fun p => hb U L E N n I δ Q m p + wa Ew s₀ Gr p) z) ∧
        ∀ z : Mink d, z ∈ U.slab T 0 lam ρ →
          Ph U L E N n (16 * C₀ * 10 ^ 17) K₀ (hb U L E N n I δ Q m) z ≤ S.M z ∧
          S.M z ≤ Ph U L E N n (16 * C₀ * 10 ^ 17) K₀ (hb U L E N n I δ Q m) z +
            (2 + 3 * Cg ^ 2) * (Th U (16 * C₀ * 10 ^ 17) (ee U L N) n N z.t * wa Ew s₀ Gr (TT U (KN U L N) z.t, z.x)) ∧
          wa Ew s₀ Gr (TT U (KN U L N) z.t, z.x) / 2 ≤ S.M z ∧
          ∃ D : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ, HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => S.M z) D z ∧ ‖D‖ ≤ U.g z.t * S.M z

theorem exists_cst (d : ℕ) : ∃ K₀ C₀ Cg Cp : ℝ, Cst d K₀ C₀ Cg Cp := by
  obtain ⟨K₀, C₀, Cg, Cp, h1, h2, -, h4, h5, h6⟩ := bar_ex d
  exact ⟨K₀, C₀, Cg, Cp, h1, h2, h4, h5, h6⟩

/-- The bound of `Θ`. -/
noncomputable def La' (C₀ E : ℝ) : ℝ := Real.exp (16 * (16 * C₀ * 10 ^ 17) * (E + 2))

/-- The data of a level. -/
structure Cf (U : Mon d ξ) (C₀ κ L E N : ℝ) (k₀ n I : ℕ) (δ : ℝ) (Q : Finset (Mink d)) (m : Mink d → ℝ) (v : ℝ) (P : ℕ) : Prop where
  X : Ctx U L E k₀ N n
  E0 : 0 < E
  c1 : √(110 / L) * ll E ^ 2 ≤ 1
  c2 : 40 * (110 / L) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2
  c3 : 40 * (1 / (k₀ : ℝ)) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2
  δ0 : 0 < δ
  δ1 : 2 * (v ^ P)⁻¹ ≤ δ
  m0 : ∀ q ∈ Q, 0 < m q
  I3 : 3 ≤ I
  fl : ∑ q ∈ Q, m q * Jt.fl d (ww U L E N n) (ss U L N) n I ≤ δ
  sup : ∀ t, v ≤ U.v t → U.v t ≤ N + 2 → δ + 4 * (∑ q ∈ Q, m q) * TT U (KN U L N) t ^ (-(d : ℝ) / 2) ≤ Real.exp (κ * U.v t / 1000) / (2 * La' C₀ E)

open Classical in
/-- The common barrier. -/
noncomputable def Fq (U : Mon d ξ) (C₀ K₀ L E N : ℝ) (k₀ n I : ℕ) (δ : ℝ) (Q : Finset (Mink d)) (m : Mink d → ℝ) (p : Mink d) : ℝ :=
  if (k₀ : ℝ) + 1 ≤ U.v p.t ∧ U.v p.t ≤ N + 2 then Ph U L E N n (16 * C₀ * 10 ^ 17) K₀ (hb U L E N n I δ Q m) p else 1

variable {K₀ C₀ Cg Cp : ℝ} (hc : Cst d K₀ C₀ Cg Cp) {U : Mon d ξ} {κ L E N : ℝ} {k₀ n I : ℕ} {δ : ℝ} {Q : Finset (Mink d)} {m : Mink d → ℝ} {v : ℝ} {P : ℕ}
  (h : Cf U C₀ κ L E N k₀ n I δ Q m v P)
include hc h

lemma Cf.nu {t : ℝ} (h1 : (k₀ : ℝ) + 1 ≤ U.v t) (h2 : U.v t ≤ N + 2) : Nu U L E N n C₀ (16 * C₀ * 10 ^ 17) t :=
  nums (hc.K1.trans hc.KC) h.E0 h.c1 h.c2 h.c3 h.X h1 h2

lemma Cf.F_ge (hv : 1 ≤ v) {y : ℝ} (hy : v ≤ y) (p : Mink d) : (y ^ P)⁻¹ ≤ Fq U C₀ K₀ L E N k₀ n I δ Q m p := by
  have h0 : (y ^ P)⁻¹ ≤ (v ^ P)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hy P)
  unfold Fq
  split_ifs with hp
  · have h1 := ((hc.bar h.E0 h.c1 h.c2 h.c3 h.X h.δ0 h.m0 h.I3 h.fl).1 p.t p.x hp.1 hp.2).1
    have h2 := hb_ge h.E0 h.X δ h.m0 (I := I) (p := (TT U (KN U L N) p.t, p.x)) (h.nu hc hp.1 hp.2).T0
    have h3 := (h.nu hc hp.1 hp.2).Θ1
    have h4 := mul_le_mul h3 h2 h.δ0.le (by linarith)
    have h5 := h.δ1
    refine le_trans ?_ h1
    rw [one_mul] at h4
    generalize Th U (16 * C₀ * 10 ^ 17) (ee U L N) n N p.t * hb U L E N n I δ Q m (TT U (KN U L N) p.t, p.x) = w at h4 ⊢
    generalize (v ^ P)⁻¹ = a at *
    linarith
  · exact h0.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hv))

lemma Cf.F_le (hκ : 0 ≤ κ) (hv : 0 ≤ v) (hvk : (k₀ : ℝ) + 1 ≤ v) (hvN : v ≤ N + 2) (p : Mink d) : Fq U C₀ K₀ L E N k₀ n I δ Q m p ≤ Real.exp (κ * max (U.v p.t) v / 1000) := by
  unfold Fq
  split_ifs with hp
  · have h1 := ((hc.bar h.E0 h.c1 h.c2 h.c3 h.X h.δ0 h.m0 h.I3 h.fl).1 p.t p.x hp.1 hp.2).2
    have h0 := h.nu hc hp.1 hp.2
    have h2 := hb_le h.E0 h.X (I := I) δ h.m0 h0.T0 p.x
    have h4 : 0 ≤ hb U L E N n I δ Q m (TT U (KN U L N) p.t, p.x) := h.δ0.le.trans (hb_ge h.E0 h.X δ h.m0 (I := I) (p := (TT U (KN U L N) p.t, p.x)) h0.T0)
    have hS : 0 ≤ ∑ q ∈ Q, m q := Finset.sum_nonneg fun q hq => (h.m0 q hq).le
    have hd : -(d : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      linarith
    obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t, U.v t = max (U.v p.t) v ∧ 0 < TT U (KN U L N) t ∧ TT U (KN U L N) t ≤ TT U (KN U L N) p.t := by
      refine ⟨U.time (max (U.v p.t) v), U.v_time _, ?_, ?_⟩
      · exact (h.nu hc (by rw [U.v_time]; exact hvk.trans (le_max_right _ _)) (by rw [U.v_time]; exact max_le hp.2 hvN)).T0
      · exact TT_mono U _ h0.ht (U.v_strictMono.le_iff_le.1 (by rw [U.v_time]; exact le_max_left _ _))
    have h5 := h.sup t (by rw [ht1]; exact le_max_right _ _) (by rw [ht1]; exact max_le hp.2 hvN)
    have h6 := Real.rpow_le_rpow_of_nonpos ht2 ht3 hd
    have hL : 0 < La' C₀ E := Real.exp_pos _
    rw [ht1, le_div_iff₀ (by positivity)] at h5
    refine h1.trans (le_trans ?_ h5)
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 4 * ∑ q ∈ Q, m q by positivity)
    have h8 := mul_le_mul h0.ΘΛ (h2.trans (add_le_add le_rfl h7)) h4 hL.le
    change _ ≤ La' C₀ E * _ at h8
    linarith
  · exact Real.one_le_exp (by have := le_max_right (U.v p.t) v; have := mul_nonneg hκ (hv.trans this); positivity)

lemma Cf.hup (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hv : 1 ≤ v) (hvk : (k₀ : ℝ) + 1 ≤ v) (hvN : v ≤ N + 2) {y : ℝ} (hy : v ≤ y) (hy2 : 200 ≤ κ * y ^ 2) (q : Mink d)
    (hq : Und U.toReg (Fq U C₀ K₀ L E N k₀ n I δ Q m) y q) : U.v q.t ≤ y + κ * y / 100 := by
  have y0 : 0 < y := by linarith
  have h9 : 0 < κ * y := by positivity
  rcases le_or_gt (U.v U.η₁) (U.v q.t) with h1 | h1
  · have h2 := (hq h1).trans (mul_le_mul_of_nonneg_left (h.F_le hc hκ.le (by linarith) hvk hvN q) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp] at h2
    have h3 : 1 / y ≤ κ * y / 200 := by rw [div_le_iff₀ y0]; linarith
    rcases le_total (U.v q.t) y with h4 | h4
    · linarith
    · rw [max_eq_left (hy.trans h4)] at h2
      by_contra h5
      push Not at h5
      have h6 := mul_lt_mul_of_pos_left h5 (show 0 < 1 - κ / 1000 by linarith)
      have : κ * (κ * y) ≤ 1 / 2 * (κ * y) := by gcongr
      linarith
  · have := h.X.kη
    linarith

omit h in
set_option maxHeartbeats 1000000 in
/-- **The barrier at each level** of the descent. -/
theorem hz_ex (U : Mon d ξ) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hξ0 : 0 < ξ) (hξ : 2000 * ξ ≤ κ) {a : ℕ} (hκa : 256 * (a + 1) * κ ≤ 1) {L E : ℝ} (P k₀ : ℕ) :
    ∀ᶠ v : ℝ in atTop, ∀ {N : ℝ} {n I : ℕ} {δ : ℝ} {Q : Finset (Mink d)} {m : Mink d → ℝ}, Cf U C₀ κ L E N k₀ n I δ Q m v P →
      ∀ z, v ≤ z → z * (1 + κ / 100) + 1 ≤ N → ∃ M ∈ Hz κ a U z, (∀ p ∈ Sl κ U z, ‖p.x‖ ≤ z ^ 4 → Fq U C₀ K₀ L E N k₀ n I δ Q m p ≤ M p) ∧
        ∀ p ∈ Sl κ U z, ‖p.x‖ ≤ (z - 1 / 2) ^ 4 → M p ≤ Fq U C₀ K₀ L E N k₀ n I δ Q m p + (z ^ 5)⁻¹ / 8 * Fq U C₀ K₀ L E N k₀ n I δ Q m p := by
  have hlin : ∀ c : ℝ, 0 < c → Tendsto (fun z : ℝ => Real.exp (c * z)) atTop atTop := fun c hc =>
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hY : Tendsto (Yz κ) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with z h
    have := mul_nonneg hκ0.le h
    unfold Yz; simp only [id]; linarith
  obtain ⟨B, hB⟩ : ∃ B, B = (2 + 3 * Cg ^ 2) * La' C₀ E := ⟨_, rfl⟩
  have hL : 0 < La' C₀ E := Real.exp_pos _
  have hB0 : 0 < B := by rw [hB]; positivity
  have key : ∀ᶠ z : ℝ in atTop, ∀ {N : ℝ} {n I : ℕ} {δ : ℝ} {Q : Finset (Mink d)} {m : Mink d → ℝ} {v : ℝ}, Cf U C₀ κ L E N k₀ n I δ Q m v P →
      1 ≤ v → (k₀ : ℝ) + 1 ≤ v → v ≤ z → z * (1 + κ / 100) + 1 ≤ N → ∃ M ∈ Hz κ a U z, (∀ p ∈ Sl κ U z, ‖p.x‖ ≤ z ^ 4 → Fq U C₀ K₀ L E N k₀ n I δ Q m p ≤ M p) ∧
        ∀ p ∈ Sl κ U z, ‖p.x‖ ≤ (z - 1 / 2) ^ 4 → M p ≤ Fq U C₀ K₀ L E N k₀ n I δ Q m p + (z ^ 5)⁻¹ / 8 * Fq U C₀ K₀ L E N k₀ n I δ Q m p := by
    filter_upwards [walls_ex U hκ0 hκ1 hξ (L := L) (E := E) (C₁ := 16 * C₀ * 10 ^ 17) (K₀ := K₀) (Cp := Cp) (P + 6),
      hY.eventually (eventually_bigLam hκ0 hκ1 hξ0 (by linarith) U le_rfl), eventually_ge_atTop (300 : ℝ), eventually_ge_atTop (5 * ((k₀ : ℝ) + 1)),
      eventually_ge_atTop (8 * B), eventually_exp_big P (show 0 < κ / 20 by positivity), (hlin κ hκ0).eventually_ge_atTop (1 + B)] with z e1 e2 e3 e4 e5 e6 e7
    intro N n I δ Q m v h hv1 hvk hvz hzN
    have z0 : 0 < z := by linarith
    have hκz : 0 < κ * z := by positivity
    have t1 := tz_bd (by linarith : 30 ≤ z)
    have hκκ : κ * (κ * z) ≤ 1 / 2 * (κ * z) := by gcongr
    have hκz2 : κ * z ≤ 1 / 2 * z := by gcongr
    obtain ⟨T, hT⟩ : ∃ T, T = Tz κ z := ⟨_, rfl⟩
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = κ * Yz κ z := ⟨_, rfl⟩
    have T1 : z ≤ T := by rw [hT, Tz]; linarith
    have T2 : T ≤ z + 1 + κ * z / 100 := by rw [hT, Tz]; linarith
    have l1 : κ * z ≤ lam := by rw [hlam, Yz]; linarith [mul_pos hκ0 hκz]
    have l2 : lam ≤ 51 / 50 * (κ * z) := by rw [hlam, Yz]; linarith
    have hro : 2 ≤ BirthM.ro z ∧ BirthM.ro z ≤ Yz κ z ^ 5 := by
      have z2 : 900 ≤ z ^ 2 := by nlinarith
      have z4 : z ^ 4 = z ^ 2 * z ^ 2 := by ring
      have h1 : z ^ 4 ≤ z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : z ^ 5 ≤ Yz κ z ^ 5 := pow_le_pow_left₀ (by linarith) (by rw [Yz]; linarith) 5
      rw [BirthM.ro]; constructor
      · rw [z4]; nlinarith
      · linarith
    have hbig : BigLam U T 0 lam (BirthM.ro z) := by
      rw [hT, hlam]
      exact (e2 (Tz κ z) (BirthM.ro z) (by rw [Yz, Tz]; linarith) (by rw [Yz, Tz]; linarith) hro.1 hro.2).1
    have hzP : (z ^ P)⁻¹ ≤ (v ^ P)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hvz P)
    have hz6 : (z ^ (P + 6))⁻¹ ≤ (z ^ P)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have vP0 : 0 < (v ^ P)⁻¹ := by positivity
    have hTN : T + 1 ≤ N + 2 := by linarith
    obtain ⟨Xx, b, Ew, s₀, Gr, W, w1, w2, w3⟩ := e1 T lam T1 (by linarith) l1 l2 hbig h.X (by linarith) hTN δ (by linarith [h.δ1])
    have hTl : (k₀ : ℝ) + 1 ≤ T - 3 / 2 * lam := by linarith
    obtain ⟨S, -, hS⟩ := (hc.bar h.E0 h.c1 h.c2 h.c3 h.X h.δ0 h.m0 h.I3 h.fl).2 hTl hTN W
    have eSl : Sl κ U z = U.slab T 0 lam (BirthM.ro z) := by rw [Sl, hT, hlam]
    have hsl : ∀ p ∈ U.slab T 0 lam (BirthM.ro z), (k₀ : ℝ) + 1 ≤ U.v p.t ∧ U.v p.t ≤ N + 2 ∧ U.v p.t ≤ 51 / 50 * z + 2 := fun p hp => by
      have h1 := U.v_strictMono hp.1.1
      rw [show U.v (U.start T lam) = T - 3 / 2 * lam from U.v_time _] at h1
      have h2 : U.v p.t < T + 0 + 1 := hp.2
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    have hFq : ∀ p ∈ U.slab T 0 lam (BirthM.ro z), Fq U C₀ K₀ L E N k₀ n I δ Q m p = Ph U L E N n (16 * C₀ * 10 ^ 17) K₀ (hb U L E N n I δ Q m) p := fun p hp => by
      rw [Fq, if_pos ⟨(hsl p hp).1, (hsl p hp).2.1⟩]
    have hge : ∀ p ∈ U.slab T 0 lam (BirthM.ro z), (z ^ P)⁻¹ ≤ S.M p := fun p hp =>
      (h.F_ge hc hv1 hvz p).trans (by rw [hFq p hp]; exact (hS p hp).1)
    have hle : ∀ p ∈ U.slab T 0 lam (BirthM.ro z), S.M p ≤ Fq U C₀ K₀ L E N k₀ n I δ Q m p + B * wa Ew s₀ Gr (TT U (KN U L N) p.t, p.x) := fun p hp => by
      refine ((hS p hp).2.1).trans ?_
      rw [hFq p hp, hB, mul_assoc (2 + 3 * Cg ^ 2) (La' C₀ E)]
      have h1 := (h.nu hc (hsl p hp).1 (hsl p hp).2.1).ΘΛ
      have h2 := wa_nonneg W.Ew0 Gr (TT U (KN U L N) p.t, p.x) (s₀ := s₀)
      change Th U (16 * C₀ * 10 ^ 17) (ee U L N) n N p.t ≤ La' C₀ E at h1
      gcongr
    have hsz : ∀ p ∈ U.slab T 0 lam (BirthM.ro z), S.M p ≤ Real.exp (3 * (κ * z)) := fun p hp => by
      have h1 := h.F_le hc hκ0.le (by linarith) hvk (by linarith) p
      have h2 : Real.exp (κ * max (U.v p.t) v / 1000) ≤ Real.exp (2 * (κ * z)) := by
        have h3 : max (U.v p.t) v ≤ 2 * z := max_le (by linarith [(hsl p hp).2.2]) (by linarith)
        have h4 := mul_le_mul_of_nonneg_left h3 hκ0.le
        exact Real.exp_le_exp.2 (by linarith)
      have h5 := mul_le_mul_of_nonneg_left (w2 p hp) hB0.le
      calc S.M p ≤ (1 + B) * Real.exp (2 * (κ * z)) := by linarith [hle p hp]
        _ ≤ Real.exp (κ * z) * Real.exp (2 * (κ * z)) := by gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    refine ⟨fun p => S.M p, ⟨?_, ?_⟩, ?_, ?_⟩
    · have h1 : ∀ p ∈ U.slab T 0 lam (BirthM.ro z), Real.exp (-(lam / 16)) ≤ Real.exp (-(κ * z / 100)) * S.M p := fun p hp => by
        have h2 := hge p hp
        have h3 : Real.exp (-(κ / 20 * z)) ≤ (z ^ P)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ (by positivity) e6
        calc _ ≤ Real.exp (-(κ * z / 100)) * Real.exp (-(κ / 20 * z)) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
          _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h2) (Real.exp_pos _).le
      have h2 : ∀ p ∈ U.slab T 0 lam (BirthM.ro z), BirthM.ro z - 2 ≤ ‖p.x‖ → Real.exp (U.v p.t - T) / (Real.exp (-(κ * z / 100)) * S.M p) ≤ Real.exp (-lam) / 16 := fun p hp hx => by
        have h3 := w3 p hp hx
        have h4 := (hS p hp).2.2.1
        have h5 : 16 * Real.exp (lam + κ * z / 100 + 1) ≤ S.M p := by linarith
        have h6 : 16 * Real.exp (lam + 1) ≤ Real.exp (-(κ * z / 100)) * S.M p := by
          calc _ = Real.exp (-(κ * z / 100)) * (16 * Real.exp (lam + κ * z / 100 + 1)) := by
                rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
        have h7 : Real.exp (U.v p.t - T) ≤ Real.exp 1 := Real.exp_le_exp.2 (by have h2 : U.v p.t < T + 0 + 1 := hp.2
                                                                               linarith)
        rw [div_le_iff₀ (by have := Real.exp_pos (lam + 1); linarith)]
        calc _ ≤ Real.exp 1 := h7
          _ = Real.exp (-lam) / 16 * (16 * Real.exp (lam + 1)) := by
            rw [div_mul_eq_mul_div, mul_left_comm, ← Real.exp_add]; rw [show -lam + (lam + 1) = 1 by ring]; ring
          _ ≤ _ := by gcongr
      obtain ⟨S', hS'⟩ := S.scale (Real.exp_pos _) h1 h2
      subst hT hlam
      exact ⟨S', hS'⟩
    · rw [eSl]
      have hJ : Real.exp (4 * (κ * z)) ≤ Real.exp (z / (64 * (a + 1))) := Real.exp_le_exp.2 (by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right hκa z0.le
        linarith)
      refine ⟨fun p hp => ?_, fun p hp q hq => ?_⟩
      · rw [pow_one, Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ (z ^ P)⁻¹).trans (hge p hp))]
        exact (hsz p hp).trans ((Real.exp_le_exp.2 (by linarith)).trans hJ)
      · choose! D hD1 hD2 using fun p (hp : p ∈ U.slab T 0 lam (BirthM.ro z)) => (hS p hp).2.2.2
        refine (slab_lip (f := fun p : ℝ × EuclideanSpace ℝ (Fin d) => S.M p) (f' := D) (B := Real.exp (4 * (κ * z))) hD1 (fun p hp => ?_) hp hq).trans ?_
        · refine (hD2 p hp).trans ?_
          have h1 := U.g_le p.1 (h.X.after (by have := (hsl p hp).1; change (k₀ : ℝ) ≤ U.v (p : Mink d).t; linarith))
          have h3 := (hsl p hp).2.2
          have h2 : ξ * U.v p.1 ≤ κ / 2000 * (2 * z) := by
            refine mul_le_mul (by linarith) (show U.v (p : Mink d).t ≤ _ by linarith) ?_ (by positivity)
            have := (hsl p hp).1; have : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
            change 0 ≤ U.v (p : Mink d).t; linarith
          have h4 : 0 ≤ S.M p := (by positivity : (0 : ℝ) ≤ (z ^ P)⁻¹).trans (hge p hp)
          calc U.g p.1 * S.M p ≤ Real.exp (κ * z) * Real.exp (3 * (κ * z)) :=
                mul_le_mul (h1.trans (Real.exp_le_exp.2 (by linarith))) (hsz p hp) h4 (Real.exp_pos _).le
            _ = _ := by rw [← Real.exp_add]; congr 1; ring
        · rw [pow_one]; gcongr
    · intro p hp _
      rw [eSl] at hp
      rw [hFq p hp]; exact (hS p hp).1
    · intro p hp hx
      rw [eSl] at hp
      refine (hle p hp).trans (add_le_add le_rfl ?_)
      have h1 := w1 p hp hx
      have h2 := h.F_ge hc hv1 hvz p
      calc B * wa Ew s₀ Gr (TT U (KN U L N) p.t, p.x) ≤ (z / 8) * (z ^ (P + 6))⁻¹ := by
            refine mul_le_mul (by linarith) h1 (wa_nonneg W.Ew0 Gr _) (by positivity)
        _ = (z ^ 5)⁻¹ / 8 * (z ^ P)⁻¹ := by rw [pow_add]; field_simp
        _ ≤ _ := by gcongr
  obtain ⟨z₁, hz₁⟩ := eventually_atTop.1 key
  filter_upwards [eventually_ge_atTop z₁, eventually_ge_atTop 1, eventually_ge_atTop ((k₀ : ℝ) + 1)] with v e1 e2 e3
  intro N n I δ Q m h z hz1 hz2
  exact hz₁ z (e1.trans hz1) h e2 e3 hz1 hz2

omit h in
/-- **The descents**, for all the levels between `v` and nearly `N`. -/
theorem desc (U : Mon d ξ) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hξ0 : 0 < ξ) (hξ : 2000 * ξ ≤ κ) {a : ℕ} (hκa : 256 * (a + 1) * κ ≤ 1)
    (ha : ∃ J₀ : ℝ, 2 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ s : Set (Mink d), (∀ z ∈ s, ‖z‖ ≤ J ^ 1) →
      ∀ 𝓗 : Set (Mink d → ℝ), (∀ h ∈ 𝓗, Pb s J 1 h) →
      ∃ 𝓖 : Finset (Mink d → ℝ), (∀ g ∈ 𝓖, g ∈ 𝓗) ∧ (𝓖.card : ℝ) ≤ Real.exp (J ^ a) ∧
      ∀ h ∈ 𝓗, ∃ g ∈ 𝓖, ∀ z ∈ s, |h z - g z| ≤ (J ^ 1)⁻¹)
    (hstep : ∀ᶠ y : ℝ in atTop, ∀ T ρ : ℝ, y ≤ T → T ≤ y + 1 → 2 ≤ ρ → ρ ≤ y ^ 5 →
      ∀ (S : Bar U.toReg T 0 (κ * y) ρ) (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω)
      [IsProbabilityMeasure Pr] (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
      Pr.real {ω | Real.exp (-Real.exp (y / 4)) < badProb (X ω ∩ S.under) S.W (1 / y ^ 4)} ≤
        Real.exp (-Real.exp (y / 8))) {L E : ℝ} (P k₀ : ℕ)
    {Ω : Type u} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)}
    (hX : IsPoissonProcess U.μ Pr X) :
    ∀ᵐ ω ∂Pr, ∀ᶠ v : ℝ in atTop, ∀ {N : ℝ} {n I : ℕ} {δ : ℝ} {Q : Finset (Mink d)} {m : Mink d → ℝ}, Cf U C₀ κ L E N k₀ n I δ Q m v P →
      ∀ y, v ≤ y → (y + 1) * (1 + κ / 100) + 1 ≤ N → ∀ D : Finset (X ω),
      (∀ q ∈ D, ‖(q : Mink d).x‖ ≤ y ^ 4 → Und U.toReg (Fq U C₀ K₀ L E N k₀ n I δ Q m) y (q : Mink d)) → U.Far y D →
      Blocks (X ω) y D {q | ‖q.x‖ ≤ (y - Real.log 2) ^ 4 ∧ ¬ Und U.toReg (Fq U C₀ K₀ L E N k₀ n I δ Q m) (y - Real.log 2) q} := by
  filter_upwards [ae_blocks hξ0 hκ0 hκ1 (by linarith) ha hstep P hX] with ω ⟨y₀, hy₀, hω⟩
  filter_upwards [hz_ex hc U hκ0 hκ1 hξ0 hξ hκa (L := L) (E := E) P k₀, eventually_ge_atTop y₀, eventually_ge_atTop ((k₀ : ℝ) + 1),
    eventually_ge_atTop (200 / κ)] with v e1 e2 e3 e4
  intro N n I δ Q m h y hy hyN D hD1 hD2
  have y0 : 0 < y := by linarith
  have hκy : 0 < κ * y := by positivity
  rw [div_le_iff₀ hκ0] at e4
  refine hω y (e2.trans hy) _ (h.F_ge hc (by linarith) hy) (h.hup hc hκ0 hκ1 (by linarith) e3 (by linarith) hy ?_) (fun z hz1 hz2 => ?_) D hD1 hD2
  · have : v * κ ≤ y * κ := by gcongr
    nlinarith
  · refine e1 h z (hy.trans hz1) ?_
    have := mul_le_mul_of_nonneg_right hz2 (show 0 ≤ 1 + κ / 100 by positivity)
    linarith

end UniverseBirth.Fu
