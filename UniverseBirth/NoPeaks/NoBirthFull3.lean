/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthFull2

/-!
# The full barrier exists
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Fu

open JMix Sel Hx

variable {d : ℕ} {ξ : ℝ}

lemma TT_anti (U : Mon d ξ) (K : ℝ) {a b : ℝ} (ha : U.η₁ ≤ a) (h : a < b) : TT U K b < TT U K a := by
  have h1 : StrictAntiOn (TT U K) (Ici U.η₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) (fun t _ => (d_TT t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(d_TT t).deriv]
    have := mul_pos (U.g_pos t) (U.La_pos (le_of_lt ht)); linarith
  exact h1 ha (ha.trans h.le) h

lemma TT_mono (U : Mon d ξ) (K : ℝ) {a b : ℝ} (ha : U.η₁ ≤ a) (h : a ≤ b) : TT U K b ≤ TT U K a := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (TT_anti U K ha h).le

/-- What is needed of the walls and of the size of the region. -/
structure Wk (U : Mon d ξ) (L E N : ℝ) (n : ℕ) (C₁ K₀ Cp δ T lam ρ Xx b Ew s₀ : ℝ) (Gr : Finset (EuclideanSpace ℝ (Fin d))) : Prop where
  big : BigLam U T 0 lam ρ
  Ew0 : 0 < Ew
  b0 : 0 ≤ b
  Gb : ∀ u ∈ Gr, ‖u‖ ≤ b
  bo : ∀ z ∈ U.slab T 0 lam ρ, b ^ 2 ≤ oo U L N n (U.v z.t)
  X2 : 2 ≤ Xx
  XC : 11 * Cp ≤ Xx
  XK : K₀ ≤ Xx
  Xg : ∀ z ∈ U.slab T 0 lam ρ, 3 * U.g z.t ^ 2 + 1 ≤ Xx
  XΘ : Real.exp (16 * C₁ * (E + 2)) ≤ Xx
  Xl : Xx ^ 100 ≤ Real.exp (lam / 8)
  vl : ∀ z ∈ U.slab T 0 lam ρ, U.v z.t ^ 2 * Real.exp (-(lam / 4)) ≤ 1
  δl : 2 * Real.exp (-(lam / 16)) ≤ δ
  side : ∀ z ∈ U.slab T 0 lam ρ, ρ - 2 ≤ ‖z.x‖ → 32 * Real.exp (lam + 0 + 1) ≤ wa Ew s₀ Gr (TT U (KN U L N) z.t, z.x)

set_option maxHeartbeats 1000000 in
/-- **The full barrier.** -/
theorem bar_ex (d : ℕ) : ∃ K₀ C₀ Cg Cp : ℝ, 1 ≤ K₀ ∧ K₀ ≤ C₀ ∧ 2 * Cg ^ 2 ≤ C₀ ∧ 1 ≤ Cg ∧ 1 ≤ Cp ∧ ∀ {ξ : ℝ} {U : Mon d ξ} {L E N : ℝ} {k₀ n I : ℕ}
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
          ∃ D : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ, HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => S.M z) D z ∧ ‖D‖ ≤ U.g z.t * S.M z := by
  obtain ⟨Cg, hCg, hbd⟩ := hb_bd d
  obtain ⟨Cp, hCp, hprof⟩ := Jt.prof d (C := Cg) (by linarith)
  obtain ⟨K₀, hK₀, C₀', hC₀', hbar⟩ := Heat.heat_bar d hCp
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₀' + 2 * Cg ^ 2 + K₀ := ⟨_, rfl⟩
  have q1 : 0 ≤ Cg ^ 2 := by positivity
  refine ⟨K₀, C₀, Cg, Cp, hK₀, by linarith, by linarith, by linarith, hCp, ?_⟩
  intro ξ U L E N k₀ n I hE hlL hL hk X δ Q m hδ hm hI hfl
  have hC01 : 1 ≤ C₀ := by linarith
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 16 * C₀ * 10 ^ 17 := ⟨_, rfl⟩
  have hC10 : 0 < C₁ := by rw [hC₁]; positivity
  have hNu : ∀ {t}, (k₀ : ℝ) + 1 ≤ U.v t → U.v t ≤ N + 2 → Nu U L E N n C₀ C₁ t := fun h1 h2 => hC₁ ▸ nums hC01 hE hlL hL hk X h1 h2
  rw [← hC₁]
  have hsh := Hs_hb X (I := I) δ Q m
  have hhp : ∀ {t} x, Nu U L E N n C₀ C₁ t → 0 < hb U L E N n I δ Q m (TT U (KN U L N) t, x) := fun x hN =>
    hδ.trans_le (hb_ge hE X δ hm hN.T0)
  have hdx : ∀ {t} x, (k₀ : ℝ) + 1 ≤ U.v t → U.v t ≤ N + 2 → ‖dx (hb U L E N n I δ Q m) (TT U (KN U L N) t, x)‖ ≤
      Cg * √(zz U L E N n t) * hb U L E N n I δ Q m (TT U (KN U L N) t, x) := fun x h1 h2 => by
    have := (hbd hE X hδ hm hI hfl (hNu h1 h2) h1 h2 x).2 1 (by norm_num)
    rw [pow_one, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
    exact this
  refine ⟨fun t x h1 h2 => ?_, ?_⟩
  · have h3 := (Ph_cmp (w := fun _ => 0) (b := 0) hsh (Hs.const 0) hK₀ hC10.le (by linarith) (by linarith) (by linarith) le_rfl (hNu h1 h2)
      (by rw [zero_pow two_ne_zero]; exact (hNu h1 h2).o0.le) x (hhp x (hNu h1 h2)) le_rfl (hdx x h1 h2) (by simp [dx])).1
    exact h3
  intro T lam ρ Xx b Ew s₀ Gr hT1 hT2 W
  have hsl : ∀ z ∈ U.slab T 0 lam ρ, (k₀ : ℝ) + 1 ≤ U.v z.t ∧ U.v z.t ≤ N + 2 := fun z hz => by
    have h1 := U.v_strictMono hz.1.1
    rw [show U.v (U.start T lam) = T - 3 / 2 * lam from U.v_time _] at h1
    have h2 : U.v z.t < T + 0 + 1 := hz.2
    constructor <;> linarith
  have hN : ∀ z ∈ U.slab T 0 lam ρ, Nu U L E N n C₀ C₁ z.t := fun z hz => hNu (hsl z hz).1 (hsl z hz).2
  obtain ⟨h, hh⟩ : ∃ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, h = fun p => hb U L E N n I δ Q m p + wa Ew s₀ Gr p := ⟨_, rfl⟩
  have hw := Hs_wa (d := d) Ew s₀ Gr
  have hsH : Hs h := hh ▸ hsh.add hw
  have hpos : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), 0 < p.1 → 0 < h p := fun p hp => by
    have := hb_ge hE X δ hm hp (I := I); have := wa_nonneg W.Ew0 Gr p (s₀ := s₀)
    rw [hh]; change 0 < hb U L E N n I δ Q m p + wa Ew s₀ Gr p; linarith
  have hB : ∀ z ∈ U.slab T 0 lam ρ, B6 Cg √(zz U L E N n z.t) z.x (fun y => h (TT U (KN U L N) z.t, y)) (h (TT U (KN U L N) z.t, z.x)) := fun z hz => by
    rw [hh]
    refine (hbd hE X hδ hm hI hfl (hN z hz) (hsl z hz).1 (hsl z hz).2 z.x).add ?_
    refine B6.sum (by linarith) (Real.sqrt_nonneg _) Gr fun u hu => B6.wl W.Ew0.le ?_ hCg
    exact (W.Gb u hu).trans (Real.le_sqrt_of_sq_le ((W.bo z hz).trans (hN z hz).oZ))
  obtain ⟨P, hP⟩ := hprof (U := U) (Ω := U.slab T 0 lam ρ) (t₀ := 0) (τ := TT U (KN U L N)) (Z := zz U L E N n) (h := h) hsH.1 hsH.2
    (fun p hp => hpos p (by linarith)) (fun z hz => ⟨d_TT _, by rw [add_zero]; exact (hN z hz).T0, (hN z hz).Z0⟩) (by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact absurd e (TT_anti U _ (hN z hz).ht h1).ne'
      · exact absurd e (TT_anti U _ (hN w hw).ht h1).ne) (fun z hz i hi => (hB z hz).2 i hi)
  obtain ⟨J, hJ⟩ : ∃ J : Set ℝ, J = {t | (k₀ : ℝ) + 1 ≤ U.v t ∧ U.v t ≤ N + 2} := ⟨_, rfl⟩
  have hNJ : ∀ {t}, t ∈ J → Nu U L E N n C₀ C₁ t := fun ht => by rw [hJ] at ht; exact hNu ht.1 ht.2
  obtain ⟨c, hc⟩ : ∃ c : Heat.Clk U J (zz U L E N n) (pp U C₁ (ee U L N) n N) (Th U C₁ (ee U L N) n N), ∀ t, c.p1 t = C₁ * om1 (ee U L N) n N (U.v t) :=
    ⟨clk hC10 (ll_ge hE) (fun _ h => X.ee_pos h) X.n0 fun t ht => ⟨(hNJ ht).ht, (hNJ ht).T0, (hNJ ht).LaT, (hNJ ht).o1⟩, fun _ => rfl⟩
  have hSz : Heat.Sz U (U.slab T 0 lam ρ) Xx Cp K₀ (zz U L E N n) (pp U C₁ (ee U L N) n N) (Th U C₁ (ee U L N) n N) (fun z => h (TT U (KN U L N) z.1, z.2)) :=
    { X2 := W.X2, cX := W.XC, C1 := hCp, kX := W.XK, K1 := hK₀
      bg := fun z hz => by
        have h1 : 3 * U.g z.1 ^ 2 + 1 ≤ Xx := W.Xg z hz
        nlinarith [sq_nonneg (U.g z.1 - 1), sq_nonneg (U.g z.1)]
      bLa := fun z hz => (hN z hz).La1.trans (by linarith [W.X2])
      La0 := fun z hz => (hN z hz).La0
      bel := fun z hz => U.el_le_La (hN z hz).ht
      bZ := fun z hz => (hN z hz).Zg.trans (W.Xg z hz)
      Θ1 := fun z hz => (hN z hz).Θ1
      ΘX := fun z hz => (hN z hz).ΘΛ.trans W.XΘ
      sm := fun z hz => by
        have h1 : C₀ * (U.La z.1 * zz U L E N n z.1 + pp U C₁ (ee U L N) n N z.1) ≤ 1 := (hN z hz).a
        have h2 : 0 < U.La z.1 * zz U L E N n z.1 := mul_pos (hN z hz).La0 (hN z hz).Z0
        have h3 : 0 ≤ pp U C₁ (ee U L N) n N z.1 := mul_nonneg hC10.le (hN z hz).o0.le
        exact (le_mul_of_one_le_left (by linarith) hC01).trans h1 }
  have hcpt : ∃ B, ∀ z : Mink d, z ∈ U.slab T 0 lam ρ → h (TT U (KN U L N) z.t, z.x) ≤ B := by
    have hco : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) => h (TT U (KN U L N) z.1, z.2))
        (Icc (U.start T lam) (U.time (T + 1)) ×ˢ Metric.closedBall 0 (U.rad T 0 lam ρ)) := by
      rintro z ⟨⟨z1, z2⟩, -⟩
      have v1 := U.v_strictMono.monotone z1
      have v2 := U.v_strictMono.monotone z2
      rw [show U.v (U.start T lam) = T - 3 / 2 * lam from U.v_time _] at v1
      rw [U.v_time] at v2
      have h3 := (hNu (t := z.1) (by linarith) (by linarith)).T0
      have h4 : ContinuousAt h (TT U (KN U L N) z.1, z.2) := (hsH.1 _ (by simpa using h3) 1).continuousAt
      exact (ContinuousAt.comp (f := fun z : ℝ × EuclideanSpace ℝ (Fin d) => (TT U (KN U L N) z.1, z.2)) h4
        (((d_TT z.1).continuousAt.comp continuousAt_fst).prodMk continuousAt_snd)).continuousWithinAt
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).bddAbove_image hco
    refine ⟨B, fun z hz => hB ⟨z, ⟨⟨hz.1.1.le, ?_⟩, ?_⟩, rfl⟩⟩
    · refine (U.v_strictMono.lt_iff_lt.1 ?_).le
      rw [U.v_time]; have : U.v z.t < T + 0 + 1 := hz.2
      exact lt_of_lt_of_eq this (by ring)
    · rw [mem_closedBall_zero_iff]
      exact (le_max_right |z.t| ‖z.x‖).trans (slab_bdd hz)
  obtain ⟨S, hS, hS2⟩ := hbar P c W.big (I := J) (X := Xx) (fun z hz => by rw [hJ]; exact hsl z hz) hSz W.Xl hcpt (fun z hz => by
      have nn := hN z hz
      have k1 := mul_pos nn.La0 nn.Z0
      have k2 : 0 ≤ pp U C₁ (ee U L N) n N z.t := mul_nonneg hC10.le nn.o0.le
      have k3 : C₀' ≤ C₀ := by linarith
      rw [hc]
      refine ⟨(mul_le_mul_of_nonneg_right k3 (by linarith)).trans nn.a, le_trans ?_ nn.b, ?_, ?_⟩
      · gcongr
      · have v0 : 0 < U.v z.t ^ 2 := by
          have := (hsl z hz).1; have : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
          have : 0 < U.v z.t := by linarith
          positivity
        have k4 : Real.exp (-(lam / 4)) ≤ (U.v z.t ^ 2)⁻¹ := by
          rw [← one_div, le_div_iff₀ v0, mul_comm]; exact W.vl z hz
        have k5 := nn.c'
        have k6 : 1600 ≤ C₁ := by rw [hC₁]; linarith
        have k7 := mul_le_mul_of_nonneg_right k6 nn.o0.le
        linarith [nn.c, nn.o0]
      · refine W.δl.trans ?_
        have k8 := hb_ge hE X δ hm (I := I) (p := (TT U (KN U L N) z.t, z.x)) nn.T0
        have k9 := wa_nonneg W.Ew0 Gr (TT U (KN U L N) z.t, z.x) (s₀ := s₀)
        rw [hh]; change δ ≤ hb U L E N n I δ Q m (TT U (KN U L N) z.t, z.x) + wa Ew s₀ Gr (TT U (KN U L N) z.t, z.x); linarith)
    (fun z hz hx => by
      refine (W.side z hz hx).trans ?_
      have k8 := hb_ge hE X δ hm (I := I) (p := (TT U (KN U L N) z.t, z.x)) (hN z hz).T0
      rw [hh]; change wa Ew s₀ Gr (TT U (KN U L N) z.t, z.x) ≤ hb U L E N n I δ Q m (TT U (KN U L N) z.t, z.x) + wa Ew s₀ Gr (TT U (KN U L N) z.t, z.x); linarith)
  have hSP : ∀ z : Mink d, S.M z = Ph U L E N n C₁ K₀ h z := fun z => by
    rw [hS]; change c.α U K₀ z.t * h (TT U (KN U L N) z.t, z.x) + c.β U z.t * P.S z = _
    rw [hP]; rfl
  refine ⟨S, fun z => by rw [hSP, hh], fun z hz => ?_⟩
  obtain ⟨hD0, -, D, hD1, hD2⟩ := hS2 z hz
  have h3 := (Ph_cmp hsh hw hK₀ hC10.le (by linarith) (by linarith) (by linarith) W.b0 (hN z hz) (W.bo z hz) z.x (hhp z.x (hN z hz))
    (wa_nonneg W.Ew0 Gr _) (hdx z.x (hsl z hz).1 (hsl z hz).2) (dx_wa W.Ew0 W.Gb _)).2
  rw [← hh] at h3
  rw [hSP]
  refine ⟨h3.1, h3.2, ?_, D, ?_, ?_⟩
  · rw [← hSP, hS]
    refine le_trans ?_ hD0
    have k8 := hb_ge hE X δ hm (I := I) (p := (TT U (KN U L N) z.t, z.x)) (hN z hz).T0
    have k9 := wa_nonneg W.Ew0 Gr (TT U (KN U L N) z.t, z.x) (s₀ := s₀)
    have k7 := (hN z hz).Θ1
    have k6 : wa Ew s₀ Gr (TT U (KN U L N) z.t, z.x) ≤ h (TT U (KN U L N) z.t, z.x) := by
      rw [hh]; change wa Ew s₀ Gr (TT U (KN U L N) z.t, z.x) ≤ hb U L E N n I δ Q m (TT U (KN U L N) z.t, z.x) + wa Ew s₀ Gr (TT U (KN U L N) z.t, z.x); linarith
    change _ ≤ Th U C₁ (ee U L N) n N z.t * h (TT U (KN U L N) z.t, z.x) / 2
    have := mul_le_mul k7 k6 k9 (by linarith)
    linarith
  · have e : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => S.M z) = Heat.M P c K₀ := funext fun z => hS z
    rw [e]; exact hD1
  · rw [← hSP, hS]; exact hD2

end UniverseBirth.Fu
