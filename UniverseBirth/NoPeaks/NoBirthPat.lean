/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthDom
public import UniverseBirth.NoPeaks.NoBirthProf

/-!
# The barrier of a pattern of ranks
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Ce

open Sel Fu

variable {d : ℕ} {ξ : ℝ}

/-- The least number of points of a thin cell. -/
noncomputable def bd (U : Mon d ξ) (N : ℝ) : ℝ := (800 * ((d : ℝ) + 1))⁻¹ * (Real.exp N * hN U N ^ d)

/-- The active cells. -/
noncomputable def act (U : Mon d ξ) (N : ℝ) (g : (Fin d → ℤ) → ℕ) : Finset (Fin d → ℤ) := (RDep.cells d (rN U N)).filter fun q => g q ≠ 0

open Classical in
/-- The mass points. -/
noncomputable def Qg (U : Mon d ξ) (N : ℝ) (g : (Fin d → ℤ) → ℕ) : Finset (Mink d) := (act U N g).image (cq U N)

/-- The masses. -/
noncomputable def mg (U : Mon d ξ) (L N : ℝ) (g : (Fin d → ℤ) → ℕ) (p : Mink d) : ℝ :=
  2000 * (Real.exp N / 2 ^ (g (qx (hN U N) p.x) - 1)) * (2 * (L * U.La (U.time N))) ^ ((d : ℝ) / 2)

/-- The patterns of ranks. -/
def Pat (U : Mon d ξ) (N K : ℝ) (l : ℕ) (g : (Fin d → ℤ) → ℕ) : Prop :=
  (∀ q, g q ≤ l + 1) ∧ (∀ q, q ∉ RDep.cells d (rN U N) → g q = 0) ∧ ∑ q ∈ act U N g, bd U N / 2 ^ (g q - 1) ≤ 2 * K

/-- The bound for the total mass. -/
noncomputable def Mb (d : ℕ) (L K : ℝ) : ℝ := 2000 * (1600 * ((d : ℝ) + 1) * K) * (4 * L * (12 * ((d : ℝ) + 1)) ^ 2) ^ ((d : ℝ) / 2)

variable {U : Mon d ξ} {N : ℝ}

lemma bd_pos : 0 < bd U N := by have := hN_pos (U := U) (N := N); unfold bd; positivity

lemma mg_pos {L : ℝ} (hL : 0 < L) (hR : Rc U N) (g : (Fin d → ℤ) → ℕ) (p : Mink d) : 0 < mg U L N g p := by
  have : 0 < U.La (U.time N) := U.La_pos (U.le_time_iff.2 (by linarith [hR.h0]))
  unfold mg; positivity

lemma sum_mg {L K : ℝ} (hL : 0 < L) (hR : Rc U N) {l : ℕ} {g : (Fin d → ℤ) → ℕ} (hg : Pat U N K l g) : ∑ p ∈ Qg U N g, mg U L N g p ≤ Mb d L K := by
  classical
  have hh := hN_pos (U := U) (N := N)
  have hLa : 0 < U.La (U.time N) := U.La_pos (U.le_time_iff.2 (by linarith [hR.h0]))
  have hG := U.g_pos (U.time N)
  rw [Qg, Finset.sum_image (fun q _ q' _ h => by have := congrArg (fun p : Mink d => qx (hN U N) p.x) h; simpa only [qx_cq] using this)]
  have e : ∀ q ∈ act U N g, mg U L N g (cq U N q) = 2000 * ((800 * ((d : ℝ) + 1)) / hN U N ^ d * (2 * (L * U.La (U.time N))) ^ ((d : ℝ) / 2)) * (bd U N / 2 ^ (g q - 1)) := fun q _ => by
    rw [mg, qx_cq, bd]; field_simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  have h1 : (2 * (L * U.La (U.time N))) ^ ((d : ℝ) / 2) ≤ (4 * L * (12 * ((d : ℝ) + 1)) ^ 2) ^ ((d : ℝ) / 2) * hN U N ^ d := by
    have e1 : hN U N ^ d = (hN U N ^ 2) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast (hN U N) 2, ← Real.rpow_mul hh.le, ← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [e1, ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have e2 : (12 * ((d : ℝ) + 1)) ^ 2 * hN U N ^ 2 = U.el (U.time N) := by
      rw [← mul_pow]
      have : 12 * ((d : ℝ) + 1) * hN U N = (U.g (U.time N))⁻¹ := by unfold hN; field_simp
      rw [this]; rfl
    rw [mul_assoc, e2]
    have := mul_le_mul_of_nonneg_left hR.el hL.le
    linarith
  have h2 : (800 * ((d : ℝ) + 1)) / hN U N ^ d * (2 * (L * U.La (U.time N))) ^ ((d : ℝ) / 2) ≤ 800 * ((d : ℝ) + 1) * (4 * L * (12 * ((d : ℝ) + 1)) ^ 2) ^ ((d : ℝ) / 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 800 * ((d : ℝ) + 1) by positivity)
    linarith
  have h3 : 0 ≤ ∑ q ∈ act U N g, bd U N / 2 ^ (g q - 1) := Finset.sum_nonneg fun q _ => by have := bd_pos (U := U) (N := N); positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hg.2.2 h3 (by positivity)).trans_eq ?_
  rw [Mb]; ring

/-- What the barrier of a pattern does. -/
structure Gd {κ : ℝ} (U : Mon d ξ) (F : Mink d → ℝ) (N A : ℝ) (g : (Fin d → ℤ) → ℕ) (S : Bar U.toReg N 0 (κ * N) (BirthM.ro N)) : Prop where
  one : ∀ z ∈ U.cone N (κ * N) (BirthM.ro N), U.v z.t ≤ N → S.W z ≤ 1
  dom : ∀ y ∈ U.cone N (κ * N) (BirthM.ro N), ∀ p : Mink d, p.t = U.time N → y ≤ p → g (qx (hN U N) p.x) ≠ 0 → qx (hN U N) p.x ∈ RDep.cells d (rN U N) →
    ∀ n : ℕ, 0 < n → (n : ℝ) ≤ Real.exp (N + A + 3) → S.W y ≤ 2 ^ (g (qx (hN U N) p.x) - 1) / (16 * n)
  le : ∀ z ∈ U.cone N (κ * N) (BirthM.ro N), U.v z.t ≤ N → ‖z.x‖ ≤ (N - 1 / 2) ^ 4 → Real.exp (U.v z.t) ≤ 3 / 2 * Real.exp (N + A) * F z * S.W z

variable {K₀ C₀ Cg Cp : ℝ} (hc : Cst d K₀ C₀ Cg Cp)
include hc

set_option maxHeartbeats 1000000 in
/-- **The barrier of a pattern.** -/
theorem gd_ex (U : Mon d ξ) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hξ0 : 0 < ξ) (hξ : 2000 * ξ ≤ κ) {L E : ℝ} (hL : 3 * (d : ℝ) ≤ L) (hE : 0 < E)
    (c1 : √(110 / L) * ll E ^ 2 ≤ 1) (c2 : 40 * (110 / L) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2) (k₀ : ℕ) (c3 : 40 * (1 / (k₀ : ℝ)) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2)
    {δ A : ℝ} (hδ : 0 < δ) (hA0 : 0 ≤ A) (hA : 2 ≤ Real.exp A * δ) :
    ∀ᶠ N : ℝ in atTop, ∀ {n I : ℕ} {g : (Fin d → ℤ) → ℕ}, Ctx U L E k₀ N n → Rc U N → 3 ≤ I →
      ∑ q ∈ Qg U N g, mg U L N g q * Jt.fl d (ww U L E N n) (ss U L N) n I ≤ δ →
      ∃ S : Bar U.toReg N 0 (κ * N) (BirthM.ro N), Gd U (Fq U C₀ K₀ L E N k₀ n I δ (Qg U N g) (mg U L N g)) N A g S := by
  have hCg : 0 < (2 + 3 * Cg ^ 2) * La' C₀ E := by unfold La'; positivity
  have w1 : ∀ᶠ N : ℝ in atTop, (N ^ 1)⁻¹ ≤ min δ (δ / (4 * ((2 + 3 * Cg ^ 2) * La' C₀ E))) := by
    have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
    filter_upwards [h.eventually (ge_mem_nhds (show 0 < min δ (δ / (4 * ((2 + 3 * Cg ^ 2) * La' C₀ E))) by positivity))] with N hN
    rwa [pow_one]
  filter_upwards [walls_ex U hκ0 hκ1 hξ (L := L) (E := E) (C₁ := 16 * C₀ * 10 ^ 17) (K₀ := K₀) (Cp := Cp) 1,
    eventually_bigLam hκ0 hκ1 hξ0 (by linarith) U le_rfl, w1, eventually_ge_atTop (5 * ((k₀ : ℝ) + 1)), eventually_ge_atTop (300 : ℝ)] with N hw hbl hN1 hNk hN3
  intro n I g X hR hI hfl
  have hκN : 0 < κ * N := by positivity
  have hro : 2 ≤ BirthM.ro N ∧ BirthM.ro N ≤ N ^ 5 := by
    unfold BirthM.ro
    have h1 : (4 : ℝ) ≤ N ^ 2 := by nlinarith
    have h2 : N ^ 4 = N ^ 2 * N ^ 2 := by ring
    have h3 : N ^ 5 = N ^ 4 * N := by ring
    have h4 : 0 ≤ N ^ 4 := by positivity
    constructor <;> nlinarith
  have hB := (hbl N _ le_rfl (by linarith) hro.1 hro.2).1
  obtain ⟨Xx, b, Ew, s₀, Gr, wk, wi, -, -⟩ := hw N (κ * N) le_rfl (by linarith) le_rfl (by linarith) hB X (by linarith) (by linarith) δ (hN1.trans (min_le_left _ _))
  obtain ⟨j1, j2⟩ := hc.bar (L := L) (E := E) (N := N) (k₀ := k₀) (n := n) (I := I) hE c1 c2 c3 X (Q := Qg U N g) (m := mg U L N g) hδ
    (fun q _ => mg_pos (L := L) (by linarith [X.L0]) hR g q) hI hfl
  have hκN2 : κ * N ≤ 1 / 2 * N := by gcongr
  obtain ⟨S, -, hS⟩ := j2 (by linarith) (by linarith) wk
  obtain ⟨S', hS'⟩ := S.scale (Real.exp_pos A) (fun z hz => (S.M_ge z hz).trans (le_mul_of_one_le_left ((Real.exp_pos _).le.trans (S.M_ge z hz)) (Real.one_le_exp hA0)))
    (fun z hz hx => by
      have h0 := (Real.exp_pos _).trans_le (S.M_ge z hz)
      refine le_trans ?_ (S.side z hz hx)
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le h0 (le_mul_of_one_le_left h0.le (Real.one_le_exp hA0)))
  have hsl : ∀ z ∈ U.cone N (κ * N) (BirthM.ro N), U.v z.t ≤ N → z ∈ U.slab N 0 (κ * N) (BirthM.ro N) := fun z h1 h2 => ⟨h1, show U.v z.t < N + 0 + 1 by linarith⟩
  have hvz : ∀ z ∈ U.cone N (κ * N) (BirthM.ro N), (k₀ : ℝ) + 1 ≤ U.v z.t := fun z hz => by
    have := U.v_strictMono hz.1
    rw [Reg.start, U.v_time] at this; linarith
  have hhb : ∀ z ∈ U.cone N (κ * N) (BirthM.ro N), U.v z.t ≤ N → δ ≤ hb U L E N n I δ (Qg U N g) (mg U L N g) (TT U (KN U L N) z.t, z.x) ∧
      hb U L E N n I δ (Qg U N g) (mg U L N g) (TT U (KN U L N) z.t, z.x) / 2 ≤ S.M z := fun z hz hv => by
    have nn := nums (hc.K1.trans hc.KC) hE c1 c2 c3 X (hvz z hz) (show U.v z.t ≤ N + 2 by linarith)
    have h2 := hb_ge hE X δ (fun q _ => mg_pos (L := L) (by linarith [X.L0]) hR g q) (Q := Qg U N g) (I := I) (p := (TT U (KN U L N) z.t, z.x)) nn.T0
    refine ⟨h2, le_trans ?_ ((j1 z.t z.x (hvz z hz) (by linarith)).1.trans (hS z (hsl z hz hv)).1)⟩
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (hδ.le.trans h2) nn.Θ1) two_pos.le
  refine ⟨S', ⟨fun z hz hv => ?_, fun y hy p hp hyp hg hq m hm0 hm => ?_, fun z hz hv hx => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hhb z hz hv
    have h3 : 1 ≤ Real.exp A * S.M z := by
      have := mul_le_mul_of_nonneg_left (show δ / 2 ≤ S.M z by linarith) (Real.exp_pos A).le
      linarith
    rw [Bar.W, hS', div_le_one (by linarith)]
    exact (Real.exp_le_one_iff.2 (by linarith)).trans h3
  · have hyp' : ‖p.x - y.x‖ ≤ p.t - y.t := hyp
    have hyt : y.t ≤ U.time N := by have := norm_nonneg (p.x - y.x); rw [← hp]; linarith
    have hyN : U.v y.t ≤ N := by have := U.v_strictMono.monotone hyt; rwa [U.v_time] at this
    obtain ⟨h1, h2⟩ := hhb y hy hyN
    have h3 := G1_ge hE X hR hL hI hp hyp' (by linarith [hvz y hy])
    obtain ⟨q, hqq⟩ : ∃ q, q = qx (hN U N) p.x := ⟨_, rfl⟩
    rw [← hqq] at h3 hg hq ⊢
    have hLa : 0 < U.La (U.time N) := U.La_pos (U.le_time_iff.2 (by linarith [hR.h0]))
    have hL0 := X.L0
    have h4 : mg U L N g (cq U N q) * Jt.G1 (ww U L E N n) (ss U L N) n I (TT U (KN U L N) y.t) (y.x - (cq U N q).x) ≤
        hb U L E N n I δ (Qg U N g) (mg U L N g) (TT U (KN U L N) y.t, y.x) := by
      classical
      have nn := nums (hc.K1.trans hc.KC) hE c1 c2 c3 X (hvz y hy) (show U.v y.t ≤ N + 2 by linarith)
      have h5 : ∀ q ∈ Qg U N g, 0 ≤ mg U L N g q * Jt.G1 (ww U L E N n) (ss U L N) n I (TT U (KN U L N) y.t) (y.x - q.x) := fun q _ =>
        mul_nonneg (mg_pos (by linarith) hR g q).le (G1_nonneg hE X nn.T0 _)
      have h6 := Finset.single_le_sum (f := fun q => mg U L N g q * Jt.G1 (ww U L E N n) (ss U L N) n I (TT U (KN U L N) y.t) (y.x - q.x)) h5
        (show cq U N q ∈ Qg U N g from Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, hg⟩))
      rw [hb]; dsimp only at h6 ⊢; linarith
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = 2 * (L * U.La (U.time N)) := ⟨_, rfl⟩
    have τ0 : 0 < τ := by rw [hτ]; positivity
    have e1 : τ ^ ((d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) = 1 := by rw [← Real.rpow_add τ0]; ring_nf; exact Real.rpow_zero _
    have h7 := mul_le_mul_of_nonneg_left h3 (mg_pos (L := L) (by linarith) hR g (cq U N q)).le
    rw [mg, qx_cq, ← hτ] at h7
    have e2 : 2000 * (Real.exp N / 2 ^ (g q - 1)) * τ ^ ((d : ℝ) / 2) * (τ ^ (-(d : ℝ) / 2) * Real.exp (U.v y.t - N - 1)) =
        2000 * (Real.exp N / 2 ^ (g q - 1)) * Real.exp (U.v y.t - N - 1) := by linear_combination (2000 * (Real.exp N / 2 ^ (g q - 1)) * Real.exp (U.v y.t - N - 1)) * e1
    rw [e2] at h7
    rw [mg, qx_cq, ← hτ] at h4
    have h8 : 1000 * (Real.exp N / 2 ^ (g q - 1)) * Real.exp (U.v y.t - N - 1) ≤ S.M y := by linarith
    have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
    have hMy : 0 < S.M y := by linarith
    rw [Bar.W, hS', div_le_div_iff₀ (by positivity) (by positivity)]
    have p2 : (0 : ℝ) < 2 ^ (g q - 1) := by positivity
    have e4 : Real.exp 4 ≤ 60 := by
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc Real.exp 1 ^ 4 ≤ (2.7183 : ℝ) ^ 4 := by have := Real.exp_one_lt_d9; gcongr; linarith
        _ ≤ 60 := by norm_num
    calc Real.exp (U.v y.t - N) * (16 * m) ≤ Real.exp (U.v y.t - N) * (16 * Real.exp (N + A + 3)) := by gcongr
      _ = 16 * Real.exp 4 * (Real.exp A * (Real.exp N * Real.exp (U.v y.t - N - 1))) := by
          have : Real.exp (U.v y.t - N) * Real.exp (N + A + 3) = Real.exp 4 * (Real.exp A * (Real.exp N * Real.exp (U.v y.t - N - 1))) := by
            simp only [← Real.exp_add]; congr 1; ring
          linear_combination 16 * this
      _ ≤ 1000 * (Real.exp A * (Real.exp N * Real.exp (U.v y.t - N - 1))) := by gcongr; linarith
      _ = 2 ^ (g q - 1) * (Real.exp A * (1000 * (Real.exp N / 2 ^ (g q - 1)) * Real.exp (U.v y.t - N - 1))) := by field_simp
      _ ≤ _ := by gcongr
  · obtain ⟨h1, h2⟩ := hhb z hz hv
    have hs := hsl z hz hv
    have h3 := (hS z hs).2.1
    have h4 := wi z hs hx
    have nn := nums (hc.K1.trans hc.KC) hE c1 c2 c3 X (hvz z hz) (show U.v z.t ≤ N + 2 by linarith)
    have hF : Fq U C₀ K₀ L E N k₀ n I δ (Qg U N g) (mg U L N g) z = Ph U L E N n (16 * C₀ * 10 ^ 17) K₀ (hb U L E N n I δ (Qg U N g) (mg U L N g)) z := by
      unfold Fq; rw [ite_eq_left ⟨hvz z hz, by linarith⟩]
    rw [← hF] at h3
    have h5 : δ / 2 ≤ Fq U C₀ K₀ L E N k₀ n I δ (Qg U N g) (mg U L N g) z := by
      rw [hF]
      refine le_trans ?_ (j1 z.t z.x (hvz z hz) (by linarith)).1
      exact div_le_div_of_nonneg_right (h1.trans (le_mul_of_one_le_left (hδ.le.trans h1) nn.Θ1)) two_pos.le
    generalize Fq U C₀ K₀ L E N k₀ n I δ (Qg U N g) (mg U L N g) z = F at *
    have h6 : (2 + 3 * Cg ^ 2) * (Th U (16 * C₀ * 10 ^ 17) (ee U L N) n N z.t * wa Ew s₀ Gr (TT U (KN U L N) z.t, z.x)) ≤ δ / 4 := by
      have q1 := h4.trans (hN1.trans (min_le_right _ _))
      have q2 : 0 ≤ Th U (16 * C₀ * 10 ^ 17) (ee U L N) n N z.t := by linarith [nn.Θ1]
      have q3 := (mul_le_mul_of_nonneg_left q1 q2).trans (mul_le_mul_of_nonneg_right nn.ΘΛ (by positivity))
      calc _ ≤ (2 + 3 * Cg ^ 2) * (Real.exp (16 * (16 * C₀ * 10 ^ 17) * (E + 2)) * (δ / (4 * ((2 + 3 * Cg ^ 2) * La' C₀ E)))) := by gcongr
        _ = δ / 4 := by
          change (2 + 3 * Cg ^ 2) * (La' C₀ E * (δ / (4 * ((2 + 3 * Cg ^ 2) * La' C₀ E)))) = _
          have : 0 < La' C₀ E := Real.exp_pos _
          field_simp
    have h9 : S.M z ≤ F + δ / 4 := h3.trans (add_le_add le_rfl h6)
    have hM0 : 0 < S.M z := by linarith
    rw [Bar.W, hS', mul_div_assoc', le_div_iff₀ (by positivity)]
    have e1 : Real.exp (N + A) * Real.exp (U.v z.t - N) = Real.exp A * Real.exp (U.v z.t) := by simp only [← Real.exp_add]; congr 1; ring
    have h7 := mul_le_mul_of_nonneg_left (show S.M z ≤ 3 / 2 * F by linarith) (show 0 ≤ Real.exp A * Real.exp (U.v z.t) by positivity)
    have e2 : 3 / 2 * Real.exp (N + A) * F * Real.exp (U.v z.t - N) = 3 / 2 * F * (Real.exp A * Real.exp (U.v z.t)) := by linear_combination (3 / 2 * F) * e1
    rw [e2]; linarith

end UniverseBirth.Ce
