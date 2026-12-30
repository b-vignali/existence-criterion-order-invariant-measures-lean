/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthSum
public import UniverseBirth.NoPeaks.NoBirthSel
public import UniverseBirth.NoPeaks.NoBirthLip

/-!
# The barrier, with its walls
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Fu

open JMix Sel Hx

variable {d : ℕ} {ξ : ℝ}

/-! ### The numbers -/

/-- The constant part of the logarithm. -/
noncomputable def ll (E : ℝ) : ℝ := 5 + Real.log (40 * (E + 2))

/-- `Z`. -/
noncomputable def zz (U : Mon d ξ) (L E N : ℝ) (n : ℕ) (t : ℝ) : ℝ := ZZ U (KN U L N) (ll E) (ee U L N) n N t

lemma ll_ge {E : ℝ} (hE : 0 < E) : 5 ≤ ll E := by
  have : 0 ≤ Real.log (40 * (E + 2)) := Real.log_nonneg (by linarith)
  unfold ll; linarith

/-- The numbers of a level. -/
structure Nu (U : Mon d ξ) (L E N : ℝ) (n : ℕ) (C₀ C₁ : ℝ) (t : ℝ) : Prop where
  ht : U.η₁ ≤ t
  La0 : 0 < U.La t
  La1 : U.La t ≤ 1
  T0 : 0 < TT U (KN U L N) t
  LaT : 16 * U.La t ≤ TT U (KN U L N) t
  o0 : 0 < oo U L N n (U.v t)
  o1 : oo U L N n (U.v t) ≤ 1
  Z0 : 0 < zz U L E N n t
  lZ : lm U (ll E) (ee U L N) n N t / TT U (KN U L N) t ≤ zz U L E N n t
  oZ : oo U L N n (U.v t) ≤ zz U L E N n t
  l5 : 5 ≤ lm U (ll E) (ee U L N) n N t
  a : C₀ * (U.La t * zz U L E N n t + pp U C₁ (ee U L N) n N t) ≤ 1
  b : 2 * C₀ * (U.La t * zz U L E N n t + pp U C₁ (ee U L N) n N t) ^ 2 ≤ pp U C₁ (ee U L N) n N t + C₁ * om1 (ee U L N) n N (U.v t)
  c : (U.v t ^ 2)⁻¹ ≤ 2 * oo U L N n (U.v t)
  c' : 3 / 4 * C₁ * oo U L N n (U.v t) ≤ pp U C₁ (ee U L N) n N t + C₁ * om1 (ee U L N) n N (U.v t)
  Zg : zz U L E N n t ≤ 3 * U.g t ^ 2 + 1
  Θ1 : 1 ≤ Th U C₁ (ee U L N) n N t
  ΘΛ : Th U C₁ (ee U L N) n N t ≤ Real.exp (16 * C₁ * (E + 2))

lemma numA {C₀ o y q : ℝ} (hC₀ : 1 ≤ C₀) (ho : 0 < o) (hoe : o * (10 ^ 38 * C₀ ^ 2) ≤ 1) (hy0 : 0 < y) (hm : y ^ 2 ≤ 10 ^ 17 * o)
    (h1' : -(o / 4) ≤ q) : y ≤ 1 / 4 ∧ C₀ * (y + 16 * C₀ * 10 ^ 17 * o) ≤ 1 ∧
    2 * C₀ * (y + 16 * C₀ * 10 ^ 17 * o) ^ 2 ≤ 16 * C₀ * 10 ^ 17 * o + 16 * C₀ * 10 ^ 17 * q ∧
    3 / 4 * (16 * C₀ * 10 ^ 17) * o ≤ 16 * C₀ * 10 ^ 17 * o + 16 * C₀ * 10 ^ 17 * q := by
  have k0 : 0 < C₀ ^ 2 * o := by positivity
  have hyC : (4 * C₀ * y) ^ 2 ≤ 1 := by
    calc (4 * C₀ * y) ^ 2 = 16 * C₀ ^ 2 * y ^ 2 := by ring
      _ ≤ 16 * C₀ ^ 2 * (10 ^ 17 * o) := by gcongr
      _ ≤ 1 := by linarith
  have hyC' : 4 * C₀ * y ≤ 1 := by
    by_contra h; push Not at h; nlinarith
  have hpC : 2 * C₀ * (16 * C₀ * 10 ^ 17 * o) ≤ 1 / 100 := by linarith
  have hb' : 3 / 4 * (16 * C₀ * 10 ^ 17) * o ≤ 16 * C₀ * 10 ^ 17 * o + 16 * C₀ * 10 ^ 17 * q := by
    have := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 16 * C₀ * 10 ^ 17 by positivity)
    linarith
  have hy1 : y ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right hC₀ hy0.le; linarith
  refine ⟨hy1, by linarith, le_trans ?_ hb', hb'⟩
  have h3 : (y + 16 * C₀ * 10 ^ 17 * o) ^ 2 ≤ 2 * (10 ^ 17 * o) + 2 * (16 * C₀ * 10 ^ 17 * o) ^ 2 := by
    have := sq_nonneg (y - 16 * C₀ * 10 ^ 17 * o)
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * C₀ by linarith)
  have h5 := mul_le_mul_of_nonneg_right hpC (show 0 ≤ 16 * C₀ * 10 ^ 17 * o by positivity)
  have h6 : 0 < C₀ * o := by positivity
  linarith

lemma numB {g La Z : ℝ} (hg : 0 < g) (h3 : g⁻¹ ^ 2 ≤ 3 * La) (hZ : 0 < Z) (hy1 : La * Z ≤ 1 / 4) : Z ≤ 3 * g ^ 2 + 1 := by
  have h5 : 1 ≤ 3 * g ^ 2 * La := by
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ g ^ 2 by positivity)
    rw [← mul_pow, mul_inv_cancel₀ hg.ne'] at this
    linarith
  have h7 := mul_le_mul_of_nonneg_left hy1 (show 0 ≤ 3 * g ^ 2 by positivity)
  have h8 := mul_le_mul_of_nonneg_right h5 hZ.le
  have : 0 < g ^ 2 := by positivity
  linarith

theorem nums {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {L E : ℝ} (hE : 0 < E) (hlL : √(110 / L) * ll E ^ 2 ≤ 1)
    (hL : 40 * (110 / L) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2) {k₀ : ℕ} (hk : 40 * (1 / (k₀ : ℝ)) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2)
    {U : Mon d ξ} {N : ℝ} {n : ℕ} (X : Ctx U L E k₀ N n) {t : ℝ} (h1 : (k₀ : ℝ) + 1 ≤ U.v t) (h2 : U.v t ≤ N + 2) :
    Nu U L E N n C₀ (16 * C₀ * 10 ^ 17) t := by
  have ht := X.after (t := t) (by linarith)
  have hLa := U.La_pos ht
  have hc := X.clock (t := t) (by linarith) h2
  have hL0 := X.L0
  have ho := X.oo_pos (U.v t)
  have hoe : oo U L N n (U.v t) * (10 ^ 38 * C₀ ^ 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (X.oo_le (U.v t)) (show 0 ≤ 10 ^ 38 * C₀ ^ 2 by positivity)
    linarith
  have hC2 : 1 ≤ C₀ ^ 2 := one_le_pow₀ hC₀
  have ho1 : oo U L N n (U.v t) ≤ 1 := by nlinarith
  obtain ⟨r1, r2⟩ := X.rho h1 h2
  have hρ0 := X.rr_pos (t := t) (by linarith) h2
  have hρ := X.rr_le (t := t) (by linarith) h2
  have hl := ll_ge hE
  have hm := main_term (l₀ := ll E) (a := U.La t) hρ0.le ho ho1 r1 (by linarith)
    ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hρ) (by positivity)).trans hlL) hLa.le (X.La1 t (by linarith))
  have ey : U.La t * zz U L E N n t = rr U (KN U L N) t * (ll E - Real.log (oo U L N n (U.v t))) + U.La t * oo U L N n (U.v t) := by
    simp only [zz, ZZ, lm, rr, oo]; ring
  have hl5 : 5 ≤ lm U (ll E) (ee U L N) n N t := by
    have := Real.log_nonpos ho.le ho1
    change 5 ≤ ll E - Real.log (oo U L N n (U.v t)); linarith
  have hq := inv_pos.2 hc.1
  have hlq : 0 < lm U (ll E) (ee U L N) n N t * (TT U (KN U L N) t)⁻¹ := mul_pos (by linarith) hq
  have eZ : zz U L E N n t = lm U (ll E) (ee U L N) n N t * (TT U (KN U L N) t)⁻¹ + oo U L N n (U.v t) := rfl
  have hy0 : 0 < U.La t * zz U L E N n t := mul_pos hLa (by rw [eZ]; linarith)
  rw [← ey] at hm
  obtain ⟨y, hy⟩ : ∃ y, y = U.La t * zz U L E N n t := ⟨_, rfl⟩
  obtain ⟨o, hoo⟩ : ∃ o, o = oo U L N n (U.v t) := ⟨_, rfl⟩
  have ep : pp U (16 * C₀ * 10 ^ 17) (ee U L N) n N t = 16 * C₀ * 10 ^ 17 * o := by rw [hoo]; rfl
  have h1' := (abs_le.1 (om1_le (e := ee U L N) (N := N) (fun _ h => X.ee_pos h) (U.v t))).1
  change -(oo U L N n (U.v t) / 4) ≤ _ at h1'
  rw [← hoo] at hm ho ho1 hoe h1'
  rw [← hy] at hm hy0
  obtain ⟨hy1, k1, k2, k3⟩ := numA hC₀ ho hoe hy0 hm h1'
  refine ⟨ht, hLa, X.La1 t (by linarith), hc.1, ?_, X.oo_pos _, hoo ▸ ho1, by rw [eZ]; have := X.oo_pos (U.v t); linarith, ?_, ?_, hl5, ?_, ?_, r2, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hL0 hLa.le
    linarith [hc.2.1]
  · rw [eZ, div_eq_mul_inv]; linarith [X.oo_pos (U.v t)]
  · rw [eZ]; linarith
  · rw [← hy, ep]; exact k1
  · rw [← hy, ep]; exact k2
  · rw [ep, ← hoo]; exact k3
  · exact numB (U.g_pos t) (U.el_le_La ht) (by rw [eZ]; linarith [X.oo_pos (U.v t)]) (hy ▸ hy1)
  all_goals
    obtain ⟨a1, a2⟩ := An_bd (e := ee U L N) (N := N) (fun _ h => X.ee_pos h) (U.v t)
    unfold Th
  · refine Real.one_le_exp ?_
    have := mul_nonneg (show 0 ≤ 16 * C₀ * 10 ^ 17 by positivity) (neg_nonneg.2 a2)
    linarith
  · refine Real.exp_le_exp.2 ?_
    have h3 := X.ee_sum
    have := mul_le_mul_of_nonneg_left (show -An (ee U L N) n N (U.v t) ≤ 16 * (E + 2) by linarith) (show 0 ≤ 16 * C₀ * 10 ^ 17 by positivity)
    linarith

/-! ### The profile -/

/-- The weights of the times. -/
noncomputable def ww (U : Mon d ξ) (L E N : ℝ) (n ν : ℕ) : ℝ := (if ν = 0 then 1 else 0) + (40 * (E + 2))⁻¹ * oo U L N n (N - ν)

/-- The times. -/
noncomputable def ss (U : Mon d ξ) (L N : ℝ) (ν : ℕ) : ℝ := TT U (KN U L N) (U.time (N - ν))

/-- The profile, before the walls. -/
noncomputable def hb (U : Mon d ξ) (L E N : ℝ) (n I : ℕ) (δ : ℝ) (Q : Finset (Mink d)) (m : Mink d → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  δ + ∑ q ∈ Q, m q * Jt.G1 (ww U L E N n) (ss U L N) n I p.1 (p.2 - q.x)

/-- The walls. -/
noncomputable def wa (Ew s₀ : ℝ) (Gr : Finset (EuclideanSpace ℝ (Fin d))) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ u ∈ Gr, wl Ew s₀ u p

variable {L E N : ℝ} {k₀ n I : ℕ} {U : Mon d ξ}

lemma ww_ge (hE : 0 < E) (X : Ctx U L E k₀ N n) (ν : ℕ) : 0 < (40 * (E + 2))⁻¹ * oo U L N n (N - ν) ∧
    (40 * (E + 2))⁻¹ * oo U L N n (N - ν) ≤ ww U L E N n ν := by
  have := X.oo_pos (N - ν)
  refine ⟨by positivity, ?_⟩
  unfold ww; split_ifs <;> linarith

lemma ww_sum (hE : 0 < E) (X : Ctx U L E k₀ N n) : ∑ ν ∈ Finset.range n, ww U L E N n ν ≤ 2 := by
  unfold ww
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ ν ∈ Finset.range n, (if ν = 0 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have h2 : ∑ ν ∈ Finset.range n, oo U L N n (N - ν) ≤ 40 * (E + 2) := by
    unfold oo om
    rw [Finset.sum_comm]
    calc _ ≤ ∑ μ ∈ Finset.range n, ee U L N μ * 40 := Finset.sum_le_sum fun μ hμ => by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (X.ee_pos (Finset.mem_range.1 hμ)).le
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun ν _ => ?_)) (sum_kk n (-μ))
          rw [show N - (ν : ℝ) - (N - μ) = -(-μ + ν) by ring, kk, kk, neg_div, Real.cosh_neg]
      _ = (∑ μ ∈ Finset.range n, ee U L N μ) * 40 := (Finset.sum_mul ..).symm
      _ ≤ (E + 2) * 40 := by have := X.ee_sum; gcongr
      _ = _ := by ring
  have h3 : (40 * (E + 2))⁻¹ * ∑ ν ∈ Finset.range n, oo U L N n (N - ν) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  linarith

lemma ss_pos (X : Ctx U L E k₀ N n) {ν : ℕ} (hν : ν < n) : 0 < ss U L N ν :=
  (X.clock (X.node hν).1.le (X.node hν).2).1

/-- The profile solves the heat equation. -/
lemma Hs_hb (X : Ctx U L E k₀ N n) (δ : ℝ) (Q : Finset (Mink d)) (m : Mink d → ℝ) : Hs (hb U L E N n I δ Q m) :=
  (Hs.const δ).add (Hs.sum _ fun q _ => ((Hs.G1 (w := ww U L E N n) (s := ss U L N) I (fun _ h => ss_pos X h)).shift q.x).smul (m q))

lemma Hs_wa (Ew s₀ : ℝ) (Gr : Finset (EuclideanSpace ℝ (Fin d))) : Hs (wa Ew s₀ Gr) := Hs.sum _ fun u _ => Hs.wl Ew s₀ u

lemma G1_nonneg (hE : 0 < E) (X : Ctx U L E k₀ N n) {T : ℝ} (hT : 0 < T) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ Jt.G1 (ww U L E N n) (ss U L N) n I T x := by
  refine Finset.sum_nonneg fun ν hν => mul_nonneg ((ww_ge hE X ν).1.trans_le (ww_ge hE X ν).2).le (Finset.sum_nonneg fun i _ => ?_)
  have := ss_pos X (Finset.mem_range.1 hν)
  unfold gauss; positivity

lemma hb_ge (hE : 0 < E) (X : Ctx U L E k₀ N n) (δ : ℝ) {Q : Finset (Mink d)} {m : Mink d → ℝ} (hm : ∀ q ∈ Q, 0 < m q)
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : 0 < p.1) : δ ≤ hb U L E N n I δ Q m p := by
  have : 0 ≤ ∑ q ∈ Q, m q * Jt.G1 (ww U L E N n) (ss U L N) n I p.1 (p.2 - q.x) :=
    Finset.sum_nonneg fun q hq => mul_nonneg (hm q hq).le (G1_nonneg hE X hp _)
  unfold hb; linarith

/-- **Relative derivatives of the profile.** -/
theorem hb_bd (d : ℕ) : ∃ C : ℝ, 720 ≤ C ∧ ∀ {ξ : ℝ} {U : Mon d ξ} {L E N : ℝ} {k₀ n I : ℕ} {C₀ C₁ : ℝ} (_ : 0 < E) (X : Ctx U L E k₀ N n)
    {δ : ℝ} {Q : Finset (Mink d)} {m : Mink d → ℝ}, 0 < δ → (∀ q ∈ Q, 0 < m q) → 3 ≤ I →
    ∑ q ∈ Q, m q * Jt.fl d (ww U L E N n) (ss U L N) n I ≤ δ →
    ∀ {t : ℝ}, Nu U L E N n C₀ C₁ t → (k₀ : ℝ) + 1 ≤ U.v t → U.v t ≤ N + 2 → ∀ x : EuclideanSpace ℝ (Fin d),
      B6 C √(zz U L E N n t) x (fun y => hb U L E N n I δ Q m (TT U (KN U L N) t, y)) (hb U L E N n I δ Q m (TT U (KN U L N) t, x)) := by
  obtain ⟨C, hC, h⟩ := Jt.G1_bd d (W := 2) (by norm_num)
  refine ⟨2 * C + 720, by linarith, ?_⟩
  intro ξ U L E N k₀ n I C₀ C₁ hE X δ Q m hδ hm hI hfl t hN h1 h2 x
  obtain ⟨ν, hν, n1, -, -, n3, n4, -⟩ := X.near h1 h2
  have hr := Real.sqrt_nonneg (zz U L E N n t)
  have hwν : Real.exp (-(lm U (ll E) (ee U L N) n N t - 1)) ≤ ww U L E N n ν / 16 := by
    have h3 := om_ratio (e := ee U L N) (N := N) (fun _ h => X.ee_pos h) (U.v t) (N - ν - U.v t)
    rw [show U.v t + (N - ν - U.v t) = N - ν by ring] at h3
    change oo U L N n (U.v t) ≤ _ * oo U L N n (N - ν) at h3
    have h4 := (ww_ge hE X ν).2
    have ho := X.oo_pos (U.v t); have ho' := X.oo_pos (N - ν)
    have h5 : Real.exp (|N - ν - U.v t| / 4) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by rw [abs_sub_comm]; linarith)
    have e1 : Real.exp (-(lm U (ll E) (ee U L N) n N t - 1)) = Real.exp (-4) * ((40 * (E + 2))⁻¹ * oo U L N n (U.v t)) := by
      rw [lm, ll, show -(5 + Real.log (40 * (E + 2)) - Real.log (om (ee U L N) n N (U.v t)) - 1) =
        -4 + (-Real.log (40 * (E + 2)) + Real.log (oo U L N n (U.v t))) by unfold oo; ring, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log _),
        Real.exp_log (by positivity), Real.exp_log ho]
    have h6 : Real.exp (-4) * Real.exp (1 / 2) ≤ 1 / 16 := by
      rw [← Real.exp_add]
      have : (16 : ℝ) ≤ Real.exp (7 / 2) := by
        have e2 : Real.exp (7 / 2) = Real.exp (1 / 2) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
        rw [e2]
        calc (16 : ℝ) ≤ (3 / 2) ^ 7 := by norm_num
          _ ≤ _ := by gcongr; have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
      rw [show (-4 + 1 / 2 : ℝ) = -(7 / 2) by norm_num, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) this
    rw [e1]
    have h7 : oo U L N n (U.v t) ≤ Real.exp (1 / 2) * oo U L N n (N - ν) := h3.trans (by gcongr)
    calc _ ≤ Real.exp (-4) * ((40 * (E + 2))⁻¹ * (Real.exp (1 / 2) * oo U L N n (N - ν))) := by gcongr
      _ = (Real.exp (-4) * Real.exp (1 / 2)) * ((40 * (E + 2))⁻¹ * oo U L N n (N - ν)) := by ring
      _ ≤ 1 / 16 * ww U L E N n ν := mul_le_mul h6 h4 (by positivity) (by norm_num)
      _ = _ := by ring
  have hZ : (1 + (lm U (ll E) (ee U L N) n N t - 1)) / TT U (KN U L N) t ≤ zz U L E N n t := by
    rw [add_sub_cancel]; exact hN.lZ
  have key := fun y => h (w := ww U L E N n) (s := ss U L N) (I := I) hN.T0 (fun ν hν => ⟨(ww_ge hE X ν).1.trans_le (ww_ge hE X ν).2, ss_pos X hν⟩)
    (ww_sum hE X) hν hI n3 n4 (by linarith [hN.l5]) hwν hZ y
  have hs : 0 < TT U (KN U L N) t + 0 := by linarith [hN.T0]
  have g1 : ∀ y, 0 ≤ Jt.G1 (ww U L E N n) (ss U L N) n I (TT U (KN U L N) t) y := G1_nonneg hE X hN.T0
  have g2 : 0 ≤ Jt.fl d (ww U L E N n) (ss U L N) n I := by
    refine Finset.sum_nonneg fun ν hν => mul_nonneg ((ww_ge hE X ν).1.trans_le (ww_ge hE X ν).2).le (Finset.sum_nonneg fun i _ => ?_)
    have := ss_pos X (Finset.mem_range.1 hν)
    split_ifs <;> positivity
  have hB : ∀ y, B6 C √(zz U L E N n t) y (fun y => Jt.G1 (ww U L E N n) (ss U L N) n I (TT U (KN U L N) t) y)
      (Jt.G1 (ww U L E N n) (ss U L N) n I (TT U (KN U L N) t) y + Jt.fl d (ww U L E N n) (ss U L N) n I) := fun y =>
    ⟨sec (Hs.G1 (w := ww U L E N n) (s := ss U L N) I (fun _ h => ss_pos X h)).1 hs 6 y, key y⟩
  have h8 : B6 C √(zz U L E N n t) x (fun y => ∑ q ∈ Q, m q * Jt.G1 (ww U L E N n) (ss U L N) n I (TT U (KN U L N) t) (y - q.x)) _ :=
    B6.sum hC hr Q fun q hq => ((hB (x - q.x)).shift q.x).smul (hm q hq).le
  have h9 := (B6.const (C := 720) (x := x) (by norm_num) hr hδ.le)
  have S0 : 0 ≤ ∑ q ∈ Q, m q * Jt.G1 (ww U L E N n) (ss U L N) n I (TT U (KN U L N) t) (x - q.x) :=
    Finset.sum_nonneg fun q hq => mul_nonneg (hm q hq).le (g1 _)
  refine ⟨h9.1.add h8.1, fun i hi => ?_⟩
  have h6 : ((i : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ) := by exact_mod_cast hi
  have h10 := iteratedFDeriv_add_apply (h9.1.of_le h6) (h8.1.of_le h6)
  change ‖iteratedFDeriv ℝ i ((fun _ => δ) + fun y => ∑ q ∈ Q, m q * Jt.G1 (ww U L E N n) (ss U L N) n I (TT U (KN U L N) t) (y - q.x)) x‖ ≤ _
  rw [h10]
  refine (norm_add_le _ _).trans ((add_le_add (h9.2 i hi) (h8.2 i hi)).trans ?_)
  simp only [mul_add, Finset.sum_add_distrib, hb]
  obtain ⟨R, hR⟩ : ∃ R, R = √(zz U L E N n t) ^ i := ⟨_, rfl⟩
  have r0 : 0 ≤ R := by rw [hR]; positivity
  rw [← hR]
  generalize ∑ q ∈ Q, m q * Jt.G1 (ww U L E N n) (ss U L N) n I (TT U (KN U L N) t) (x - q.x) = S at S0 ⊢
  generalize ∑ q ∈ Q, m q * Jt.fl d (ww U L E N n) (ss U L N) n I = S' at hfl ⊢
  have h11 := mul_le_mul_of_nonneg_left hfl (show 0 ≤ C * R by positivity)
  have h12 := mul_nonneg r0 S0
  have h13 := mul_nonneg hC h12
  have h14 := mul_nonneg hC (mul_nonneg r0 hδ.le)
  linarith

end UniverseBirth.Fu
