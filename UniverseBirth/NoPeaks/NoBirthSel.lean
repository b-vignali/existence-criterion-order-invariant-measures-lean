/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthClk

/-!
# The level where the descent starts

The clock `K - si` of the barrier must stay large against `La`, and the sum of the powers `3 / 2` of the ratios must be
bounded, whatever the level of the start. An average over the records of `L La + si` gives such levels, arbitrarily late.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped ENNReal

namespace UniverseBirth.Sel

lemma tele {D Δ c : ℝ} (hD : 0 < D) (hΔ : 0 ≤ Δ) (hc : Δ ≤ c * D) :
    Δ / (D * √D) ≤ 2 * (1 + c) * ((√D)⁻¹ - (√(D + Δ))⁻¹) := by
  obtain ⟨u, hu⟩ : ∃ u, u = √D := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = √(D + Δ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.sqrt_pos.2 hD
  have hw0 : 0 < w := hw ▸ Real.sqrt_pos.2 (by linarith)
  have e1 : D = u ^ 2 := by rw [hu, Real.sq_sqrt hD.le]
  have e2 : D + Δ = w ^ 2 := by rw [hw, Real.sq_sqrt (by linarith)]
  have huw : u ≤ w := by rw [hu, hw]; exact Real.sqrt_le_sqrt (by linarith)
  rw [← hu, ← hw, show Δ = w ^ 2 - u ^ 2 by linarith, e1]
  have h1 : w ^ 2 ≤ (1 + c) * u ^ 2 := by rw [← e1, ← e2]; linarith
  have e3 : u⁻¹ - w⁻¹ = (w - u) / (u * w) := by field_simp
  rw [e3, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (w + u) * w ≤ 2 * (1 + c) * u ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.2 huw) hu0.le)
  calc _ = (w - u) * u * ((w + u) * w) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

/-- **The average.** -/
lemma pick {c L B : ℝ} (hc : 1 ≤ c) (hL : 1 ≤ L) (hB : 0 ≤ B) : ∃ E : ℝ, (0 < E ∧ E = 2 * (B * c * (2 * (1 + c ^ 3)) * c) + 1) ∧ ∀ {a σ b Ψ : ℕ → ℝ}, (∀ k, 0 < a k) →
    (∀ k, a k / c ≤ σ (k + 1) - σ k ∧ σ (k + 1) - σ k ≤ c * a k) → (∀ k, a (k + 1) ≤ c * a k) → (∀ k, 0 ≤ b k ∧ b k ≤ B * a k) →
    (∀ k, Ψ (k + 1) = Ψ k + b k) → (∀ k, σ k ≤ Ψ k) → (∀ k, 0 ≤ σ k) → Tendsto σ atTop atTop → ∀ k₁ : ℕ, ∃ k ≥ k₁, 0 < b k ∧
      ∑ j ∈ range (k + 1), a j / (L * a j + (σ k - σ j)) * √(a j / (L * a j + (σ k - σ j))) ≤ E := by
  set C := B * c * (2 * (1 + c ^ 3)) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨2 * (C * c) + 1, ⟨by positivity, by rw [hC]⟩, ?_⟩
  intro a σ b Ψ ha hσ hac hb hΨ hσΨ hσ0 hlim k₁
  by_contra hno
  push Not at hno
  have hmono : Monotone σ := monotone_nat_of_le_succ fun k => by
    have h1 := (hσ k).1
    have : 0 < a k / c := div_pos (ha k) (by linarith)
    linarith
  set D : ℕ → ℕ → ℝ := fun j k => L * a j + (σ k - σ j) with hD
  set q : ℕ → ℕ → ℝ := fun j k => a j / D j k * √(a j / D j k) with hq
  have hD0 : ∀ j k, j ≤ k → 0 < D j k := fun j k h => by
    have := mul_pos (by linarith : 0 < L) (ha j)
    have := hmono h
    simp only [hD]; linarith
  -- one row
  have row : ∀ j m, j ≤ m → ∑ k ∈ Finset.Ico j m, b k * q j k ≤ C * a j := by
    intro j m hjm
    have haj := ha j
    have h1 : ∀ k ∈ Finset.Ico j m, b k * q j k ≤ C * (a j * √(a j)) * ((√(D j k))⁻¹ - (√(D j (k + 1)))⁻¹) := by
      intro k hk
      have hjk := (Finset.mem_Ico.1 hk).1
      have hDk := hD0 j k hjk
      have eD : D j (k + 1) = D j k + (σ (k + 1) - σ k) := by simp only [hD]; ring
      have hΔ0 : 0 ≤ σ (k + 1) - σ k := by linarith [hmono (Nat.le_succ k)]
      have hak : a k ≤ c ^ 2 * D j k := by
        rcases eq_or_lt_of_le hjk with h | h
        · subst h
          have h2 : a j ≤ D j j := by simp only [hD]; nlinarith
          have h3 : D j j ≤ c ^ 2 * D j j := le_mul_of_one_le_left hDk.le (one_le_pow₀ hc)
          linarith
        · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
          have h2 := hac i
          have h3 := (hσ i).1
          rw [div_le_iff₀ (by linarith)] at h3
          have h4 : σ (i + 1) - σ i ≤ D j (i + 1) := by
            have := hmono (show j ≤ i by omega)
            have := mul_pos (by linarith : 0 < L) (ha j)
            simp only [hD]; linarith
          calc a (i + 1) ≤ c * a i := h2
            _ ≤ c * ((σ (i + 1) - σ i) * c) := by gcongr
            _ ≤ c * (D j (i + 1) * c) := by gcongr
            _ = _ := by ring
      have hΔ : σ (k + 1) - σ k ≤ c ^ 3 * D j k := by
        calc _ ≤ c * a k := (hσ k).2
          _ ≤ c * (c ^ 2 * D j k) := by gcongr
          _ = _ := by ring
      have h5 := tele hDk hΔ0 hΔ
      rw [← eD] at h5
      have h6 : b k ≤ B * c * (σ (k + 1) - σ k) := by
        have h3 := (hσ k).1
        rw [div_le_iff₀ (by linarith)] at h3
        calc b k ≤ B * a k := (hb k).2
          _ ≤ B * ((σ (k + 1) - σ k) * c) := by gcongr
          _ = _ := by ring
      have e6 : q j k = (a j * √(a j)) / (D j k * √(D j k)) := by
        simp only [hq]; rw [Real.sqrt_div haj.le]; field_simp
      have h7 : 0 ≤ (a j * √(a j)) / (D j k * √(D j k)) := by positivity
      calc b k * q j k ≤ B * c * (σ (k + 1) - σ k) * ((a j * √(a j)) / (D j k * √(D j k))) := by rw [e6]; gcongr
        _ = B * c * (a j * √(a j)) * ((σ (k + 1) - σ k) / (D j k * √(D j k))) := by ring
        _ ≤ B * c * (a j * √(a j)) * (2 * (1 + c ^ 3) * ((√(D j k))⁻¹ - (√(D j (k + 1)))⁻¹)) := by gcongr
        _ = _ := by rw [hC]; ring
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have h2 : ∑ k ∈ Finset.Ico j m, ((√(D j k))⁻¹ - (√(D j (k + 1)))⁻¹) = (√(D j j))⁻¹ - (√(D j m))⁻¹ := by
      have := Finset.sum_Ico_sub (fun k => -(√(D j k))⁻¹) hjm
      simp only [sub_neg_eq_add] at this
      rw [← sub_eq_zero, ← sub_eq_zero.2 this]
      rw [Finset.sum_congr rfl fun k _ => show (√(D j k))⁻¹ - (√(D j (k + 1)))⁻¹ = -(√(D j (k + 1)))⁻¹ + (√(D j k))⁻¹ by ring]
      ring
    rw [h2]
    have h3 : 0 ≤ (√(D j m))⁻¹ := by positivity
    have h4 : (√(D j j))⁻¹ ≤ (√(a j))⁻¹ := by
      refine inv_anti₀ (Real.sqrt_pos.2 haj) (Real.sqrt_le_sqrt ?_)
      simp only [hD]; nlinarith
    calc C * (a j * √(a j)) * ((√(D j j))⁻¹ - (√(D j m))⁻¹) ≤ C * (a j * √(a j)) * (√(a j))⁻¹ := by gcongr; linarith
      _ = C * a j * (√(a j) * (√(a j))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (Real.sqrt_pos.2 haj).ne', mul_one]
  have hq0 : ∀ j k, j ≤ k → 0 ≤ q j k := fun j k h => by
    have := hD0 j k h; have := ha j; simp only [hq]; positivity
  have total : ∀ m, ∑ k ∈ Finset.Ico 0 m, b k * ∑ j ∈ range (k + 1), q j k ≤ C * c * σ m := by
    intro m
    have e1 : ∑ k ∈ Finset.Ico 0 m, b k * ∑ j ∈ range (k + 1), q j k = ∑ j ∈ Finset.Ico 0 m, ∑ k ∈ Finset.Ico j m, b k * q j k := by
      rw [Finset.sum_Ico_Ico_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum, Finset.range_eq_Ico]
    rw [e1]
    have h2 : ∀ j ∈ Finset.Ico 0 m, ∑ k ∈ Finset.Ico j m, b k * q j k ≤ C * c * (σ (j + 1) - σ j) := fun j hj => by
      refine (row j m (Finset.mem_Ico.1 hj).2.le).trans ?_
      have h3 := (hσ j).1
      rw [div_le_iff₀ (by linarith)] at h3
      calc C * a j ≤ C * ((σ (j + 1) - σ j) * c) := by gcongr
        _ = _ := by ring
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum, Finset.sum_Ico_sub _ (Nat.zero_le m)]
    have := hσ0 0
    gcongr; linarith
  have low : ∀ m, k₁ ≤ m → (2 * (C * c) + 1) * (Ψ m - Ψ k₁) ≤ C * c * σ m := by
    intro m hm
    refine le_trans ?_ (total m)
    have e1 : Ψ m - Ψ k₁ = ∑ k ∈ Finset.Ico k₁ m, b k := by
      rw [← Finset.sum_Ico_sub _ hm]; exact sum_congr rfl fun k _ => by rw [hΨ]; ring
    rw [e1, mul_sum]
    calc _ ≤ ∑ k ∈ Finset.Ico k₁ m, b k * ∑ j ∈ range (k + 1), q j k := sum_le_sum fun k hk => by
          rcases (hb k).1.eq_or_lt with h | h
          · rw [← h]; simp
          · have := (hno k (Finset.mem_Ico.1 hk).1 h).le
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left this h.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le _)) fun k _ _ =>
          mul_nonneg (hb k).1 (sum_nonneg fun j hj => hq0 j k (by have := Finset.mem_range.1 hj; omega))
  obtain ⟨m, hm1, hm2⟩ := ((hlim.eventually (eventually_gt_atTop ((2 * (C * c) + 1) * |Ψ k₁|))).and (eventually_ge_atTop k₁)).exists
  have h1 := low m hm2
  have h2 := hσΨ m
  have h3 := le_abs_self (Ψ k₁)
  have h4 : 0 ≤ C * c := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * (C * c) + 1)
  have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * (C * c) + 1)
  have h7 := mul_nonneg h4 (hσ0 m)
  linarith

section Level

variable {d : ℕ} {ξ : ℝ} {U : Mon d ξ}

lemma La_up {s t : ℝ} (hs : U.η₁ ≤ s) (hst : s ≤ t) : U.La t ≤ Real.exp (2 * (U.v t - U.v s)) * U.La s := by
  have hd := fun r => ((U.deriv_v r).const_mul 2).fun_neg.exp.fun_mul (U.deriv_La r)
  have h : AntitoneOn (fun r => Real.exp (-(2 * U.v r)) * U.La r) (Set.Ici U.η₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun r _ => (hd r).continuousAt.continuousWithinAt)
      (fun r _ => (hd r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Ici] at hr
    rw [(hd r).deriv]
    have h1 := U.el_le_La (le_of_lt hr)
    have h2 := mul_nonneg (mul_pos (Real.exp_pos (-(2 * U.v r))) (U.g_pos r)).le (sub_nonneg.2 h1)
    linarith
  have h1 := h hs (hs.trans hst) hst
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * U.v t)).le
  dsimp only at h2
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, show 2 * U.v t + -(2 * U.v t) = 0 by ring, Real.exp_zero, one_mul,
    show 2 * U.v t + -(2 * U.v s) = 2 * (U.v t - U.v s) by ring] at h2
  exact h2

lemma La_dn {s t : ℝ} (hst : s ≤ t) : U.La s ≤ Real.exp (U.v t - U.v s) * U.La t := by
  have hd := fun r => (U.deriv_v r).exp.fun_mul (U.deriv_La r)
  have h : Monotone (fun r => Real.exp (U.v r) * U.La r) := by
    refine monotone_of_deriv_nonneg (fun r => (hd r).differentiableAt) fun r => ?_
    rw [(hd r).deriv]
    have := mul_pos (mul_pos (Real.exp_pos (U.v r)) (U.g_pos r)) (U.el_pos r)
    linarith
  have h1 := h hst
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-U.v s)).le
  dsimp only at h2
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    show -U.v s + U.v t = U.v t - U.v s by ring] at h2
  exact h2

lemma si_sub {s t A : ℝ} (hst : s ≤ t) :
    ((∀ r, s ≤ r → r ≤ t → U.La r ≤ A) → U.si t - U.si s ≤ A * (U.v t - U.v s)) ∧
    ((∀ r, s ≤ r → r ≤ t → A ≤ U.La r) → A * (U.v t - U.v s) ≤ U.si t - U.si s) := by
  have hd := fun r => (U.deriv_si r).fun_sub ((U.deriv_v r).const_mul A)
  constructor <;> intro hA
  · have h : AntitoneOn (fun r => U.si r - A * U.v r) (Set.Icc s t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun r _ => (hd r).continuousAt.continuousWithinAt)
        (fun r _ => (hd r).differentiableAt.differentiableWithinAt) fun r hr => ?_
      rw [interior_Icc] at hr
      rw [(hd r).deriv]
      have := mul_nonneg (U.g_pos r).le (sub_nonneg.2 (hA r hr.1.le hr.2.le)); linarith
    have := h (Set.left_mem_Icc.2 hst) (Set.right_mem_Icc.2 hst) hst
    dsimp only at this; linarith
  · have h : MonotoneOn (fun r => U.si r - A * U.v r) (Set.Icc s t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun r _ => (hd r).continuousAt.continuousWithinAt)
        (fun r _ => (hd r).differentiableAt.differentiableWithinAt) fun r hr => ?_
      rw [interior_Icc] at hr
      rw [(hd r).deriv]
      have := mul_nonneg (U.g_pos r).le (sub_nonneg.2 (hA r hr.1.le hr.2.le)); linarith
    have := h (Set.left_mem_Icc.2 hst) (Set.right_mem_Icc.2 hst) hst
    dsimp only at this; linarith

/-- The ratio of `La` to the clock. -/
noncomputable def rr (U : Mon d ξ) (K t : ℝ) : ℝ := U.La t / TT U K t

/-- A good level for the start. -/
structure Lev (U : Mon d ξ) (L E v₀ N : ℝ) (n : ℕ) : Prop where
  N0 : v₀ < N
  low : ∀ ν < n, v₀ < N - ν
  all : N - n ≤ v₀
  rc : ∀ t, v₀ ≤ U.v t → U.v t ≤ N → L * U.La t ≤ TT U (L * U.La (U.time N) + U.si (U.time N)) t
  sum : ∑ ν ∈ range n, rr U (L * U.La (U.time N) + U.si (U.time N)) (U.time (N - ν)) *
    √(rr U (L * U.La (U.time N) + U.si (U.time N)) (U.time (N - ν))) ≤ E

/-- **Good levels exist, arbitrarily late.** -/
theorem exists_lev : ∃ A : ℝ, 1 ≤ A ∧ ∀ L : ℝ, 50 ≤ L → ∀ {d : ℕ} {ξ : ℝ} {U : Mon d ξ}, U.tail U.η₁ = ∞ → ∀ k₀ : ℕ, U.v U.η₁ ≤ k₀ →
    ∀ N₀ : ℝ, ∃ N ≥ N₀, ∃ n, Lev U L (A * L) k₀ N n := by
  have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hexp2 : Real.exp 2 ≤ 9 := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  refine ⟨10 ^ 10, by norm_num, fun L hL => ?_⟩
  obtain ⟨E, ⟨hE, hEL⟩, hpick⟩ := pick (c := 9) (L := L) (B := 9 * (L + 1)) (by norm_num) (by linarith) (by positivity)
  have hEA : 1000 * E ≤ 10 ^ 10 * L := by rw [hEL]; linarith
  intro d ξ U hT k₀ hk₀ N₀
  set t : ℕ → ℝ := fun k => U.time (k₀ + k) with ht
  have hv : ∀ k, U.v (t k) = k₀ + k := fun k => U.v_time _
  have ht1 : ∀ k, U.η₁ ≤ t k := fun k => U.le_time_iff.2 (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                                                             linarith)
  have htm : ∀ {i j}, i ≤ j → t i ≤ t j := fun {i j} h => U.v_strictMono.le_iff_le.1 (by
    rw [hv, hv]; have : (i : ℝ) ≤ j := by exact_mod_cast h
    linarith)
  set a : ℕ → ℝ := fun k => U.La (t k) with ha
  set σ : ℕ → ℝ := fun k => U.si (t k) with hσ
  have ha0 : ∀ k, 0 < a k := fun k => U.La_pos (ht1 k)
  -- between two consecutive levels
  have up : ∀ k s, t k ≤ s → s ≤ t (k + 1) → U.La s ≤ 9 * a k := fun k s h1 h2 => by
    refine (La_up (ht1 k) h1).trans (mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.2 ?_) hexp2) (ha0 k).le)
    have := U.v_strictMono.monotone h2
    rw [hv] at this ⊢; push_cast at this; linarith
  have dn : ∀ k s, t k ≤ s → s ≤ t (k + 1) → a k / 3 ≤ U.La s := fun k s h1 h2 => by
    have h3 := La_dn (U := U) h1
    have h4 : Real.exp (U.v s - U.v (t k)) ≤ 3 := le_trans (Real.exp_le_exp.2 (by
      have := U.v_strictMono.monotone h2
      rw [hv] at this ⊢; push_cast at this; linarith)) hexp
    have h5 := mul_le_mul_of_nonneg_right h4 (U.La_pos ((ht1 k).trans h1)).le
    simp only [ha]; linarith
  have hstep : ∀ k, a k / 9 ≤ σ (k + 1) - σ k ∧ σ (k + 1) - σ k ≤ 9 * a k := fun k => by
    have h1 := (si_sub (A := 9 * a k) (htm (Nat.le_succ k))).1 (up k)
    have h2 := (si_sub (A := a k / 3) (htm (Nat.le_succ k))).2 (dn k)
    rw [hv, hv] at h1 h2; push_cast at h1 h2
    have := ha0 k
    constructor <;> simp only [hσ] <;> linarith
  set ψ : ℝ → ℝ := fun s => L * U.La s + U.si s with hψ
  have hψc : Continuous ψ := (U.cont_La.const_mul L).add (continuous_iff_continuousAt.2 fun s => (U.deriv_si s).continuousAt)
  choose m hm1 hm2 using fun k => (isCompact_Icc (a := t 0) (b := t k)).exists_isMaxOn ⟨t 0, Set.left_mem_Icc.2 (htm (Nat.zero_le k))⟩ hψc.continuousOn
  have hmm : ∀ k, ∀ s, t 0 ≤ s → s ≤ t k → ψ s ≤ ψ (m k) := fun k s h1 h2 => hm2 k ⟨h1, h2⟩
  have hb0 : ∀ k, ψ (m k) ≤ ψ (m (k + 1)) := fun k => hmm (k + 1) (m k) (hm1 k).1 ((hm1 k).2.trans (htm (Nat.le_succ k)))
  have hlate : ∀ k, ψ (m k) < ψ (m (k + 1)) → t k < m (k + 1) := fun k h => by
    by_contra h1; push Not at h1
    exact absurd (hmm k _ (hm1 (k + 1)).1 h1) (not_le.2 h)
  have hbB : ∀ k, ψ (m (k + 1)) - ψ (m k) ≤ 9 * (L + 1) * a k := fun k => by
    rcases (hb0 k).eq_or_lt with h | h
    · rw [h, sub_self]; have := ha0 k; positivity
    · have h1 := (hlate k h).le
      have h2 := (hm1 (k + 1)).2
      have h3 := up k _ h1 h2
      have h4 := (si_sub (A := 9 * a k) h1).1 fun r r1 r2 => up k r r1 (r2.trans h2)
      have h5 : U.v (m (k + 1)) - U.v (t k) ≤ 1 := by
        have := U.v_strictMono.monotone h2
        rw [hv] at this ⊢; push_cast at this; linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 9 * a k by have := ha0 k; positivity)
      have h7 := hmm k (t k) (htm (Nat.zero_le k)) le_rfl
      have h8 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ L by linarith)
      have h9 := mul_pos (show 0 < L by linarith) (ha0 k)
      simp only [hψ] at h7 ⊢
      simp only [ha] at *
      linarith
  have hσt : Tendsto σ atTop atTop := (U.tendsto_si hT).comp (by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop ⌈|U.v b|⌉₊] with k hk
    refine U.v_strictMono.le_iff_le.1 ?_
    rw [hv]
    have h1 := Nat.ceil_le.1 hk
    have h2 := le_abs_self (U.v b)
    have : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
    linarith)
  have hσ0 : ∀ k, 0 ≤ σ k := fun k => by
    have h1 := U.si_mono le_rfl (ht1 k)
    have h2 : U.si U.η₁ = 0 := by simp [Mon.si]
    rw [h2] at h1; exact h1
  obtain ⟨k, hk1, hk2, hk3⟩ := hpick ha0 hstep (fun k => up k _ (htm (Nat.le_succ k)) le_rfl) (b := fun k => ψ (m (k + 1)) - ψ (m k))
    (Ψ := fun k => ψ (m k)) (fun k => ⟨sub_nonneg.2 (hb0 k), hbB k⟩) (fun k => by ring) (fun k => by
      have h1 := hmm k (t k) (htm (Nat.zero_le k)) le_rfl
      have h2 := mul_pos (show 0 < L by linarith) (ha0 k)
      simp only [hψ, ha] at *; linarith) hσ0 hσt ⌈N₀⌉₊
  have hτ := hlate k (sub_pos.1 hk2)
  have hτ2 := (hm1 (k + 1)).2
  set τ := m (k + 1) with hτd
  obtain ⟨N, hN⟩ : ∃ N, N = U.v τ := ⟨_, rfl⟩
  have eτ : U.time N = τ := by rw [hN]; exact U.v_strictMono.injective (U.v_time _)
  have n1 : (k₀ : ℝ) + k < N := by rw [hN, ← hv]; exact U.v_strictMono hτ
  have n2 : N ≤ k₀ + k + 1 := by
    have := U.v_strictMono.monotone hτ2
    rw [hv] at this; push_cast at this; rw [hN]; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk00 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
  have hrec : ∀ s, (k₀ : ℝ) ≤ U.v s → U.v s ≤ N → L * U.La s ≤ TT U (ψ τ) s := fun s h1 h2 => by
    have := hmm (k + 1) s (U.v_strictMono.le_iff_le.1 (by rw [hv]; simpa using h1)) ((U.v_strictMono.le_iff_le.1 (by rwa [← hN])).trans hτ2)
    simp only [hψ, TT] at this ⊢; linarith
  refine ⟨N, ?_, k + 1, ?_, ?_, ?_, ?_, ?_⟩
  · have := (Nat.ceil_le.1 hk1); linarith
  · linarith
  · intro ν hν
    have : (ν : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 hν
    linarith
  · push_cast; linarith
  · rw [eτ]; exact hrec
  · rw [eτ]
    have h1 : ∀ ν ∈ range (k + 1), rr U (ψ τ) (U.time (N - ν)) * √(rr U (ψ τ) (U.time (N - ν))) ≤
        1000 * (a (k - ν) / (L * a (k - ν) + (σ k - σ (k - ν))) * √(a (k - ν) / (L * a (k - ν) + (σ k - σ (k - ν))))) := by
      intro ν hν
      have hνk : ν ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hν)
      obtain ⟨j, hj⟩ : ∃ j, j = k - ν := ⟨_, rfl⟩
      have hjk : (j : ℝ) = k - ν := by rw [hj]; exact Nat.cast_sub hνk
      rw [← hj]
      set u := U.time (N - ν) with hu
      have hvu : U.v u = N - ν := U.v_time _
      have u1 : t j ≤ u := U.v_strictMono.le_iff_le.1 (by rw [hv, hvu]; linarith)
      have u2 : u ≤ t (j + 1) := U.v_strictMono.le_iff_le.1 (by rw [hv, hvu]; push_cast; linarith)
      have uτ : u ≤ τ := U.v_strictMono.le_iff_le.1 (by rw [← hN, hvu]; have : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
                                                        linarith)
      have hj0 := ha0 j
      have p1 := up j u u1 u2
      have p2 := dn j u u1 u2
      have p3 := hrec u (by rw [hvu]; have : (j : ℝ) ≥ 0 := Nat.cast_nonneg _
                            linarith) (by rw [← U.v_time N, eτ]; exact U.v_strictMono.monotone uτ)
      have p4 : U.si τ - U.si u ≤ TT U (ψ τ) u := by
        have : 0 ≤ L * U.La τ := mul_nonneg (by linarith) (U.La_pos ((ht1 k).trans hτ.le)).le
        simp only [TT, hψ]; linarith
      have p5 : σ k ≤ U.si τ := U.si_mono (ht1 k) hτ.le
      have p6 : U.si u ≤ σ (j + 1) := U.si_mono ((ht1 j).trans u1) u2
      have p7 := (hstep j).2
      have hσj : σ j ≤ σ k := U.si_mono (ht1 j) (htm (by omega))
      have hD : 0 < L * a j + (σ k - σ j) := by have := mul_pos (show 0 < L by linarith) hj0; linarith
      have p8 : L * (a j / 3) ≤ L * U.La u := mul_le_mul_of_nonneg_left p2 (by linarith)
      have p9 : (L * a j + (σ k - σ j)) / 11 ≤ TT U (ψ τ) u := by
        have : 50 * a j ≤ L * a j := mul_le_mul_of_nonneg_right hL hj0.le
        rcases le_or_gt (σ k - σ j) (2 * L * a j) with h | h
        · linarith
        · linarith
      have hr : rr U (ψ τ) u ≤ 99 * (a j / (L * a j + (σ k - σ j))) := by
        rw [rr, ← mul_div_assoc, div_le_div_iff₀ (by linarith) hD]
        have := mul_le_mul p1 p9 (by positivity) (by positivity)
        have h5 := mul_le_mul_of_nonneg_right p1 hD.le
        have h6 := mul_le_mul_of_nonneg_left p9 (show 0 ≤ 99 * a j by positivity)
        linarith
      obtain ⟨q, hq⟩ : ∃ q, q = a j / (L * a j + (σ k - σ j)) := ⟨_, rfl⟩
      have hq0 : 0 ≤ q := by rw [hq]; positivity
      rw [← hq] at hr ⊢
      have h7 : √(rr U (ψ τ) u) ≤ 10 * √q := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hq0]; linarith
      calc _ ≤ (99 * q) * (10 * √q) := mul_le_mul hr h7 (Real.sqrt_nonneg _) (by positivity)
        _ ≤ _ := by have := mul_nonneg hq0 (Real.sqrt_nonneg q); linarith
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have h2 := Finset.sum_range_reflect (fun j => a j / (L * a j + (σ k - σ j)) * √(a j / (L * a j + (σ k - σ j)))) (k + 1)
    simp only [show ∀ ν, k + 1 - 1 - ν = k - ν from fun ν => by omega] at h2
    rw [h2]
    exact (mul_le_mul_of_nonneg_left hk3 (by norm_num)).trans hEA

/-! ### What a good level gives -/

/-- The clock constant. -/
noncomputable def KN (U : Mon d ξ) (L N : ℝ) : ℝ := L * U.La (U.time N) + U.si (U.time N)

/-- The weights. -/
noncomputable def ee (U : Mon d ξ) (L N : ℝ) (ν : ℕ) : ℝ :=
  rr U (KN U L N) (U.time (N - ν)) * √(rr U (KN U L N) (U.time (N - ν))) + ((N - ν) ^ 2)⁻¹

/-- The smooth weight of a level. -/
noncomputable def oo (U : Mon d ξ) (L N : ℝ) (n : ℕ) (v : ℝ) : ℝ := om (ee U L N) n N v

structure Ctx (U : Mon d ξ) (L E : ℝ) (k₀ : ℕ) (N : ℝ) (n : ℕ) : Prop where
  lev : Lev U L E k₀ N n
  k1 : 1 ≤ k₀
  kη : U.v U.η₁ ≤ k₀
  La1 : ∀ t, (k₀ : ℝ) ≤ U.v t → U.La t ≤ 1
  L0 : 1760 ≤ L

variable {L E N : ℝ} {k₀ n : ℕ} (X : Ctx U L E k₀ N n)
include X

lemma Ctx.k1' : (1 : ℝ) ≤ k₀ := by exact_mod_cast X.k1

lemma Ctx.after {t : ℝ} (h : (k₀ : ℝ) ≤ U.v t) : U.η₁ ≤ t := U.v_strictMono.le_iff_le.1 (X.kη.trans h)

lemma Ctx.TT_N : TT U (KN U L N) (U.time N) = L * U.La (U.time N) := by rw [TT, KN]; ring

/-- The clock, up to two levels after `N`. -/
lemma Ctx.clock {t : ℝ} (h1 : (k₀ : ℝ) ≤ U.v t) (h2 : U.v t ≤ N + 2) :
    0 < TT U (KN U L N) t ∧ L * U.La t ≤ 110 * TT U (KN U L N) t ∧
      (N < U.v t → TT U (KN U L N) t ≤ L * U.La (U.time N) ∧ L * U.La (U.time N) ≤ 2 * TT U (KN U L N) t ∧ U.La t ≤ 55 * U.La (U.time N)) := by
  have hL := X.L0
  have ht := X.after h1
  have hLa := U.La_pos ht
  rcases le_or_gt (U.v t) N with h | h
  · have h3 := X.lev.rc t h1 h
    have h4 := mul_pos (by linarith : 0 < L) hLa
    change _ ≤ TT U (KN U L N) t at h3
    exact ⟨by linarith, by linarith, fun h5 => absurd h (not_le.2 h5)⟩
  · have hN : (k₀ : ℝ) ≤ U.v (U.time N) := by rw [U.v_time]; exact X.lev.N0.le
    have hN' := X.after hN
    have hNt : U.time N ≤ t := U.v_strictMono.le_iff_le.1 (by rw [U.v_time]; exact h.le)
    have hLN := U.La_pos hN'
    have e4 : Real.exp 4 ≤ 55 := by
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc _ ≤ (2.7182818286 : ℝ) ^ 4 := by gcongr; exact Real.exp_one_lt_d9.le
        _ ≤ 55 := by norm_num
    have up : ∀ r, U.time N ≤ r → r ≤ t → U.La r ≤ 55 * U.La (U.time N) := fun r r1 r2 => by
      refine (La_up hN' r1).trans (mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.2 ?_) e4) hLN.le)
      have := U.v_strictMono.monotone r2
      rw [U.v_time]; linarith
    have h5 := (si_sub hNt).1 up
    rw [U.v_time] at h5
    have h6 : 55 * U.La (U.time N) * (U.v t - N) ≤ 55 * U.La (U.time N) * 2 := by gcongr; linarith
    have h7 := U.si_mono hN' hNt
    have h8 := up t hNt le_rfl
    have h9 : 1760 * U.La (U.time N) ≤ L * U.La (U.time N) := by gcongr
    have e : TT U (KN U L N) t = L * U.La (U.time N) - (U.si t - U.si (U.time N)) := by rw [TT, KN]; ring
    have h10 := mul_le_mul_of_nonneg_left h8 (by linarith : 0 ≤ L)
    rw [e]
    exact ⟨by linarith, by linarith, fun _ => ⟨by linarith, by linarith, h8⟩⟩

lemma Ctx.rr_pos {t : ℝ} (h1 : (k₀ : ℝ) ≤ U.v t) (h2 : U.v t ≤ N + 2) : 0 < rr U (KN U L N) t :=
  div_pos (U.La_pos (X.after h1)) (X.clock h1 h2).1

lemma Ctx.rr_le {t : ℝ} (h1 : (k₀ : ℝ) ≤ U.v t) (h2 : U.v t ≤ N + 2) : rr U (KN U L N) t ≤ 110 / L := by
  have := X.L0
  rw [rr, div_le_div_iff₀ (X.clock h1 h2).1 (by linarith)]
  linarith [(X.clock h1 h2).2.1]

lemma Ctx.node {ν : ℕ} (hν : ν < n) : (k₀ : ℝ) < U.v (U.time (N - ν)) ∧ U.v (U.time (N - ν)) ≤ N + 2 := by
  rw [U.v_time]; have : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  exact ⟨X.lev.low ν hν, by linarith⟩

lemma Ctx.ee_pos {ν : ℕ} (hν : ν < n) : 0 < ee U L N ν := by
  have h1 := X.node hν
  have h2 := X.rr_pos h1.1.le h1.2
  have h3 := X.lev.low ν hν
  have h4 := X.k1'
  have : 0 < N - ν := by linarith
  unfold ee; positivity

lemma Ctx.n0 : 0 < n := by
  by_contra h
  have h1 := X.lev.all; have h2 := X.lev.N0
  rw [show n = 0 by omega] at h1; push_cast at h1; linarith

lemma Ctx.oo_pos (v : ℝ) : 0 < oo U L N n v :=
  lt_of_lt_of_le (mul_pos (X.ee_pos X.n0) (kk_pos _)) (om_ge (fun _ h => X.ee_pos h) X.n0 v)

/-- The weights are small. -/
lemma Ctx.oo_le (v : ℝ) : oo U L N n v ≤ 40 * (110 / L + 1 / k₀) := by
  have hL := X.L0
  have hk := X.k1'
  have h1 : ∀ ν ∈ range n, ee U L N ν * kk (v - (N - ν)) ≤ (110 / L + 1 / k₀) * kk (v - N + ν) := fun ν hν => by
    have hν := Finset.mem_range.1 hν
    rw [show v - (N - ν) = v - N + ν by ring]
    refine mul_le_mul_of_nonneg_right ?_ (kk_pos _).le
    have h2 := X.node hν
    have h3 := X.rr_le h2.1.le h2.2
    have h4 := X.rr_pos h2.1.le h2.2
    have h5 : 110 / L ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h6 : √(rr U (KN U L N) (U.time (N - ν))) ≤ 1 := Real.sqrt_le_one.2 (h3.trans h5)
    have h7 := X.lev.low ν hν
    have h8 : ((N - ν) ^ 2)⁻¹ ≤ 1 / k₀ := by
      rw [one_div]; refine inv_anti₀ (by linarith) ?_
      nlinarith
    unfold ee
    have := mul_le_mul h3 h6 (Real.sqrt_nonneg _) (by positivity)
    linarith
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_kk n (v - N)) (by positivity)

lemma Ctx.ee_sum : ∑ ν ∈ range n, ee U L N ν ≤ E + 2 := by
  unfold ee
  rw [sum_add_distrib]
  refine add_le_add X.lev.sum ?_
  have h1 : ∀ ν ∈ range n, ((N - ν) ^ 2)⁻¹ ≤ (((n - 1 - ν : ℕ) : ℝ) + 1) ^ (-2 : ℤ) := fun ν hν => by
    have hν := Finset.mem_range.1 hν
    have h2 := X.lev.low (n - 1) (by omega)
    have h3 := X.k1'
    rw [zpow_neg, zpow_ofNat]
    have e : ((n - 1 : ℕ) : ℝ) = ((n - 1 - ν : ℕ) : ℝ) + ν := by rw [← Nat.cast_add]; congr 1; omega
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  refine (sum_le_sum h1).trans ?_
  rw [Finset.sum_range_reflect (fun j => ((j : ℝ) + 1) ^ (-2 : ℤ)) n]
  have h4 : ∀ m : ℕ, ∑ j ∈ range (m + 1), ((j : ℝ) + 1) ^ (-2 : ℤ) ≤ 2 - 1 / (m + 1) := fun m => by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h2 : (((m + 1 : ℕ) : ℝ) + 1) ^ (-2 : ℤ) ≤ 1 / (m + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        push_cast
        rw [zpow_neg, zpow_ofNat, inv_eq_one_div, div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have h5 := h4 (n - 1)
  rw [show n - 1 + 1 = n by have := X.n0; omega] at h5
  exact h5.trans (by have : (0 : ℝ) ≤ 1 / (((n - 1 : ℕ) : ℝ) + 1) := by positivity
                     linarith)

/-- **The node of a level.** -/
lemma Ctx.near {t : ℝ} (h1 : (k₀ : ℝ) + 1 ≤ U.v t) (h2 : U.v t ≤ N + 2) : ∃ ν < n, |U.v t - (N - ν)| ≤ 2 ∧ (N < U.v t → ν = 0) ∧ N - ν ≤ U.v t ∧
    TT U (KN U L N) t ≤ TT U (KN U L N) (U.time (N - ν)) ∧ TT U (KN U L N) (U.time (N - ν)) ≤ 2 * TT U (KN U L N) t ∧
    U.La t ≤ 55 * U.La (U.time (N - ν)) := by
  have hc := X.clock (by linarith) h2
  rcases le_or_gt (U.v t) N with h | h
  · obtain ⟨ν, hν⟩ : ∃ ν, ν = ⌈N - U.v t⌉₊ := ⟨_, rfl⟩
    have a1 : N - U.v t ≤ ν := by rw [hν]; exact Nat.le_ceil _
    have a2 : (ν : ℝ) < N - U.v t + 1 := by rw [hν]; exact Nat.ceil_lt_add_one (by linarith)
    have hn : ν < n := by
      have := X.lev.all
      have : (ν : ℝ) < n := by linarith
      exact_mod_cast this
    have hu := X.lev.low ν hn
    have hut : U.time (N - ν) ≤ t := U.v_strictMono.le_iff_le.1 (by rw [U.v_time]; linarith)
    have hu1 := X.after (t := U.time (N - ν)) (by rw [U.v_time]; exact hu.le)
    have hTT : ∀ r, U.time (N - ν) ≤ r → r ≤ t → U.La r ≤ TT U (KN U L N) (U.time (N - ν)) / L := fun r r1 r2 => by
      have hr1 := U.v_strictMono.monotone r1
      have hr2 := U.v_strictMono.monotone r2
      rw [U.v_time] at hr1
      have := X.lev.rc r (by linarith) (by linarith)
      have h5 := U.si_mono hu1 r1
      rw [le_div_iff₀ (by linarith [X.L0])]
      simp only [TT, KN] at this ⊢; linarith
    have hL := X.L0
    have h6 := (si_sub hut).1 hTT
    rw [U.v_time] at h6
    have h7 : 0 ≤ TT U (KN U L N) (U.time (N - ν)) / L := (U.La_pos hu1).le.trans (hTT _ le_rfl hut)
    have h8 := mul_le_mul_of_nonneg_left (show U.v t - (N - ν) ≤ 1 by linarith) h7
    have h9 : TT U (KN U L N) (U.time (N - ν)) / L ≤ TT U (KN U L N) (U.time (N - ν)) / 2 := by
      have : 0 ≤ TT U (KN U L N) (U.time (N - ν)) := by
        rw [div_nonneg_iff] at h7; rcases h7 with h | h <;> linarith
      gcongr; linarith
    have e : TT U (KN U L N) t = TT U (KN U L N) (U.time (N - ν)) - (U.si t - U.si (U.time (N - ν))) := by simp only [TT]; ring
    have h10 := U.si_mono hu1 hut
    refine ⟨ν, hn, by rw [abs_le]; constructor <;> linarith, fun h' => absurd h (not_le.2 h'), by linarith, by linarith, by linarith, ?_⟩
    refine (La_up hu1 hut).trans (mul_le_mul_of_nonneg_right ?_ (U.La_pos hu1).le)
    rw [U.v_time]
    have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc _ ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
      _ ≤ (3 : ℝ) ^ 2 := by rw [e2]; gcongr; linarith [Real.exp_one_lt_d9]
      _ ≤ 55 := by norm_num
  · obtain ⟨b1, b2, b3⟩ := hc.2.2 h
    refine ⟨0, X.n0, ?_, fun _ => rfl, by push_cast; linarith, ?_, ?_, ?_⟩
    · push_cast; rw [abs_le]; constructor <;> linarith
    all_goals push_cast; rw [sub_zero]
    · rw [X.TT_N]; exact b1
    · rw [X.TT_N]; exact b2
    · exact b3

/-- The ratio is controlled by the weight. -/
lemma Ctx.rho {t : ℝ} (h1 : (k₀ : ℝ) + 1 ≤ U.v t) (h2 : U.v t ≤ N + 2) :
    rr U (KN U L N) t * √(rr U (KN U L N) t) ≤ 2420 * oo U L N n (U.v t) ∧ (U.v t ^ 2)⁻¹ ≤ 2 * oo U L N n (U.v t) := by
  obtain ⟨ν, hν, n1, -, n2, n3, n4, n5⟩ := X.near h1 h2
  have hu := X.lev.low ν hν
  have hk := X.k1'
  have hc := X.clock (by linarith) h2
  have hu1 := X.node hν
  have hc' := X.clock hu1.1.le hu1.2
  have hr0 := X.rr_pos hu1.1.le hu1.2
  have h3 := om_ge (e := ee U L N) (N := N) (fun _ h => X.ee_pos h) hν (U.v t)
  have h4 : 1 / 2 ≤ kk (U.v t - (N - ν)) := by
    refine le_trans ?_ (kk_exp _).2
    have : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    exact this.trans (Real.exp_le_exp.2 (by linarith))
  have he := X.ee_pos hν
  have h5 : ee U L N ν ≤ 2 * oo U L N n (U.v t) := by
    have := mul_le_mul_of_nonneg_left h4 he.le
    change _ ≤ oo U L N n (U.v t) at h3; linarith
  obtain ⟨q, hq⟩ : ∃ q, q = rr U (KN U L N) (U.time (N - ν)) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ hr0
  have h6 : rr U (KN U L N) t ≤ 110 * q := by
    rw [hq, rr, rr, ← mul_div_assoc, div_le_div_iff₀ hc.1 hc'.1]
    have := mul_le_mul n5 n4 hc'.1.le (by have := U.La_pos (X.after hu1.1.le); positivity)
    linarith
  have h7 : √(rr U (KN U L N) t) ≤ 11 * √q := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hq0.le]; linarith
  have e5 : ee U L N ν = q * √q + ((N - ν) ^ 2)⁻¹ := by rw [ee, ← hq]
  have p1 : 0 < N - ν := by linarith
  have p2 : 0 < ((N - ν) ^ 2)⁻¹ := by positivity
  have p3 : 0 < q * √q := by positivity
  constructor
  · calc _ ≤ (110 * q) * (11 * √q) := mul_le_mul h6 h7 (Real.sqrt_nonneg _) (by positivity)
      _ = 1210 * (q * √q) := by ring
      _ ≤ _ := by linarith
  · have : (U.v t ^ 2)⁻¹ ≤ ((N - ν) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ p1.le n2 2)
    linarith

end Level

/-- **The size of the main term.** -/
lemma main_term {ρ o l₀ a : ℝ} (hρ : 0 ≤ ρ) (ho : 0 < o) (ho1 : o ≤ 1) (h : ρ * √ρ ≤ 2420 * o) (hl : 0 ≤ l₀) (hl1 : √ρ * l₀ ^ 2 ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (ρ * (l₀ - Real.log o) + a * o) ^ 2 ≤ 10 ^ 17 * o := by
  obtain ⟨m, hm⟩ : ∃ m, m = -Real.log o := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; linarith [Real.log_nonpos ho.le ho1]
  have eo : o = Real.exp (-m) := by rw [hm, neg_neg, Real.exp_log ho]
  have h1 : (ρ * l₀) ^ 2 ≤ 2420 * o := by
    have e : (ρ * l₀) ^ 2 = (ρ * √ρ) * (√ρ * l₀ ^ 2) := by
      have := Real.mul_self_sqrt hρ; linear_combination (-ρ * l₀ ^ 2) * this
    rw [e]; exact (mul_le_of_le_one_right (by positivity) hl1).trans h
  have h2 : (ρ * m) ^ 2 ≤ 3 * 10 ^ 16 * o := by
    have h3 : ρ ^ 3 ≤ 2420 ^ 2 * o ^ 2 := by
      have e : ρ ^ 3 = (ρ * √ρ) ^ 2 := by have := Real.sq_sqrt hρ; linear_combination (-ρ ^ 2) * this
      rw [e, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h 2
    have h4 : o * m ^ 6 ≤ 720 := by
      have h5 := Real.pow_div_factorial_le_exp m hm0 6
      rw [eo, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos m)]
      rw [div_le_iff₀ (by positivity)] at h5
      norm_num [Nat.factorial] at h5; linarith
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    calc ((ρ * m) ^ 2) ^ 3 = (ρ ^ 3) ^ 2 * m ^ 6 := by ring
      _ ≤ (2420 ^ 2 * o ^ 2) ^ 2 * m ^ 6 := by gcongr
      _ = 2420 ^ 4 * o ^ 3 * (o * m ^ 6) := by ring
      _ ≤ 2420 ^ 4 * o ^ 3 * 720 := by gcongr
      _ ≤ _ := by rw [mul_pow]; have : 0 < o ^ 3 := by positivity
                  nlinarith
  have h3 : (a * o) ^ 2 ≤ o := by
    have : a * o ≤ o := mul_le_of_le_one_left ho.le ha1
    have h4 : 0 ≤ a * o := by positivity
    nlinarith
  rw [show l₀ - Real.log o = l₀ + m by rw [hm]; ring]
  have h5 : (ρ * (l₀ + m) + a * o) ^ 2 ≤ 3 * ((ρ * l₀) ^ 2 + (ρ * m) ^ 2 + (a * o) ^ 2) := by
    nlinarith [sq_nonneg (ρ * l₀ - ρ * m), sq_nonneg (ρ * l₀ - a * o), sq_nonneg (ρ * m - a * o)]
  linarith

end UniverseBirth.Sel
