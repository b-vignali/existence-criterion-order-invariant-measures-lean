/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthRank2
public import UniverseBirth.NoPeaks.NoBirthFlux

/-!
# One big step, in a finite order
-/

@[expose] public section

open Finset MeasureTheory

namespace UniverseBirth

open UniverseBirth.LinearExtension UniverseBirth.OrderPolytope Classical

namespace Big

variable {α : Type*} [Fintype α] [PartialOrder α]

/-- The first `k` letters. -/
noncomputable def fst {n : ℕ} (k : ℕ) (w : Fin n → α) : Finset α := (univ.filter fun i : Fin n => (i : ℕ) < k).image w

lemma mem_fst {n k : ℕ} {w : Fin n → α} {x : α} : x ∈ fst k w ↔ ∃ i : Fin n, (i : ℕ) < k ∧ w i = x := by simp [fst]

lemma count_fst {k l : ℕ} {D A : Finset α} (hD : #D = k + l) (hA : A ∈ lows D) (hAk : #A = k) :
    (#((LX (k + l) D).filter fun w => fst k w = A) : ℝ) = (k.factorial * l.factorial) * (vo A * vo (D \ A)) := by
  have h := count_split hD {u | Set.range u = (A : Set α)}
  have hA' := mem_lows.1 hA
  have e1 : ∀ A' ∈ D.powerset.filter (fun A => RelLower A D ∧ #A = k), A' ≠ A →
      (LinExt k A' ∩ {u | Set.range u = (A : Set α)}).ncard * (LinExt l (D \ A')).ncard = 0 := by
    intro A' _ hne
    have : LinExt k A' ∩ {u | Set.range u = (A : Set α)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun u hu => hne ?_
      exact coe_injective (hu.1.2.1.symm.trans hu.2)
    rw [this]; simp
  have hm : A ∈ D.powerset.filter (fun A => RelLower A D ∧ #A = k) := by
    have := lows_card (α := α) (D := D) (k := k)
    rw [this]; exact mem_filter.2 ⟨hA, hAk⟩
  rw [sum_eq_single_of_mem A hm e1] at h
  have e2 : LinExt k A ∩ {u | Set.range u = (A : Set α)} = LinExt k A := Set.inter_eq_left.2 fun u hu => hu.2.1
  rw [e2] at h
  have e3 : LinExt (k + l) D ∩ {w | (fun i => w (Fin.castAdd l i)) ∈ {u : Fin k → α | Set.range u = (A : Set α)}} =
      (((LX (k + l) D).filter fun w => fst k w = A : Finset _) : Set (Fin (k + l) → α)) := by
    ext w
    have h1 : w ∈ LinExt (k + l) D ↔ w ∈ LX (k + l) D := by
      rw [mem_LX, ← coe_inj (s₁ := univ.image w), coe_image, coe_univ, Set.image_univ]; rfl
    have h2 : Set.range (fun i => w (Fin.castAdd l i)) = (fst k w : Set α) := by
      ext x
      rw [mem_coe, mem_fst]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨Fin.castAdd l i, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    rw [mem_coe, mem_filter, ← h1, ← coe_inj, ← h2]; rfl
  rw [e3, Set.ncard_coe_finset] at h
  have := card_sdiff_add_card_eq_card hA'.1
  rw [h, Nat.cast_mul, ncard_LinExt_vo A hAk, ncard_LinExt_vo (D \ A) (m := l) (by omega)]; ring

/-- **Selection** of a down-set of `k` elements, from the good words. -/
lemma select {n k : ℕ} {D : Finset α} (hD : #D = n) (hk0 : 0 < k) (hk : k ≤ n) {Γ : Finset (Fin n → α)} {ε : ℝ}
    (hΓ : (#(LX n D \ Γ) : ℝ) ≤ ε * #(LX n D)) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (B : Set α) :
    ∃ w ∈ LX n D, w ∈ Γ ∧ fst k w ∈ lows D ∧ #(fst k w) = k ∧ massIn D B ≤ massIn (fst k w) B + 2 * ε := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  set J := (lows D).filter fun A => #A = k
  set N : Finset α → ℝ := fun A => #((LX (k + l) D).filter fun w => fst k w = A)
  set f : ℝ := (k.factorial : ℝ) * l.factorial
  have hN : ∀ A ∈ J, N A = f * (vo A * vo (D \ A)) := fun A hA =>
    count_fst hD (mem_filter.1 hA).1 (mem_filter.1 hA).2
  have hT : ∑ A ∈ J, N A = #(LX (k + l) D) := by
    rw [sum_congr rfl hN, ← mul_sum, sum_lows_card (by omega), hD, card_LX D hD, choose_real]
    simp only [f]; field_simp
  have hS : ∑ A ∈ J, N A * massIn A B = #(LX (k + l) D) * massIn D B := by
    rw [sum_congr rfl fun A hA => by rw [hN A hA, mul_assoc], ← mul_sum, sum_lows_massIn hk0 (by omega), hD, card_LX D hD,
      choose_real]
    simp only [f]; field_simp
  have hn0 : (0 : ℝ) < #(LX (k + l) D) := by exact_mod_cast card_LX_pos hD
  set G := J.filter fun A => ∃ w ∈ LX (k + l) D, w ∈ Γ ∧ fst k w = A
  set H := J.filter fun A => ¬ ∃ w ∈ LX (k + l) D, w ∈ Γ ∧ fst k w = A
  have hN0 : ∀ A, 0 ≤ N A := fun A => Nat.cast_nonneg _
  have hH : ∑ A ∈ H, N A ≤ ε * #(LX (k + l) D) := by
    refine le_trans ?_ hΓ
    simp only [N]
    rw [← Nat.cast_sum, Nat.cast_le, ← card_biUnion]
    · refine card_le_card fun w hw => ?_
      obtain ⟨A, hA, hw⟩ := mem_biUnion.1 hw
      obtain ⟨hw, hwA⟩ := mem_filter.1 hw
      exact mem_sdiff.2 ⟨hw, fun h => (mem_filter.1 hA).2 ⟨w, hw, h, hwA⟩⟩
    · intro A _ A' _ hne
      rw [Function.onFun, disjoint_left]
      exact fun w h h' => hne ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2)
  have hsp : ∑ A ∈ G, N A + ∑ A ∈ H, N A = #(LX (k + l) D) := by rw [← hT]; exact sum_filter_add_sum_filter_not _ _ _
  have hsp' : ∑ A ∈ G, N A * massIn A B + ∑ A ∈ H, N A * massIn A B = #(LX (k + l) D) * massIn D B := by
    rw [← hS]; exact sum_filter_add_sum_filter_not _ _ _
  by_contra hcon
  push Not at hcon
  have h1 : ∑ A ∈ G, N A * massIn A B ≤ (∑ A ∈ G, N A) * (massIn D B - 2 * ε) := by
    rw [sum_mul]
    refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_ (hN0 A)
    obtain ⟨hA, w, hw, hwΓ, rfl⟩ := mem_filter.1 hA
    have := hcon w hw hwΓ (mem_filter.1 hA).1 (mem_filter.1 hA).2
    linarith
  have h2 : ∑ A ∈ H, N A * massIn A B ≤ ∑ A ∈ H, N A := sum_le_sum fun A _ =>
    mul_le_of_le_one_right (hN0 A) (massIn_le_one' A B)
  have hm0 := massIn_nonneg' D B
  have hg : 3 / 4 * (#(LX (k + l) D) : ℝ) ≤ ∑ A ∈ G, N A := by nlinarith
  nlinarith [mul_nonneg (sum_nonneg fun A (_ : A ∈ H) => hN0 A) hm0, mul_pos hε0 hn0, mul_le_mul_of_nonneg_left hg hε0.le]

lemma rk_le {n : ℕ} {w : Fin n → α} {C : Finset α} {i : Fin n} (h : w i ∈ C) : Flux.rk w C ≤ i + 1 := Nat.sInf_le ⟨i, h, rfl⟩

lemma rk_eq {n : ℕ} {w : Fin n → α} {C : Finset α} (h : ∃ i, w i ∈ C) : ∃ i : Fin n, w i ∈ C ∧ Flux.rk w C = i + 1 := by
  obtain ⟨i, hi⟩ := h
  exact Nat.sInf_mem (s := {r | ∃ i : Fin n, w i ∈ C ∧ r = i + 1}) ⟨_, i, hi, rfl⟩

/-- The elements under a letter come before. -/
lemma card_le_pos {n : ℕ} {D B : Finset α} {w : Fin n → α} (hw : w ∈ LX n D) (hB : B ⊆ D) {i : Fin n} (h : ∀ b ∈ B, b < w i) :
    #B ≤ i := by
  have hw := mem_LX.1 hw
  have : #B ≤ #((Finset.Iio i).image w) := card_le_card fun b hb => by
    have h1 := hB hb
    rw [← hw.2.1] at h1
    obtain ⟨j, -, rfl⟩ := mem_image.1 h1
    exact mem_image_of_mem _ (Finset.mem_Iio.2 (hw.2.2 _ _ (h _ hb)))
  simpa using this.trans card_image_le

variable {ι : Type*} [Fintype ι]

/-- The admissible patterns of the first arrivals. -/
def Adm (B : ι → Finset α) (n : ℕ) (K : ℝ) (lam : ι → ℕ) : Prop :=
  (∀ q, lam q ≤ Nat.log 2 n) ∧ ∑ q, (#(B q) : ℝ) / 2 ^ lam q ≤ 2 * K

/-- **One big step.** -/
theorem bigStep {n k m a : ℕ} {D S Q : Finset α} (hD : #D = n) (hk : k ≤ n) (hm : 0 < m)
    (hQD : Q ⊆ D) (hQS : Q ⊆ S) (hup : ∀ x ∈ S, x ∈ D → ∀ y ∈ D, x ≤ y → y ∈ S)
    (hlow : ∀ x ∈ D, x ∈ S → ∀ y ∈ S, y ≤ x → y ∈ D) {B C : ι → Finset α}
    (hC : ∀ q, (C q).Nonempty) (hCQ : ∀ q, C q ⊆ Q) (hcov : ∀ z ∈ Q, ∃ q, z ∈ C q) (hBD : ∀ q, B q ⊆ D)
    (hBk : ∀ q, k ≤ #(B q)) (hBC : ∀ q, ∀ b ∈ B q, ∀ c ∈ C q, b < c)
    (hB : ∀ q q', q ≠ q' → ∀ b ∈ B q, ∀ b' ∈ B q', ¬ b ≤ b')
    {K : ℝ} (hK : 0 < K) {c : ℕ → ℕ} (hk1 : 64 * (Nat.log 2 n + 2) ≤ k) (ham : a ≤ m) (ha : (2 * k : ℝ) ≤ n * (a / m))
    (hc : ∀ j, k < 2 ^ (j + 1) → j ≤ Nat.log 2 n → c j ≤ m ∧ (n : ℝ) * (c j / m) ≤ ((2 ^ j - 1 : ℕ) : ℝ) / 2)
    {κ : (ι → ℕ) → α → ℕ} (hκm : ∀ lam z, κ lam z + 1 ≤ m)
    (hκ : ∀ lam, Adm B n K lam → ∀ z ∈ Q, ∃ q, z ∈ C q ∧ κ lam z = c (lam q))
    {W : (ι → ℕ) → α → ℝ} {θ ε : ℝ} (hε : 0 ≤ ε) (hpos : ∀ lam, Adm B n K lam → 0 < Rank.vG S Q (κ lam) m)
    (hbad : ∀ lam, Adm B n K lam → ∀ x ∈ S, x ∉ Q → x ∈ D → θ < W lam x →
      Rank.vS S Q (κ lam) m x a ≤ ε * Rank.vG S Q (κ lam) m)
    (hsm : 1 / K + 2 * ε * (n * (Nat.log 2 n + 1 : ℝ) ^ Fintype.card ι) ≤ 1 / 4) (Y : Set α) :
    ∃ A ∈ lows D, #A = k ∧ Disjoint A Q ∧ (∃ lam, Adm B n K lam ∧ ∀ x ∈ A, x ∈ S → W lam x ≤ θ) ∧
      massIn D Y ≤ massIn A Y + 2 * (1 / K + 2 * ε * (n * (Nat.log 2 n + 1 : ℝ) ^ Fintype.card ι)) := by
  have hk0 : 0 < k := by omega
  have hn0 : (0 : ℝ) < #(LX n D) := by exact_mod_cast card_LX_pos hD
  set L := Nat.log 2 n with hL
  set lamO : (Fin n → α) → ι → ℕ := fun w q => Nat.log 2 (Flux.rk w (C q))
  have hal : ∀ w ∈ LX n D, ∀ q, ∃ i : Fin n, w i ∈ C q ∧ Flux.rk w (C q) = i + 1 ∧ k ≤ i := by
    intro w hw q
    obtain ⟨x, hx⟩ := hC q
    have h1 := hQD (hCQ q hx)
    rw [← (mem_LX.1 hw).2.1] at h1
    obtain ⟨j, -, rfl⟩ := mem_image.1 h1
    obtain ⟨i, hi, he⟩ := rk_eq ⟨j, hx⟩
    exact ⟨i, hi, he, (hBk q).trans (card_le_pos hw (hBD q) fun b hb => hBC q b hb _ hi)⟩
  have hlo : ∀ w ∈ LX n D, ∀ q, 2 ^ lamO w q ≤ Flux.rk w (C q) ∧ Flux.rk w (C q) < 2 ^ (lamO w q + 1) ∧ lamO w q ≤ L := by
    intro w hw q
    obtain ⟨i, -, he, -⟩ := hal w hw q
    refine ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _, Nat.log_mono_right ?_⟩
    rw [he]; exact i.2
  -- the words with a large mass
  set B1 := (LX n D).filter fun w => K * k < Flux.ms univ B C k w
  have hms0 : ∀ w : Fin n → α, 0 ≤ Flux.ms univ B C k w := fun w => sum_nonneg fun q _ => by positivity
  have hB1 : (#B1 : ℝ) ≤ 1 / K * #(LX n D) := by
    have h := Flux.flux (s := (univ : Finset ι)) (B := B) (C := C) (k := k) (by omega) (D := D) (fun q _ => hBD q) (fun q _ => hBC q)
      (fun q _ q' _ => hB q q') hk (I := D) hD ⟨subset_rfl, fun _ _ y hy _ => hy⟩
    have h1 : (#B1 : ℝ) * (K * k) ≤ ∑ w ∈ LX n D, Flux.ms univ B C k w := by
      rw [← nsmul_eq_mul]
      exact (card_nsmul_le_sum B1 _ _ fun w hw => (mem_filter.1 hw).2.le).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => hms0 w)
    have h2 : 0 ≤ (#(LX n D) : ℝ) * (#(Flux.fre univ B C D) * ((k : ℝ) / n)) := by positivity
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hK]
    refine le_of_mul_le_mul_right ?_ hk0'
    linarith
  have hadm : ∀ w ∈ LX n D, w ∉ B1 → Adm B n K (lamO w) := by
    intro w hw hwB
    refine ⟨fun q => (hlo w hw q).2.2, ?_⟩
    have h1 : Flux.ms univ B C k w ≤ K * k := not_lt.1 fun h => hwB (mem_filter.2 ⟨hw, h⟩)
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    have h2 : (∑ q, (#(B q) : ℝ) / 2 ^ lamO w q) * (k / 2) ≤ Flux.ms univ B C k w := by
      have e : (univ.filter fun q : ι => ∃ i, w i ∈ C q) = univ := filter_true_of_mem fun q _ => by
        obtain ⟨i, hi, -⟩ := hal w hw q; exact ⟨i, hi⟩
      rw [Flux.ms, e, sum_mul]
      refine sum_le_sum fun q _ => ?_
      obtain ⟨i, -, he, hi⟩ := hal w hw q
      have h3 : ((max k (Flux.rk w (C q)) : ℕ) : ℝ) ≤ 2 ^ lamO w q * 2 := by
        rw [max_eq_right (by omega)]
        have := (hlo w hw q).2.1.le
        rw [pow_succ] at this
        exact_mod_cast this
      have h4 : 0 < ((max k (Flux.rk w (C q)) : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le hk0 (le_max_left _ _)
      calc (#(B q) : ℝ) / 2 ^ lamO w q * (k / 2) = #(B q) * (k / (2 ^ lamO w q * 2)) := by field_simp
        _ ≤ _ := by gcongr
    refine le_of_mul_le_mul_right (h2.trans (h1.trans (le_of_eq ?_))) (by positivity : (0 : ℝ) < k / 2)
    ring
  -- the words with a bad element
  set Pt : Finset (ι → ℕ) := Fintype.piFinset fun _ => range (L + 1)
  set P : (ι → ℕ) → α → Finset (Fin n → α) := fun lam x =>
    if Adm B n K lam ∧ x ∈ S ∧ θ < W lam x then (LX n D).filter fun w => lamO w = lam ∧ x ∈ fst k w else ∅
  have hP : ∀ lam, ∀ x ∈ D, (#(P lam x) : ℝ) ≤ 2 * ε * #(LX n D) := by
    intro lam x hx
    simp only [P]
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := h
      by_cases hxQ : x ∈ Q
      · have : (LX n D).filter (fun w => lamO w = lam ∧ x ∈ fst k w) = ∅ := by
          refine eq_empty_of_forall_notMem fun w hw => ?_
          obtain ⟨hw', -, hw2⟩ := mem_filter.1 hw
          obtain ⟨i, hi, he⟩ := mem_fst.1 hw2
          obtain ⟨q, hq⟩ := hcov _ hxQ
          rw [← he] at hq
          have := (hBk q).trans (card_le_pos hw' (hBD q) fun b hb => hBC q b hb _ hq)
          omega
        rw [this]; simp; positivity
      have key := Rank.rank_vol (Q := Q) (k := κ lam) (n := n) (k₀ := k) (m := m) (a := a) (L := L + 1) hm (D := D) (E := D ∩ S) (S := S)
        hD inter_subset_left (fun y hy z hz hyz => mem_inter.2 ⟨hz, hup y (mem_inter.1 hy).2 (mem_inter.1 hy).1 z hz hyz⟩)
        inter_subset_right (fun y hy z hz hyz => mem_inter.2 ⟨hlow y (mem_inter.1 hy).1 (mem_inter.1 hy).2 z hz hyz, hz⟩)
        (subset_inter hQD hQS) (x := x) (mem_inter.2 ⟨hx, h2⟩) (by omega) ham ha (hκm lam)
        (((range (L + 1)).filter fun j => k < 2 ^ (j + 1)).image fun j => (c j, 2 ^ j - 1))
        (card_image_le.trans ((card_filter_le _ _).trans (card_range _).le))
        (fun p hp => by
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
          obtain ⟨hj, hj'⟩ := mem_filter.1 hj
          obtain ⟨u1, u2⟩ := hc j hj' (Nat.lt_succ_iff.1 (mem_range.1 hj))
          refine ⟨u1, u2, ?_⟩
          rw [pow_succ] at hj'
          dsimp only
          omega)
        ((LX n D).filter fun w => lamO w = lam ∧ x ∈ fst k w) (filter_subset _ _)
        (fun w hw i hi => by
          obtain ⟨hw, -, hw2⟩ := mem_filter.1 hw
          obtain ⟨i', hi', he⟩ := mem_fst.1 hw2
          rwa [(mem_LX.1 hw).1 (hi.trans he.symm)])
        (fun w hw i hi => by
          obtain ⟨hw, hw1, -⟩ := mem_filter.1 hw
          obtain ⟨q, hq, he⟩ := hκ lam h1 _ hi
          obtain ⟨v1, v2, v3⟩ := hlo w hw q
          obtain ⟨i', -, he', hi'⟩ := hal w hw q
          rw [hw1] at v1 v2 v3
          refine ⟨2 ^ lam q - 1, mem_image.2 ⟨lam q, mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩, by rw [he]⟩, ?_⟩
          have := rk_le hq
          omega)
      have hv := hpos lam h1
      have hb := mul_le_mul_of_nonneg_left (hbad lam h1 x h2 hxQ hx h3) hn0.le
      refine le_of_mul_le_mul_right ?_ hv
      have : 0 ≤ (#(LX n D) : ℝ) * (ε * Rank.vG S Q (κ lam) m) := by positivity
      linarith
    · rw [card_empty]; push_cast; positivity
  set B2 := Pt.biUnion fun lam => D.biUnion fun x => P lam x
  have hB2 : (#B2 : ℝ) ≤ 2 * ε * (n * (L + 1 : ℝ) ^ Fintype.card ι) * #(LX n D) := by
    have h1 : (#B2 : ℝ) ≤ ∑ lam ∈ Pt, ∑ x ∈ D, (#(P lam x) : ℝ) := by
      exact_mod_cast card_biUnion_le.trans (sum_le_sum fun lam _ => card_biUnion_le)
    refine h1.trans ((sum_le_sum fun lam _ => sum_le_sum fun x hx => hP lam x hx).trans (le_of_eq ?_))
    have : (#Pt : ℝ) = (L + 1 : ℝ) ^ Fintype.card ι := by
      simp only [Pt, Fintype.card_piFinset, card_range, prod_const, card_univ]; push_cast; rfl
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hD, this]; ring
  obtain ⟨w, hw, hwΓ, hA1, hA2, hA3⟩ := select hD hk0 hk (Γ := LX n D \ (B1 ∪ B2))
    (ε := 1 / K + 2 * ε * (n * (L + 1 : ℝ) ^ Fintype.card ι)) (by
      have : LX n D \ (LX n D \ (B1 ∪ B2)) ⊆ B1 ∪ B2 := fun w hw => by
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
        by_contra h
        exact h2 (mem_sdiff.2 ⟨h1, h⟩)
      have h2 : (#(LX n D \ (LX n D \ (B1 ∪ B2))) : ℝ) ≤ #B1 + #B2 := by
        exact_mod_cast (card_le_card this).trans (card_union_le _ _)
      linarith) (by positivity) hsm Y
  have hwn := (mem_sdiff.1 hwΓ).2
  have hw1 : w ∉ B1 := fun h => hwn (mem_union_left _ h)
  have hw2 : w ∉ B2 := fun h => hwn (mem_union_right _ h)
  have had := hadm w hw hw1
  refine ⟨fst k w, hA1, hA2, ?_, ⟨lamO w, had, fun x hx hxS => ?_⟩, hA3⟩
  · rw [disjoint_left]
    intro x hx hxQ
    obtain ⟨i, hi, rfl⟩ := mem_fst.1 hx
    obtain ⟨q, hq⟩ := hcov _ hxQ
    have := (hBk q).trans (card_le_pos hw (hBD q) fun b hb => hBC q b hb _ hq)
    omega
  · by_contra hcon
    refine hw2 (mem_biUnion.2 ⟨lamO w, Fintype.mem_piFinset.2 fun q => mem_range.2 (Nat.lt_succ_of_le (had.1 q)),
      mem_biUnion.2 ⟨x, (mem_lows.1 hA1).1 hx, ?_⟩⟩)
    simp only [P]
    rw [if_pos ⟨had, hxS, not_le.1 hcon⟩]
    exact mem_filter.2 ⟨hw, rfl, hx⟩

end Big

end UniverseBirth
