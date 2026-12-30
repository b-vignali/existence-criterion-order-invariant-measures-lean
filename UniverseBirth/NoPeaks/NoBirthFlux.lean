/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.FirstElements

/-!
# The mass of the first arrivals

In a uniform linear extension of a finite order `I`, the last element is in a given down-set `A` with a
probability at most `|A| / |I|`. The proof exchanges the last two elements. As a consequence, if the sets
`B q` are under the sets `C q`, and if no element of `B q` is under an element of `B q'`, the sum of the
numbers `|B q| k / r q`, where `r q ≥ k` is the rank of the first element of `C q`, is at most `k` on average.
-/

@[expose] public section

open Finset

namespace UniverseBirth

open Classical UniverseBirth.LinearExtension

namespace Flux

variable {α : Type*} [Fintype α] [PartialOrder α]

lemma mem_LX' {j : ℕ} {I : Finset α} {w : Fin j → α} : w ∈ LX j I ↔
    Function.Injective w ∧ (∀ x, x ∈ I ↔ ∃ i, w i = x) ∧ ∀ a b, w a < w b → a < b := by
  rw [mem_LX]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  rw [Finset.ext_iff]; simp only [mem_image, mem_univ, true_and]
  exact forall_congr' fun x => by tauto

/-- The maximal elements. -/
noncomputable def mx (I : Finset α) : Finset α := I.filter fun x => ∀ y ∈ I, ¬ x < y

/-- The last element is removed. -/
lemma sum_snoc {j : ℕ} (I : Finset α) (F : (Fin (j + 1) → α) → ℝ) :
    ∑ w ∈ LX (j + 1) I, F w = ∑ x ∈ mx I, ∑ w ∈ LX j (I.erase x), F (Fin.snoc w x) := by
  rw [sum_sigma']
  symm
  refine sum_bij' (fun p _ => (Fin.snoc p.2 p.1 : Fin (j + 1) → α)) (fun w _ => ⟨w (Fin.last j), Fin.init w⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, w⟩ h
    obtain ⟨hx, hw⟩ := mem_sigma.1 h
    obtain ⟨hxI, hm⟩ := mem_filter.1 hx
    obtain ⟨h1, h2, h3⟩ := mem_LX'.1 hw
    have hne : ∀ i, w i ≠ x := fun i hi => (mem_erase.1 ((h2 (w i)).2 ⟨i, rfl⟩)).1 hi
    have hI : ∀ i, w i ∈ I := fun i => (mem_erase.1 ((h2 (w i)).2 ⟨i, rfl⟩)).2
    refine mem_LX'.2 ⟨?_, fun y => ?_, ?_⟩
    · rw [Fin.snoc_injective_iff]
      exact ⟨h1, fun ⟨i, hi⟩ => hne i hi⟩
    · rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      by_cases hy : y = x
      · subst hy; exact ⟨fun _ => Or.inr rfl, fun _ => hxI⟩
      · rw [← h2 y, mem_erase]
        exact ⟨fun h => Or.inl ⟨hy, h⟩, fun h => h.elim (·.2) fun h => absurd h.symm hy⟩
    · intro a b
      refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
      · intro h; exact absurd h (lt_irrefl _)
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]; intro h; exact absurd h (hm _ (hI b))
      · intro _; exact Fin.castSucc_lt_last a
      · simp only [Fin.snoc_castSucc]; intro h; exact Fin.castSucc_lt_castSucc_iff.2 (h3 _ _ h)
  · intro w hw
    obtain ⟨h1, h2, h3⟩ := mem_LX'.1 hw
    refine mem_sigma.2 ⟨mem_filter.2 ⟨(h2 _).2 ⟨_, rfl⟩, fun y hy h => ?_⟩, mem_LX'.2 ⟨fun a b h => ?_, fun y => ?_, fun a b h => ?_⟩⟩
    · obtain ⟨i, rfl⟩ := (h2 y).1 hy
      exact absurd (h3 _ _ h) (not_lt.2 (Fin.le_last i))
    · exact Fin.castSucc_injective _ (h1 h)
    · change y ∈ I.erase (w (Fin.last j)) ↔ ∃ i : Fin j, w (Fin.castSucc i) = y
      rw [mem_erase, h2 y, Fin.exists_fin_succ']
      constructor
      · rintro ⟨h, h' | h'⟩
        · exact h'
        · exact absurd h'.symm h
      · rintro ⟨i, rfl⟩
        exact ⟨fun h => absurd (h1 h) (Fin.castSucc_lt_last i).ne, Or.inl ⟨i, rfl⟩⟩
    · exact Fin.castSucc_lt_castSucc_iff.1 (h3 _ _ h)
  · rintro ⟨x, w⟩ _
    simp
  · intro w _
    exact Fin.snoc_init_self w
  · intro _ _; rfl

lemma card_snoc {j : ℕ} (I : Finset α) : (#(LX (j + 1) I) : ℝ) = ∑ x ∈ mx I, (#(LX j (I.erase x)) : ℝ) := by
  have := sum_snoc (j := j) I fun _ => 1
  simpa using this

lemma card_LX_pos' {I : Finset α} {j : ℕ} (h : #I = j) : (0 : ℝ) < #(LX j I) := by
  rw [card_LX I h]; exact mul_pos (by positivity) (vo_pos I)

/-- **The last element is rarely in a small down-set.** -/
theorem last_le (j : ℕ) : ∀ {I A : Finset α}, #I = j + 1 → A ⊆ I → (∀ x ∈ A, ∀ y ∈ I, y ≤ x → y ∈ A) →
    ((j : ℝ) + 1) * ∑ w ∈ LX (j + 1) I, (if w (Fin.last j) ∈ A then (1 : ℝ) else 0) ≤ #A * #(LX (j + 1) I) := by
  induction j with
  | zero =>
    intro I A _ _ _
    rcases A.eq_empty_or_nonempty with rfl | h
    · simp
    · have h1 : (1 : ℝ) ≤ #A := by exact_mod_cast h.card_pos
      have h2 : ∑ w ∈ LX (0 + 1) I, (if w (Fin.last 0) ∈ A then (1 : ℝ) else 0) ≤ #(LX (0 + 1) I) := by
        refine (sum_le_sum fun w _ => ?_).trans (le_of_eq (by rw [sum_const, nsmul_eq_mul, mul_one]))
        split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ #(LX (0 + 1) I) := Nat.cast_nonneg _
      push_cast; rw [zero_add, one_mul]; exact h2.trans (le_mul_of_one_le_left h3 h1)
  | succ j ih =>
    intro I A hI hAI hA
    set N := ∑ w ∈ LX (j + 1 + 1) I, (if w (Fin.last (j + 1)) ∈ A then (1 : ℝ) else 0)
    set T := ∑ w ∈ LX (j + 1 + 1) I, (if w (Fin.castSucc (Fin.last j)) ∈ A then (1 : ℝ) else 0)
    have h1 : ((j : ℝ) + 1) * T ≤ #A * #(LX (j + 1 + 1) I) - N := by
      have e1 : T = ∑ x ∈ mx I, ∑ w ∈ LX (j + 1) (I.erase x), (if w (Fin.last j) ∈ A.erase x then (1 : ℝ) else 0) := by
        simp only [T]; rw [sum_snoc]
        refine sum_congr rfl fun x _ => sum_congr rfl fun w hw => ?_
        have : w (Fin.last j) ≠ x := (mem_erase.1 (((mem_LX'.1 hw).2.1 _).2 ⟨_, rfl⟩)).1
        simp only [Fin.snoc_castSucc, mem_erase, this, ne_eq, not_false_eq_true, true_and]
      have e2 : N = ∑ x ∈ mx I, (if x ∈ A then (1 : ℝ) else 0) * #(LX (j + 1) (I.erase x)) := by
        simp only [N]; rw [sum_snoc]
        refine sum_congr rfl fun x _ => ?_
        simp only [Fin.snoc_last, sum_const, nsmul_eq_mul]; ring
      rw [e1, e2, card_snoc, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun x hx => ?_
      have hxI := (mem_filter.1 hx).1
      refine (ih (by rw [card_erase_of_mem hxI, hI]; rfl) (erase_subset_erase x hAI) ?_).trans (le_of_eq ?_)
      · intro a ha b hb hba
        exact mem_erase.2 ⟨(mem_erase.1 hb).1, hA a (mem_erase.1 ha).2 b (mem_erase.1 hb).2 hba⟩
      · by_cases h : x ∈ A
        · have : (#(A.erase x) : ℝ) = #A - 1 := by
            rw [card_erase_of_mem h, Nat.cast_sub (card_pos.2 ⟨x, h⟩)]; simp
          rw [this]; simp only [h, ite_true]; ring
        · rw [erase_eq_of_notMem h]; simp only [h, ite_false]; ring
    have h2 : N ≤ T := by
      simp only [N, T]
      rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
      norm_cast
      let σ := Equiv.swap (Fin.castSucc (Fin.last j)) (Fin.last (j + 1))
      let P := (LX (j + 1 + 1) I).filter fun w => w (Fin.last (j + 1)) ∈ A
      let R := (LX (j + 1 + 1) I).filter fun w => w (Fin.castSucc (Fin.last j)) ∈ A
      change #P ≤ #R
      have k1 : #(P \ R) ≤ #(R \ P) := by
        refine card_le_card_of_injOn (fun w => w ∘ σ) ?_ ?_
        · intro w hw
          obtain ⟨hP, hR⟩ := mem_sdiff.1 (mem_coe.1 hw)
          obtain ⟨hw, hP⟩ := mem_filter.1 hP
          have hR : w (Fin.castSucc (Fin.last j)) ∉ A := fun h => hR (mem_filter.2 ⟨hw, h⟩)
          obtain ⟨a1, a2, a3⟩ := mem_LX'.1 hw
          have s1 : σ (Fin.castSucc (Fin.last j)) = Fin.last (j + 1) := Equiv.swap_apply_left _ _
          have s2 : σ (Fin.last (j + 1)) = Fin.castSucc (Fin.last j) := Equiv.swap_apply_right _ _
          have hn : ¬ w (Fin.castSucc (Fin.last j)) < w (Fin.last (j + 1)) := fun h =>
            hR (hA _ hP _ ((a2 _).2 ⟨_, rfl⟩) h.le)
          refine mem_coe.2 (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_LX'.2 ⟨a1.comp σ.injective, fun x => ?_, fun a b hab => ?_⟩, ?_⟩, fun h => ?_⟩)
          · rw [a2 x]
            exact ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨σ i, hi⟩⟩
          · have h3 := a3 _ _ hab
            have key : ∀ c : Fin (j + 1 + 1), (c = Fin.castSucc (Fin.last j)) ∨ (c = Fin.last (j + 1)) ∨
                ((c : ℕ) < j ∧ σ c = c) := by
              intro c
              by_cases c1 : c = Fin.castSucc (Fin.last j)
              · exact Or.inl c1
              by_cases c2 : c = Fin.last (j + 1)
              · exact Or.inr (Or.inl c2)
              refine Or.inr (Or.inr ⟨?_, Equiv.swap_apply_of_ne_of_ne c1 c2⟩)
              have d1 : (c : ℕ) ≠ j := fun h => c1 (Fin.ext h)
              have d2 : (c : ℕ) ≠ j + 1 := fun h => c2 (Fin.ext h)
              have := c.2; omega
            rcases key a with rfl | rfl | ⟨ha, ha'⟩ <;> rcases key b with rfl | rfl | ⟨hb, hb'⟩
            · exact absurd h3 (lt_irrefl _)
            · exact Fin.castSucc_lt_last _
            · rw [s1, hb'] at h3; have := Fin.lt_def.1 h3; simp at this; omega
            · simp only [Function.comp, s1, s2] at hab; exact absurd hab hn
            · exact absurd h3 (lt_irrefl _)
            · rw [s2, hb'] at h3; have := Fin.lt_def.1 h3; simp at this; omega
            · exact Fin.lt_def.2 (by simpa using ha)
            · exact Fin.lt_def.2 (by simp; omega)
            · rwa [ha', hb'] at h3
          · change w (σ _) ∈ A; rw [s1]; exact hP
          · have h := (mem_filter.1 h).2
            change w (σ _) ∈ A at h; rw [s2] at h; exact hR h
        · intro w _ w' _ h
          funext i
          have := congrFun h (σ.symm i)
          simpa using this
      have k2 := card_sdiff_add_card_inter P R
      have k3 := card_sdiff_add_card_inter R P
      rw [inter_comm] at k3
      omega
    push_cast
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

variable {ι : Type*} (s : Finset ι) (B C : ι → Finset α)

/-- The rank of the first element of `C`. -/
noncomputable def rk {j : ℕ} (w : Fin j → α) (C : Finset α) : ℕ := sInf {r | ∃ i : Fin j, w i ∈ C ∧ r = i + 1}

lemma rk_snoc {j : ℕ} {w : Fin j → α} {x : α} {C : Finset α} (h : ∃ i, w i ∈ C) :
    rk (Fin.snoc w x : Fin (j + 1) → α) C = rk w C := by
  have h1 : {r | ∃ i : Fin j, w i ∈ C ∧ r = (i : ℕ) + 1}.Nonempty := by obtain ⟨i, hi⟩ := h; exact ⟨_, i, hi, rfl⟩
  obtain ⟨i, hi, hr⟩ := Nat.sInf_mem h1
  refine le_antisymm (Nat.sInf_le ⟨i.castSucc, by simpa using hi, by simpa [rk] using hr⟩) ?_
  have h2 : {r | ∃ i : Fin (j + 1), (Fin.snoc w x : Fin (j + 1) → α) i ∈ C ∧ r = (i : ℕ) + 1}.Nonempty :=
    ⟨_, i.castSucc, by simpa using hi, rfl⟩
  obtain ⟨i', hi', hr'⟩ := Nat.sInf_mem h2
  change rk w C ≤ sInf _
  rw [hr']
  revert hi'
  refine Fin.lastCases (fun _ => ?_) (fun i' hi' => ?_) i'
  · have := Nat.sInf_le (s := {r | ∃ i : Fin j, w i ∈ C ∧ r = (i : ℕ) + 1}) ⟨i, hi, rfl⟩
    have := i.2
    rw [rk]; simp; omega
  · exact Nat.sInf_le ⟨i', by simpa using hi', by simp⟩

lemma rk_snoc_new {j : ℕ} {w : Fin j → α} {x : α} {C : Finset α} (h : ¬ ∃ i, w i ∈ C) (hx : x ∈ C) :
    rk (Fin.snoc w x : Fin (j + 1) → α) C = j + 1 := by
  have h2 : {r | ∃ i : Fin (j + 1), (Fin.snoc w x : Fin (j + 1) → α) i ∈ C ∧ r = (i : ℕ) + 1}.Nonempty :=
    ⟨_, Fin.last j, by simpa using hx, rfl⟩
  obtain ⟨i', hi', hr'⟩ := Nat.sInf_mem h2
  change sInf _ = _
  rw [hr']
  revert hi'
  refine Fin.lastCases (fun _ => by simp) (fun i' hi' => ?_) i'
  exact absurd ⟨i', by simpa using hi'⟩ h

/-- The part of `I` under the sets `B q` that are free. -/
noncomputable def fre (I : Finset α) : Finset α := I.filter fun y => ∃ q ∈ s, Disjoint (C q) I ∧ ∃ b ∈ B q, y ≤ b

/-- The masses of the first arrivals. -/
noncomputable def ms (k : ℕ) {j : ℕ} (w : Fin j → α) : ℝ :=
  ∑ q ∈ s with ∃ i, w i ∈ C q, (#(B q) : ℝ) * (k / (max k (rk w (C q)) : ℕ))

variable {s B C}

lemma fre_low {D I : Finset α} (hI : I ⊆ D ∧ ∀ x ∈ I, ∀ y ∈ D, y ≤ x → y ∈ I) :
    ∀ x ∈ fre s B C I, ∀ y ∈ I, y ≤ x → y ∈ fre s B C I := by
  intro x hx y hy hyx
  obtain ⟨-, q, hq, h1, b, hb, hxb⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨hy, q, hq, h1, b, hb, hyx.trans hxb⟩

lemma alive_iff {j : ℕ} {I : Finset α} {w : Fin j → α} (hw : w ∈ LX j I) (C : Finset α) :
    (∃ i, w i ∈ C) ↔ ¬ Disjoint C I := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨_, hi, ((mem_LX'.1 hw).2.1 _).2 ⟨i, rfl⟩⟩
  · rintro ⟨x, h1, h2⟩
    obtain ⟨i, rfl⟩ := ((mem_LX'.1 hw).2.1 _).1 h2
    exact ⟨i, h1⟩

lemma step_alg {a N F K kj r f i S : ℝ} (h1 : a + N * (F * kj) ≤ K) (h7 : N * (S * r) ≤ N * (S * kj))
    (h8 : N * ((f - i + S) * kj) ≤ N * (F * kj)) : a + N * (S * r) ≤ K - kj * (f - i) * N := by
  have e : N * ((f - i + S) * kj) = kj * (f - i) * N + N * (S * kj) := by ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **The mass of the first arrivals.** -/
theorem flux {k : ℕ} (hk : 1 ≤ k) {D : Finset α} (hBD : ∀ q ∈ s, B q ⊆ D)
    (hBC : ∀ q ∈ s, ∀ b ∈ B q, ∀ c ∈ C q, b < c)
    (hB : ∀ q ∈ s, ∀ q' ∈ s, q ≠ q' → ∀ b ∈ B q, ∀ b' ∈ B q', ¬ b ≤ b') {j : ℕ} (hj : k ≤ j) :
    ∀ {I : Finset α}, #I = j → (I ⊆ D ∧ ∀ x ∈ I, ∀ y ∈ D, y ≤ x → y ∈ I) →
      ∑ w ∈ LX j I, ms s B C k w + #(LX j I) * (#(fre s B C I) * (k / j)) ≤ k * #(LX j I) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hdis : ∀ q ∈ s, ∀ q' ∈ s, q ≠ q' → Disjoint (B q) (B q') := fun q hq q' hq' h =>
    disjoint_left.2 fun b hb hb' => hB q hq q' hq' h b hb b hb' le_rfl
  have hin : ∀ {I : Finset α}, (I ⊆ D ∧ ∀ x ∈ I, ∀ y ∈ D, y ≤ x → y ∈ I) → ∀ q ∈ s, ¬ Disjoint (C q) I → B q ⊆ I := by
    intro I hI q hq h b hb
    obtain ⟨c, hc, hcI⟩ := not_disjoint_iff.1 h
    exact hI.2 c hcI b (hBD q hq hb) (hBC q hq b hb c hc).le
  have hfr : ∀ {I : Finset α}, ∀ q ∈ s, ¬ Disjoint (C q) I → Disjoint (B q) (fre s B C I) := by
    intro I q hq h
    refine disjoint_left.2 fun b hb hb' => ?_
    obtain ⟨-, q', hq', h1, b', hb', hbb⟩ := mem_filter.1 hb'
    exact hB q hq q' hq' (fun e => h (e ▸ h1)) b hb b' hb' hbb
  induction j, hj using Nat.le_induction with
  | base =>
    intro I hI hlow
    have h1 : ∀ w ∈ LX k I, ms s B C k w ≤ k - #(fre s B C I) := by
      intro w hw
      have h2 : ms s B C k w ≤ ∑ q ∈ s with ∃ i, w i ∈ C q, (#(B q) : ℝ) := by
        refine sum_le_sum fun q _ => mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
        rw [div_le_one (by exact_mod_cast lt_of_lt_of_le hk (le_max_left _ _))]
        exact_mod_cast le_max_left _ _
      have h3 : #((s.filter fun q => ∃ i, w i ∈ C q).biUnion B ∪ fre s B C I) ≤ #I := by
        refine card_le_card (union_subset (biUnion_subset.2 fun q hq => ?_) (filter_subset _ _))
        obtain ⟨hq, h⟩ := mem_filter.1 hq
        exact hin hlow q hq ((alive_iff hw _).1 h)
      rw [card_union_of_disjoint ((disjoint_biUnion_left _ _ _).2 fun q hq => ?_), card_biUnion fun q hq q' hq' h =>
        hdis q (mem_filter.1 hq).1 q' (mem_filter.1 hq').1 h, hI] at h3
      · have : ((∑ q ∈ s with ∃ i, w i ∈ C q, #(B q) : ℕ) : ℝ) + #(fre s B C I) ≤ k := by exact_mod_cast h3
        push_cast at this
        linarith
      · obtain ⟨hq, h⟩ := mem_filter.1 hq
        exact hfr q hq ((alive_iff hw _).1 h)
    have h2 := sum_le_sum h1
    rw [sum_const, nsmul_eq_mul] at h2
    rw [div_self hk0.ne']
    linarith
  | succ j hj ih =>
    intro I hI hlow
    have hj0 : (0 : ℝ) < j := by exact_mod_cast lt_of_lt_of_le hk hj
    set f := (#(fre s B C I) : ℝ)
    have key : ∀ x ∈ mx I, ∑ w ∈ LX j (I.erase x), ms s B C k (Fin.snoc w x : Fin (j + 1) → α) ≤
        k * #(LX j (I.erase x)) - (k / j) * (f - if x ∈ fre s B C I then (1 : ℝ) else 0) * #(LX j (I.erase x)) := by
      intro x hx
      obtain ⟨hxI, hm⟩ := mem_filter.1 hx
      have hlow' : I.erase x ⊆ D ∧ ∀ a ∈ I.erase x, ∀ y ∈ D, y ≤ a → y ∈ I.erase x := by
        refine ⟨(erase_subset _ _).trans hlow.1, fun a ha y hy hya => mem_erase.2 ⟨?_, hlow.2 a (mem_erase.1 ha).2 y hy hya⟩⟩
        rintro rfl
        exact hm a (mem_erase.1 ha).2 (lt_of_le_of_ne hya (mem_erase.1 ha).1.symm)
      have h1 := ih (I := I.erase x) (by rw [card_erase_of_mem hxI, hI]; rfl) hlow'
      set Kd := s.filter fun q => x ∈ C q ∧ Disjoint (C q) (I.erase x)
      have hKd : ∀ q ∈ Kd, q ∈ s ∧ x ∈ C q ∧ Disjoint (C q) (I.erase x) ∧ ¬ Disjoint (C q) I := fun q hq => by
        obtain ⟨a, b, c⟩ := mem_filter.1 hq
        exact ⟨a, b, c, not_disjoint_iff.2 ⟨x, b, hxI⟩⟩
      have h2 : ∀ w ∈ LX j (I.erase x), ms s B C k (Fin.snoc w x : Fin (j + 1) → α) =
          ms s B C k w + ∑ q ∈ Kd, (#(B q) : ℝ) * (k / (j + 1)) := by
        intro w hw
        have e : (s.filter fun q => ∃ i, (Fin.snoc w x : Fin (j + 1) → α) i ∈ C q) =
            (s.filter fun q => ∃ i, w i ∈ C q) ∪ Kd := by
          ext q
          simp only [mem_filter, mem_union, Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Kd]
          have := alive_iff hw (C q)
          tauto
        rw [ms, e, sum_union (disjoint_left.2 fun q h1 h2 =>
          (alive_iff hw _).1 (mem_filter.1 h1).2 (hKd q h2).2.2.1), ms]
        congr 1
        · refine sum_congr rfl fun q hq => ?_
          rw [rk_snoc (mem_filter.1 hq).2]
        · refine sum_congr rfl fun q hq => ?_
          rw [rk_snoc_new (fun h => (alive_iff hw _).1 h (hKd q hq).2.2.1) (hKd q hq).2.1,
            max_eq_right (hj.trans (Nat.le_succ j))]
          push_cast; rfl
      have h3 : f - (if x ∈ fre s B C I then (1 : ℝ) else 0) + ∑ q ∈ Kd, (#(B q) : ℝ) ≤ #(fre s B C (I.erase x)) := by
        have h4 : #((fre s B C I).erase x ∪ Kd.biUnion B) ≤ #(fre s B C (I.erase x)) := by
          refine card_le_card (union_subset (fun y hy => ?_) (biUnion_subset.2 fun q hq b hb => ?_))
          · obtain ⟨h5, h6⟩ := mem_erase.1 hy
            obtain ⟨h6, q, hq, h7, h8⟩ := mem_filter.1 h6
            exact mem_filter.2 ⟨mem_erase.2 ⟨h5, h6⟩, q, hq, h7.mono_right (erase_subset _ _), h8⟩
          · obtain ⟨a1, a2, a3, a4⟩ := hKd q hq
            exact mem_filter.2 ⟨mem_erase.2 ⟨(hBC q a1 b hb x a2).ne, hin hlow q a1 a4 hb⟩, q, a1, a3, b, hb, le_rfl⟩
        rw [card_union_of_disjoint ((disjoint_biUnion_right _ _ _).2 fun q hq =>
          ((hfr q (hKd q hq).1 (hKd q hq).2.2.2).symm).mono_left (erase_subset _ _)),
          card_biUnion fun q hq q' hq' h => hdis q (hKd q hq).1 q' (hKd q' hq').1 h] at h4
        have h5 : f - (if x ∈ fre s B C I then (1 : ℝ) else 0) ≤ #((fre s B C I).erase x) := by
          split_ifs with h
          · rw [card_erase_of_mem h, Nat.cast_sub (card_pos.2 ⟨x, h⟩), Nat.cast_one]
          · rw [erase_eq_of_notMem h, sub_zero]
        have h4' : (#((fre s B C I).erase x) : ℝ) + ∑ q ∈ Kd, (#(B q) : ℝ) ≤ #(fre s B C (I.erase x)) := by exact_mod_cast h4
        linarith
      rw [sum_congr rfl h2, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
      set S := ∑ q ∈ Kd, (#(B q) : ℝ)
      have hS : 0 ≤ S := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hN : (0 : ℝ) ≤ #(LX j (I.erase x)) := Nat.cast_nonneg _
      have h6 : S * (k / ((j : ℝ) + 1)) ≤ S * (k / j) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hk0.le hj0 (by linarith only)) hS
      have h7 := mul_le_mul_of_nonneg_left h6 hN
      have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (div_nonneg hk0.le hj0.le)) hN
      exact step_alg h1 h7 h8
    have h1 := sum_le_sum key
    rw [← sum_snoc, sum_sub_distrib, ← mul_sum, ← card_snoc] at h1
    have h2 := last_le j (A := fre s B C I) hI (filter_subset _ _) (fre_low (s := s) (B := B) (C := C) hlow)
    have h3 : ∑ w ∈ LX (j + 1) I, (if w (Fin.last j) ∈ fre s B C I then (1 : ℝ) else 0) =
        ∑ x ∈ mx I, (if x ∈ fre s B C I then (1 : ℝ) else 0) * #(LX j (I.erase x)) := by
      rw [sum_snoc]
      refine sum_congr rfl fun x _ => ?_
      simp only [Fin.snoc_last, sum_const, nsmul_eq_mul]; ring
    change _ * _ ≤ f * _ at h2
    rw [h3] at h2
    set P := ∑ x ∈ mx I, (if x ∈ fre s B C I then (1 : ℝ) else 0) * #(LX j (I.erase x))
    have h4 : ∑ x ∈ mx I, (k / j : ℝ) * (f - if x ∈ fre s B C I then (1 : ℝ) else 0) * #(LX j (I.erase x)) =
        k / j * (f * #(LX (j + 1) I) - P) := by
      rw [card_snoc, mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [h4] at h1
    have h5 : (#(LX (j + 1) I) : ℝ) * (f * (k / ((j + 1 : ℕ) : ℝ))) ≤ k / j * (f * #(LX (j + 1) I) - P) := by
      push_cast
      have h6 : P ≤ f * #(LX (j + 1) I) / (j + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (div_nonneg hk0.le hj0.le)
      have e : (k : ℝ) / j * (f * #(LX (j + 1) I)) - k / j * (f * #(LX (j + 1) I) / (j + 1)) =
          #(LX (j + 1) I) * (f * (k / (j + 1))) := by field_simp; ring
      linarith
    linarith

end Flux

end UniverseBirth
