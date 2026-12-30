/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthRank

/-!
# From ranks to volumes
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace UniverseBirth

open UniverseBirth.LinearExtension UniverseBirth.OrderPolytope Classical

namespace Rank

variable {α : Type*} [Fintype α] [PartialOrder α]

/-- The labelings over `k / m` on `Q`. -/
def pG (T Q : Finset α) (k : α → ℕ) (m : ℕ) : Set (T → ℝ) := {f ∈ OPs T | ∀ z : T, z.1 ∈ Q → (k z : ℝ) / m ≤ f z}
/-- The same with a small label at `x`. -/
def pS (T Q : Finset α) (k : α → ℕ) (m : ℕ) (x : α) (a : ℕ) : Set (T → ℝ) :=
  {f ∈ pG T Q k m | ∀ z : T, z.1 = x → f z ≤ (a : ℝ) / m}
/-- Their volumes. -/
noncomputable def vG (T Q : Finset α) (k : α → ℕ) (m : ℕ) : ℝ := (volume (pG T Q k m)).toReal
noncomputable def vS (T Q : Finset α) (k : α → ℕ) (m : ℕ) (x : α) (a : ℕ) : ℝ := (volume (pS T Q k m x a)).toReal

lemma fin_OPs {T : Finset α} {A : Set (T → ℝ)} (h : A ⊆ OPs T) : volume A ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono h).trans (volume_OPs_le_one T))

variable {m r : ℕ} [NeZero (m * r)] {T Q : Finset α} {k : α → ℕ}

lemma vG_le (hQT : Q ⊆ T) (hkm : ∀ z, k z + 1 ≤ m) :
    vG T Q k m * ((m * r : ℕ) : ℝ) ^ T.card ≤ (Gd (m * r) T Q fun z => k z * r).card := by
  set M := m * r with hMdef
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => (NeZero.ne M) (by rw [hMdef, h, mul_zero])
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => (NeZero.ne M) (by rw [hMdef, h, zero_mul])
  set cell : (α → Fin M) → Set (T → ℝ) := fun h =>
    Set.pi univ fun i : T => Icc (((h i : ℕ) : ℝ) / M) ((((h i : ℕ) : ℝ) + 1) / M)
  have hc : ∀ h, volume (cell h) = ENNReal.ofReal ((1 / M : ℝ) ^ T.card) := by
    intro h
    simp only [cell]
    rw [volume_pi_pi]
    have : ∀ i : T, volume (Icc (((h i : ℕ) : ℝ) / M) ((((h i : ℕ) : ℝ) + 1) / M)) = ENNReal.ofReal (1 / M) := by
      intro i; rw [Real.volume_Icc]; congr 1; field_simp; ring
    simp_rw [this]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ENNReal.ofReal_pow (by positivity)]
  have hsub : pG T Q k m ⊆ ⋃ h ∈ Gd M T Q (fun z => k z * r), cell h := by
    rintro f ⟨hf, hfQ⟩
    have key : ∀ x : ℝ, min ⌊(M : ℝ) * x⌋₊ (M - 1) < M := fun x =>
      (min_le_right _ _).trans_lt (Nat.sub_lt (NeZero.pos M) one_pos)
    set h : α → Fin M := fun x => if hx : x ∈ T ∧ (x ∈ T) then ⟨_, key (f ⟨x, hx.1⟩)⟩ else 0
    have hh : ∀ i : T, ((h i : Fin M) : ℕ) = min ⌊(M : ℝ) * f i⌋₊ (M - 1) := by
      intro i; simp [h, i.2]
    · refine Set.mem_iUnion₂.2 ⟨h, ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨mem_Cm.2 ⟨fun i hi j hj hij => ?_, fun i hi => by simp [h, hi]⟩, fun z hz => ?_⟩
        · rw [Fin.le_def, hh ⟨i, hi⟩, hh ⟨j, hj⟩]
          refine min_le_min_right _ (Nat.floor_le_floor ?_)
          exact mul_le_mul_of_nonneg_left (hf.2 ⟨i, hi⟩ ⟨j, hj⟩ hij) hM.le
        · have hzT := hQT hz
          · rw [hh ⟨z, hzT⟩]
            refine le_min (Nat.le_floor ?_) ?_
            · have h1 := mul_le_mul_of_nonneg_left (hfQ ⟨z, hzT⟩ hz) hM.le
              refine le_trans (le_of_eq ?_) h1
              have : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
              rw [hMdef]; push_cast; field_simp
            · have h1 := Nat.mul_le_mul_right r (hkm z)
              rw [add_mul, one_mul] at h1
              exact Nat.le_sub_one_of_lt (lt_of_lt_of_le (Nat.lt_add_of_pos_right hr) h1)
      · intro i _
        have h0 := (hf.1 i).1
        have h1 := (hf.1 i).2
        have hf1 := Nat.floor_le (mul_nonneg hM.le h0)
        have hf2 := Nat.lt_floor_add_one ((M : ℝ) * f i)
        have hM1 : ((M - 1 : ℕ) : ℝ) = M - 1 := by rw [Nat.cast_sub (NeZero.pos M)]; simp
        rw [Set.mem_Icc, hh i, div_le_iff₀ hM, le_div_iff₀ hM, Nat.cast_min, hM1]
        constructor
        · exact (min_le_left _ _).trans (by linarith)
        · rcases min_cases (⌊(M : ℝ) * f i⌋₊ : ℝ) ((M : ℝ) - 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
          · linarith
          · nlinarith
  have h1 : volume (pG T Q k m) ≤ (Gd M T Q fun z => k z * r).card * ENNReal.ofReal ((1 / M : ℝ) ^ T.card) := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp [hc]
  have h2 : vG T Q k m ≤ (Gd M T Q fun z => k z * r).card * (1 / M : ℝ) ^ T.card := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  calc vG T Q k m * (M : ℝ) ^ T.card ≤ (Gd M T Q fun z => k z * r).card * (1 / M : ℝ) ^ T.card * (M : ℝ) ^ T.card :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, one_div_mul_cancel hM.ne', one_pow, mul_one]

lemma le_vS {x : α} (hx : x ∈ T) (a : ℕ) :
    ((Gs (m * r) T Q (fun z => k z * r) x (a * r)).card : ℝ) ≤
      vS T Q k m x a * ((m * r : ℕ) : ℝ) ^ T.card + (T.card : ℝ) ^ 2 * ((m * r : ℕ) : ℝ) ^ T.card / ((m * r : ℕ) : ℝ) := by
  set M := m * r with hMdef
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => (NeZero.ne M) (by rw [hMdef, h, mul_zero])
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => (NeZero.ne M) (by rw [hMdef, h, zero_mul])
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr
  have ekr : ∀ c : ℕ, (c : ℝ) / m = ((c * r : ℕ) : ℝ) / M := fun c => by rw [hMdef]; push_cast; field_simp
  set G := Gs M T Q (fun z => k z * r) x (a * r)
  set cell : (α → Fin M) → Set (T → ℝ) := fun h =>
    Set.pi univ fun i : T => Ico (((h i : ℕ) : ℝ) / M) ((((h i : ℕ) : ℝ) + 1) / M)
  have hc : ∀ h, volume (cell h) = ENNReal.ofReal ((1 / M : ℝ) ^ T.card) := by
    intro h
    simp only [cell]
    rw [volume_pi_pi]
    have : ∀ i : T, volume (Ico (((h i : ℕ) : ℝ) / M) ((((h i : ℕ) : ℝ) + 1) / M)) = ENNReal.ofReal (1 / M) := by
      intro i; rw [Real.volume_Ico]; congr 1; field_simp; ring
    simp_rw [this]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ENNReal.ofReal_pow (by positivity)]
  have hG : ∀ f ∈ G, f ∈ sup0 M T := fun f hf =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_Cm.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hf).1).1).2⟩
  have hsub : (⋃ h ∈ G.filter fun f => InjOn f T, cell h) ⊆ pS T Q k m x a := by
    refine Set.iUnion₂_subset fun h hh f hf => ?_
    obtain ⟨hh, hinj⟩ := Finset.mem_filter.1 hh
    obtain ⟨hh, hhx⟩ := Finset.mem_filter.1 hh
    obtain ⟨hh, hhQ⟩ := Finset.mem_filter.1 hh
    have hh := (mem_Cm.1 hh).1
    have hf' : ∀ i : T, ((h i : ℕ) : ℝ) / M ≤ f i ∧ f i < (((h i : ℕ) : ℝ) + 1) / M := fun i => hf i trivial
    have hlt : ∀ (i : T) (c : ℕ), (h i : ℕ) < c → f i ≤ (c : ℝ) / M := fun i c hc => (hf' i).2.le.trans (by
      gcongr; exact_mod_cast hc)
    refine ⟨⟨⟨fun i => ⟨le_trans (by positivity) (hf' i).1, ?_⟩, fun i j hij => ?_⟩, fun z hz => ?_⟩, fun z hz => ?_⟩
    · have := hlt i M (h i).2
      rwa [div_self hM.ne'] at this
    · rcases eq_or_ne i j with rfl | hne
      · exact le_rfl
      · have h1 : h i ≤ h j := hh i i.2 j j.2 hij
        have h2 : h i ≠ h j := fun e => hne (Subtype.ext (hinj i.2 j.2 e))
        exact (hlt i _ (Fin.lt_def.1 (lt_of_le_of_ne h1 h2))).trans (hf' j).1
    · rw [ekr]
      refine le_trans ?_ (hf' z).1
      gcongr; exact hhQ z hz
    · rw [ekr]; exact hlt z _ (by rw [hz]; exact hhx)
  have hdisj : (↑(G.filter fun f => InjOn f T) : Set (α → Fin M)).PairwiseDisjoint cell := by
    intro h hh h' hh' hne
    rw [Function.onFun, Set.disjoint_left]
    intro f hf hf'
    refine hne ?_
    have h1 := (Finset.mem_filter.1 (hG h (Finset.mem_filter.1 (Finset.mem_coe.1 hh)).1)).2
    have h2 := (Finset.mem_filter.1 (hG h' (Finset.mem_filter.1 (Finset.mem_coe.1 hh')).1)).2
    funext y
    by_cases hy : y ∈ T
    · have a1 := hf ⟨y, hy⟩ trivial
      have a2 := hf' ⟨y, hy⟩ trivial
      have b1 : ((h y : ℕ) : ℝ) < (h' y : ℕ) + 1 := (div_lt_div_iff_of_pos_right hM).1 (a1.1.trans_lt a2.2)
      have b2 : ((h' y : ℕ) : ℝ) < (h y : ℕ) + 1 := (div_lt_div_iff_of_pos_right hM).1 (a2.1.trans_lt a1.2)
      have b1' : (h y : ℕ) < h' y + 1 := by exact_mod_cast b1
      have b2' : (h' y : ℕ) < h y + 1 := by exact_mod_cast b2
      exact Fin.ext (by omega)
    · rw [h1 y hy, h2 y hy]
  have h1 : ((G.filter fun f => InjOn f T).card : ℝ≥0∞) * ENNReal.ofReal ((1 / M : ℝ) ^ T.card) ≤ volume (pS T Q k m x a) := by
    refine le_trans (le_of_eq ?_) (measure_mono hsub)
    rw [measure_biUnion_finset hdisj fun h _ => MeasurableSet.univ_pi fun i => measurableSet_Ico]
    simp [hc]
  have h2 : ((G.filter fun f => InjOn f T).card : ℝ) * (1 / M : ℝ) ^ T.card ≤ vS T Q k m x a := by
    have := ENNReal.toReal_mono (fin_OPs (A := pS T Q k m x a) fun f hf => hf.1.1) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  have h3 : ((G.filter fun f => InjOn f T).card : ℝ) ≤ vS T Q k m x a * (M : ℝ) ^ T.card := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ T.card)
    rwa [mul_assoc, ← mul_pow, one_div_mul_cancel hM.ne', one_pow, mul_one] at this
  have h4 : ((G.filter fun f => ¬ InjOn f T).card : ℝ) ≤ (T.card : ℝ) ^ 2 * (M : ℝ) ^ T.card / M := by
    rw [le_div_iff₀ hM]
    refine le_trans ?_ (card_ties T)
    gcongr
    exact fun f hf => hG f hf
  have h5 : ((G.filter fun f => InjOn f T).card : ℝ) + (G.filter fun f => ¬ InjOn f T).card = G.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  linarith

variable {M : ℕ} [NeZero M]

lemma cnt_perm {n b : ℕ} (u : Fin n → Fin M) (σ : Equiv.Perm (Fin n)) : cnt b (u ∘ σ) = cnt b u := by
  unfold cnt
  refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ j _ h => σ.injective h) fun j hj => ⟨σ.symm j, ?_, by simp⟩
  · simpa using hi
  · simpa using hj

lemma cnt_ge {n b : ℕ} {t : Fin n → Fin M} (ht : StrictMono t) {i : Fin n} (h : (t i : ℕ) < b) : (i : ℕ) + 1 ≤ cnt b t := by
  have : (Finset.Iic i).card ≤ cnt b t := Finset.card_le_card fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Fin.le_def.1 (ht.monotone (Finset.mem_Iic.1 hj))).trans_lt h⟩
  simpa using this

lemma cnt_le {n b : ℕ} {t : Fin n → Fin M} (ht : StrictMono t) {i : Fin n} (h : b ≤ (t i : ℕ)) : cnt b t ≤ i := by
  have : cnt b t ≤ (Finset.Iio i).card := Finset.card_le_card fun j hj => by
    have := (Finset.mem_filter.1 hj).2
    exact Finset.mem_Iio.2 (ht.lt_iff_lt.1 (Fin.lt_def.2 (by omega)))
  simpa using this

/-- **Words and labels.** -/
lemma words_labels {n : ℕ} {D Q : Finset α} (hQ : Q ⊆ D) {g : α → ℕ} {x : α} (hx : x ∈ D) {a : ℕ}
    (P : Finset (Fin n → α)) (hP : P ⊆ LX n D) (V : Finset (Fin n → Fin M)) (hV : ∀ u ∈ V, Function.Injective u)
    (h1 : ∀ w ∈ P, ∀ u ∈ V, ∀ i, w i = x → (i : ℕ) < cnt a u)
    (h2 : ∀ w ∈ P, ∀ u ∈ V, ∀ i, w i ∈ Q → cnt (g (w i)) u ≤ i) :
    P.card * V.card ≤ (Gs M D Q g x a).card * n.factorial := by
  have e : n.factorial = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [e, ← Finset.card_product, ← Finset.card_product]
  set T : (Fin n → Fin M) → Fin n → Fin M := fun u => u ∘ Tuple.sort u
  have hT : ∀ u ∈ V, StrictMono (T u) := fun u hu =>
    (Tuple.monotone_sort u).strictMono_of_injective ((hV u hu).comp (Tuple.sort u).injective)
  have hw : ∀ w ∈ P, Function.Injective w ∧ Finset.univ.image w = D ∧ ∀ a b, w a < w b → a < b := fun w h =>
    (Finset.mem_filter.1 (hP h)).2
  have hsurj : ∀ w ∈ P, ∀ y ∈ D, ∃ i, w i = y := fun w h y hy => by
    rw [← (hw w h).2.1] at hy; simpa using hy
  refine Finset.card_le_card_of_injOn (fun p => (Function.extend p.1 (T p.2) (fun _ => 0), Tuple.sort p.2)) ?_ ?_
  · rintro ⟨w, u⟩ hp
    obtain ⟨hwP, hu⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    dsimp only at hwP hu
    have ex : ∀ i, Function.extend w (T u) (fun _ => 0) (w i) = T u i := fun i => (hw w hwP).1.extend_apply _ _ i
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_Cm.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩, Finset.mem_univ _⟩)
    · intro y hy z hz hyz
      obtain ⟨i, rfl⟩ := hsurj w hwP y hy
      obtain ⟨j, rfl⟩ := hsurj w hwP z hz
      dsimp only
      rw [ex, ex]
      refine (hT u hu).monotone ?_
      rcases eq_or_lt_of_le hyz with h | h
      · exact ((hw w hwP).1 h).le
      · exact ((hw w hwP).2.2 _ _ h).le
    · intro y hy
      have hn : ¬ ∃ i, w i = y := fun ⟨i, hi⟩ => hy (by rw [← (hw w hwP).2.1, ← hi]; simp)
      show Function.extend w (T u) (fun _ => (0 : Fin M)) y = 0
      rw [Function.extend_apply' _ _ _ hn]
    · intro z hz
      obtain ⟨i, rfl⟩ := hsurj w hwP z (hQ hz)
      dsimp only
      rw [ex]
      by_contra hc
      have a1 := cnt_ge (hT u hu) (not_le.1 hc)
      have a2 := h2 w hwP u hu i hz
      rw [cnt_perm] at a1
      omega
    · obtain ⟨i, hi⟩ := hsurj w hwP x hx
      have : ((Function.extend w (T u) (fun _ => 0) (w i) : Fin M) : ℕ) < a := by
        rw [ex]
        by_contra hc
        have a1 := cnt_le (hT u hu) (not_lt.1 hc)
        have a2 := h1 w hwP u hu i hi
        rw [cnt_perm] at a1
        omega
      rwa [hi] at this
  · rintro ⟨w, u⟩ hp ⟨w', u'⟩ hp' he
    obtain ⟨hwP, hu⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    obtain ⟨hwP', hu'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp')
    dsimp only at hwP hu hwP' hu'
    simp only [Prod.mk.injEq] at he
    obtain ⟨hf, hσ⟩ := he
    have ex : ∀ i, Function.extend w (T u) (fun _ => 0) (w i) = T u i := fun i => (hw w hwP).1.extend_apply _ _ i
    have ex' : ∀ i, Function.extend w (T u) (fun _ => 0) (w' i) = T u' i := fun i => by
      rw [hf]; exact (hw w' hwP').1.extend_apply _ _ i
    have hr : Set.range (T u) = Set.range (T u') := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hsurj w' hwP' (w i) (by rw [← (hw w hwP).2.1]; simp)
        exact ⟨j, by rw [← ex', hj, ex]⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hsurj w hwP (w' i) (by rw [← (hw w' hwP').2.1]; simp)
        exact ⟨j, by rw [← ex, hj, ex']⟩
    have ht : T u = T u' := (StrictMono.range_inj (hT u hu) (hT u' hu')).1 hr
    have hu2 : u = u' := by
      funext i
      have := congrFun ht ((Tuple.sort u).symm i)
      simp only [T, Function.comp_apply] at this
      rw [← hσ] at this
      simpa using this
    have hw2 : w = w' := by
      funext i
      obtain ⟨j, hj⟩ := hsurj w hwP (w' i) (by rw [← (hw w' hwP').2.1]; simp)
      have h3 : T u j = T u i := by rw [← ex, hj, ex', ht]
      rw [← hj, (hT u hu).injective h3]
    rw [hu2, hw2]

/-- Most labels are good. -/
lemma good_labels {n k₀ m r a L : ℕ} [NeZero (m * r)] (hk₀ : 16 ≤ k₀) (ham : a ≤ m) (ha : (2 * k₀ : ℝ) ≤ n * (a / m))
    (R : Finset (ℕ × ℕ)) (hR : R.card ≤ L) (hR1 : ∀ p ∈ R, p.1 ≤ m ∧ (n : ℝ) * (p.1 / m) ≤ p.2 / 2 ∧ 16 * L ≤ p.2) :
    ∃ V : Finset (Fin n → Fin (m * r)), (∀ u ∈ V, Function.Injective u) ∧ (∀ u ∈ V, k₀ ≤ cnt (a * r) u) ∧
      (∀ u ∈ V, ∀ p ∈ R, cnt (p.1 * r) u ≤ p.2) ∧
      ((m * r : ℕ) : ℝ) ^ n * (3 / 4 - (n : ℝ) ^ 2 / ((m * r : ℕ) : ℝ)) ≤ V.card := by
  set M := m * r with hMdef
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => (NeZero.ne M) (by rw [hMdef, h, mul_zero])
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => (NeZero.ne M) (by rw [hMdef, h, zero_mul])
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr
  have ekr : ∀ c : ℕ, ((c * r : ℕ) : ℝ) / M = (c : ℝ) / m := fun c => by rw [hMdef]; push_cast; field_simp
  set V : Finset (Fin n → Fin M) := Finset.univ.filter fun u => Function.Injective u ∧ k₀ ≤ cnt (a * r) u ∧ ∀ p ∈ R, cnt (p.1 * r) u ≤ p.2
  refine ⟨V, fun u hu => (Finset.mem_filter.1 hu).2.1, fun u hu => (Finset.mem_filter.1 hu).2.2.1,
    fun u hu => (Finset.mem_filter.1 hu).2.2.2, ?_⟩
  set B1 : Finset (Fin n → Fin M) := Finset.univ.filter fun u => ¬ Function.Injective u
  set B2 : Finset (Fin n → Fin M) := Finset.univ.filter fun u => ¬ k₀ ≤ cnt (a * r) u
  set B3 : ℕ × ℕ → Finset (Fin n → Fin M) := fun p => Finset.univ.filter fun u => ¬ cnt (p.1 * r) u ≤ p.2
  have hcov : (Finset.univ : Finset (Fin n → Fin M)) ⊆ V ∪ (B1 ∪ (B2 ∪ R.biUnion B3)) := by
    intro u _
    by_contra h
    simp only [V, B1, B2, B3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, not_or,
      not_exists, not_and, not_not] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact h1 h2 h3 h4
  have hc : (M : ℝ) ^ n ≤ V.card + (B1.card + (B2.card + ∑ p ∈ R, ((B3 p).card : ℝ))) := by
    have h := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _)) _)) _))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    exact_mod_cast h
  have b1 : (B1.card : ℝ) ≤ (n : ℝ) ^ 2 / M * (M : ℝ) ^ n := by
    have h := card_ties (M := M) (Finset.univ : Finset (Fin n))
    have e : (sup0 M (Finset.univ : Finset (Fin n))).filter (fun f => ¬ InjOn f (Finset.univ : Finset (Fin n))) = B1 := by
      ext f; simp [sup0, B1, Set.injOn_univ]
    rw [e, Finset.card_univ, Fintype.card_fin] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hM]; exact h
  have hk0' : (16 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have b2 : (B2.card : ℝ) ≤ 1 / 8 * (M : ℝ) ^ n := by
    set z : ℝ := n * (a / m) with hz
    have hz0 : 0 < z := by linarith
    have h := cheb (M := M) n (b := a * r) (Nat.mul_le_mul_right r ham) (τ := z / 2) (by positivity)
    rw [ekr, ← hz] at h
    refine (Nat.cast_le.2 (Finset.card_le_card fun u hu => ?_)).trans (h.trans ?_)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have : (cnt (a * r) u : ℝ) < k₀ := by exact_mod_cast not_le.1 (Finset.mem_filter.1 hu).2
      rw [le_abs]; right; linarith
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]; nlinarith
  have b3 : ∑ p ∈ R, ((B3 p).card : ℝ) ≤ 1 / 8 * (M : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · have : R = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [this, Finset.sum_empty]; positivity
    have hL : (0 : ℝ) < L := by exact_mod_cast h0
    have hp : ∀ p ∈ R, ((B3 p).card : ℝ) ≤ 1 / (8 * L) * (M : ℝ) ^ n := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hR1 p hp
      have h3' : (16 * L : ℝ) ≤ p.2 := by exact_mod_cast h3
      have hp0 : (0 : ℝ) < p.2 := by linarith
      have h := cheb (M := M) n (b := p.1 * r) (Nat.mul_le_mul_right r h1) (τ := p.2 / 2) (by positivity)
      rw [ekr] at h
      refine (Nat.cast_le.2 (Finset.card_le_card fun u hu => ?_)).trans (h.trans ?_)
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have : (p.2 : ℝ) < cnt (p.1 * r) u := by exact_mod_cast not_le.1 (Finset.mem_filter.1 hu).2
        rw [le_abs]; left; linarith
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc _ ≤ ∑ _p ∈ R, 1 / (8 * (L : ℝ)) * (M : ℝ) ^ n := Finset.sum_le_sum hp
      _ = R.card * (1 / (8 * (L : ℝ)) * (M : ℝ) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * (1 / (8 * (L : ℝ)) * (M : ℝ) ^ n) := by gcongr
      _ = _ := by field_simp
  linarith

/-- **From ranks to volumes.** -/
theorem rank_vol {n k₀ m a L : ℕ} (hm : 0 < m) {D E S : Finset α} (hD : D.card = n) (hED : E ⊆ D)
    (hup : ∀ x ∈ E, ∀ y ∈ D, x ≤ y → y ∈ E) (hES : E ⊆ S) (hlow : ∀ x ∈ E, ∀ y ∈ S, y ≤ x → y ∈ E) (hQ : Q ⊆ E)
    {x : α} (hx : x ∈ E) (hk₀ : 16 ≤ k₀) (ham : a ≤ m) (ha : (2 * k₀ : ℝ) ≤ n * (a / m)) (hkm : ∀ z, k z + 1 ≤ m)
    (R : Finset (ℕ × ℕ)) (hR : R.card ≤ L) (hR1 : ∀ p ∈ R, p.1 ≤ m ∧ (n : ℝ) * (p.1 / m) ≤ p.2 / 2 ∧ 16 * L ≤ p.2)
    (P : Finset (Fin n → α)) (hP : P ⊆ LX n D) (h1 : ∀ w ∈ P, ∀ i, w i = x → (i : ℕ) < k₀)
    (h2 : ∀ w ∈ P, ∀ i, w i ∈ Q → ∃ ρ, (k (w i), ρ) ∈ R ∧ ρ ≤ i) :
    3 / 4 * ((P.card : ℝ) * vG S Q k m) ≤ (LX n D).card * vS S Q k m x a := by
  have key : ∀ r : ℕ, (P.card : ℝ) * (3 / 4 - (n : ℝ) ^ 2 / ((m * (r + 1) : ℕ) : ℝ)) * vG S Q k m
      ≤ (LX n D).card * (1 + n / ((m * (r + 1) : ℕ) : ℝ)) ^ n * (vS S Q k m x a + (S.card : ℝ) ^ 2 / ((m * (r + 1) : ℕ) : ℝ)) := by
    intro r
    haveI : NeZero (m * (r + 1)) := ⟨by positivity⟩
    obtain ⟨V, hV0, hV1, hV2, hV3⟩ := good_labels (r := r + 1) hk₀ ham ha R hR hR1
    have e1 := words_labels (M := m * (r + 1)) (hQ.trans hED) (g := fun z => k z * (r + 1)) (hED hx) (a := a * (r + 1)) P hP V hV0
      (fun w hw u hu i hi => (h1 w hw i hi).trans_le (hV1 u hu))
      (fun w hw u hu i hi => by obtain ⟨ρ, hρ, h⟩ := h2 w hw i hi; exact (hV2 u hu _ hρ).trans h)
    have e2 := gs_compare (M := m * (r + 1)) (g := fun z => k z * (r + 1)) hED hup hES hlow hQ hx (a * (r + 1))
    have e3 := vG_le (m := m) (r := r + 1) (hQ.trans hES) hkm
    have e4 := le_vS (m := m) (r := r + 1) (Q := Q) (k := k) (hES hx) a
    have e5 : ((Gd (m * (r + 1)) D Q fun z => k z * (r + 1)).card : ℝ) ≤ vo D * (((m * (r + 1) : ℕ) : ℝ) + n) ^ n := by
      rw [← hD]; exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (le_vo D)
    have e6 : ((LX n D).card : ℝ) = n.factorial * vo D := by
      exact card_LX D hD
    have hv : 0 ≤ vG S Q k m := ENNReal.toReal_nonneg
    have hv' : 0 ≤ vS S Q k m x a := ENNReal.toReal_nonneg
    have e1' : (P.card : ℝ) * V.card ≤ (Gs (m * (r + 1)) D Q (fun z => k z * (r + 1)) x (a * (r + 1))).card * n.factorial := by exact_mod_cast e1
    have e2' : ((Gd (m * (r + 1)) S Q fun z => k z * (r + 1)).card : ℝ) * (Gs (m * (r + 1)) D Q (fun z => k z * (r + 1)) x (a * (r + 1))).card
      ≤ (Gd (m * (r + 1)) D Q fun z => k z * (r + 1)).card * (Gs (m * (r + 1)) S Q (fun z => k z * (r + 1)) x (a * (r + 1))).card := by exact_mod_cast e2
    set M : ℝ := ((m * (r + 1) : ℕ) : ℝ)
    have hM : 0 < M := by positivity
    set gS : ℝ := ((Gd (m * (r + 1)) S Q fun z => k z * (r + 1)).card : ℝ)
    set gD : ℝ := ((Gd (m * (r + 1)) D Q fun z => k z * (r + 1)).card : ℝ)
    set sD : ℝ := ((Gs (m * (r + 1)) D Q (fun z => k z * (r + 1)) x (a * (r + 1))).card : ℝ)
    set sS : ℝ := ((Gs (m * (r + 1)) S Q (fun z => k z * (r + 1)) x (a * (r + 1))).card : ℝ)
    have hvo := (vo_pos D).le
    have hpow : 0 < M ^ n * M ^ S.card := by positivity
    refine le_of_mul_le_mul_right ?_ hpow
    calc _ = (P.card : ℝ) * (M ^ n * (3 / 4 - (n : ℝ) ^ 2 / M)) * (vG S Q k m * M ^ S.card) := by ring
      _ ≤ (P.card : ℝ) * V.card * (vG S Q k m * M ^ S.card) := by gcongr
      _ ≤ sD * n.factorial * gS := by gcongr
      _ = n.factorial * (gS * sD) := by ring
      _ ≤ n.factorial * (gD * sS) := by gcongr
      _ ≤ n.factorial * ((vo D * (M + n) ^ n) * (vS S Q k m x a * M ^ S.card + (S.card : ℝ) ^ 2 * M ^ S.card / M)) := by gcongr
      _ = _ := by
        have : (M + n) ^ n = (1 + n / M) ^ n * M ^ n := by rw [← mul_pow]; congr 1; field_simp
        rw [this, e6]; field_simp
  have hinf : Tendsto (fun r : ℕ => ((m * (r + 1) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).const_mul_atTop' hm)
  have c : ∀ c : ℝ, Tendsto (fun r : ℕ => c / ((m * (r + 1) : ℕ) : ℝ)) atTop (𝓝 0) := fun c => hinf.const_div_atTop c
  have l1 := (((tendsto_const_nhds (x := (3 / 4 : ℝ))).sub (c ((n : ℝ) ^ 2))).const_mul (P.card : ℝ)).mul_const (vG S Q k m)
  have l2 := ((((tendsto_const_nhds (x := (1 : ℝ))).add (c n)).pow n).const_mul ((LX n D).card : ℝ)).mul
    ((tendsto_const_nhds (x := vS S Q k m x a)).add (c ((S.card : ℝ) ^ 2)))
  have := le_of_tendsto_of_tendsto' l1 l2 key
  simp only [sub_zero, add_zero, one_pow, mul_one] at this
  linarith

end Rank

end UniverseBirth
