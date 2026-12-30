/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.FirstElements
public import UniverseBirth.NoFirstEvent.CompareLabels
public import UniverseBirth.Labeling.LogVolume

/-!
# Ranks and labels, when some labels are bounded below

The probability that an element `x` of a finite order `D` has a small rank, while the elements of `Q` have large
ranks, is bounded with the volume of the labelings of another order `S`, where the label of `x` is small and those of
the elements of `Q` are bounded below. The comparison of `D` and `S` is the FKG inequality on maps to `Fin M`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace UniverseBirth

open UniverseBirth.LinearExtension Classical

namespace Rank

/-! ### Independent labels -/

section Indep

variable {β : Type*} [Fintype β]

lemma sum_cons {n : ℕ} (F : (Fin (n + 1) → β) → ℝ) : ∑ u, F u = ∑ b : β, ∑ u : Fin n → β, F (Fin.cons b u) := by
  rw [← Finset.sum_product']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => β) _ _ fun p => rfl).symm

lemma sum_lin (φ : β → ℝ) (h0 : ∑ b, φ b = 0) (n : ℕ) : ∑ u : Fin n → β, ∑ i, φ (u i) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, ih, Finset.sum_const, add_zero]
    rw [← Finset.smul_sum, h0, smul_zero]

lemma sum_sq (φ : β → ℝ) (h0 : ∑ b, φ b = 0) (n : ℕ) :
    (Fintype.card β : ℝ) * ∑ u : Fin n → β, (∑ i, φ (u i)) ^ 2 = n * (Fintype.card β : ℝ) ^ n * ∑ b, φ b ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_cons]
    have e : ∀ b : β, ∑ u : Fin n → β, (∑ i, φ ((Fin.cons b u : Fin (n + 1) → β) i)) ^ 2 =
        (Fintype.card β : ℝ) ^ n * φ b ^ 2 + ∑ u : Fin n → β, (∑ i, φ (u i)) ^ 2 := by
      intro b
      have e1 : ∀ u : Fin n → β, (∑ i, φ ((Fin.cons b u : Fin (n + 1) → β) i)) ^ 2 =
          φ b ^ 2 + 2 * φ b * (∑ i, φ (u i)) + (∑ i, φ (u i)) ^ 2 := by
        intro u; simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
      simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_lin φ h0 n, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_add, ← mul_assoc, ih]; push_cast; ring

end Indep

variable {M : ℕ} [NeZero M]

/-- The number of small labels. -/
noncomputable def cnt {n : ℕ} (b : ℕ) (u : Fin n → Fin M) : ℕ := (Finset.univ.filter fun i => (u i : ℕ) < b).card

/-- **Second moment.** -/
lemma cheb (n : ℕ) {b : ℕ} (hb : b ≤ M) {τ : ℝ} (hτ : 0 < τ) :
    ((Finset.univ.filter fun u : Fin n → Fin M => τ ≤ |(cnt b u : ℝ) - n * (b / M)|).card : ℝ) ≤
      n * (b / M) / τ ^ 2 * (M : ℝ) ^ n := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  set p : ℝ := b / M with hp
  have hcard : (Finset.univ.filter fun x : Fin M => (x : ℕ) < b).card = b := by
    rw [Fin.card_filter_val_lt]; exact min_eq_right hb
  have hs1 : ∑ x : Fin M, (if (x : ℕ) < b then (1 : ℝ) else 0) = b := by
    rw [Finset.sum_boole, hcard]
  have h0 : ∑ x : Fin M, ((if (x : ℕ) < b then (1 : ℝ) else 0) - p) = 0 := by
    rw [Finset.sum_sub_distrib, hs1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hp]
    field_simp; ring
  have h2 : ∑ x : Fin M, ((if (x : ℕ) < b then (1 : ℝ) else 0) - p) ^ 2 ≤ b := by
    have e : ∀ x : Fin M, ((if (x : ℕ) < b then (1 : ℝ) else 0) - p) ^ 2 =
        (1 - p) * (if (x : ℕ) < b then (1 : ℝ) else 0) - p * ((if (x : ℕ) < b then (1 : ℝ) else 0) - p) := by
      intro x; split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1]
    have h0' : (b : ℝ) - ∑ _x : Fin M, p = 0 := by rw [← hs1, ← Finset.sum_sub_distrib]; exact h0
    rw [h0']
    have : 0 ≤ p := by positivity
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith
  have h3 := sum_sq (fun x : Fin M => (if (x : ℕ) < b then (1 : ℝ) else 0) - p) h0 n
  rw [Fintype.card_fin] at h3
  have h4 : ∑ u : Fin n → Fin M, (∑ i, ((if (u i : ℕ) < b then (1 : ℝ) else 0) - p)) ^ 2 ≤ n * p * (M : ℝ) ^ n := by
    rw [← mul_le_mul_iff_right₀ hM, h3, hp]
    calc _ ≤ n * (M : ℝ) ^ n * b := by gcongr
      _ = _ := by field_simp
  have h5 : ∀ u : Fin n → Fin M, ∑ i, ((if (u i : ℕ) < b then (1 : ℝ) else 0) - p) = (cnt b u : ℝ) - n * p := by
    intro u
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  simp only [h5] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ h4
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum fun u hu => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => sq_nonneg _)
  rw [← sq_abs ((cnt b u : ℝ) - n * p)]
  exact pow_le_pow_left₀ hτ.le (Finset.mem_filter.1 hu).2 2

variable {α : Type*} [Fintype α]

/-- The maps that vanish out of `T`. -/
noncomputable def sup0 (M : ℕ) [NeZero M] (T : Finset α) : Finset (α → Fin M) := Finset.univ.filter fun f => ∀ i ∉ T, f i = 0

lemma card_sup0 (T : Finset α) : (sup0 M T).card = M ^ T.card := by
  have : sup0 M T = Fintype.piFinset fun i => if i ∈ T then (Finset.univ : Finset (Fin M)) else {0} := by
    ext f
    simp only [sup0, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ T <;> simp [h]
  rw [this, Fintype.card_piFinset]
  have : ∀ i, (if i ∈ T then (Finset.univ : Finset (Fin M)) else {0}).card = if i ∈ T then M else 1 := by
    intro i; split_ifs <;> simp
  simp only [this, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Few maps are not injective. -/
lemma card_ties (T : Finset α) : (((sup0 M T).filter fun f => ¬ InjOn f T).card : ℝ) * M ≤ (T.card : ℝ) ^ 2 * (M : ℝ) ^ T.card := by
  have h1 : ((sup0 M T).filter fun f => ¬ InjOn f T).card ≤ ∑ p ∈ (T ×ˢ T).filter fun p => p.1 ≠ p.2, M ^ (T.card - 1) := by
    refine le_trans ?_ ((Finset.card_biUnion_le (t := fun p : α × α => (sup0 M T).filter fun f => f p.1 = f p.2)).trans
      (Finset.sum_le_sum fun p hp => ?_))
    · refine Finset.card_le_card fun f hf => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
      rw [InjOn] at h2; push Not at h2
      obtain ⟨i, hi, j, hj, hij, hne⟩ := h2
      exact Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, hne⟩, Finset.mem_filter.2 ⟨h1, hij⟩⟩
    · obtain ⟨hp, hne⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      rw [← Finset.card_erase_of_mem hp2, ← card_sup0]
      refine Finset.card_le_card_of_injOn (fun f i => if i = p.2 then 0 else f i) ?_ ?_
      · intro f hf
        have hf := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).1).2
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => ?_⟩)
        dsimp only
        split_ifs with h
        · rfl
        · exact hf i fun h' => hi (Finset.mem_erase.2 ⟨h, h'⟩)
      · intro f hf g hg hfg
        have hf := (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).2
        have hg := (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2
        have key : ∀ i, i ≠ p.2 → f i = g i := fun i hi => by simpa [hi] using congrFun hfg i
        funext i
        by_cases h : i = p.2
        · rw [h, ← hf, ← hg]; exact key _ hne
        · exact key i h
  rw [Finset.sum_const, smul_eq_mul] at h1
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have h2 : ((T ×ˢ T).filter fun p => p.1 ≠ p.2).card ≤ T.card ^ 2 := by
    refine (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, sq])
  have e : M ^ T.card = M ^ (T.card - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel hT.card_pos]
  have h3 : ((sup0 M T).filter fun f => ¬ InjOn f T).card * M ≤ T.card ^ 2 * M ^ T.card := by
    rw [e, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_right _ h2))
  exact_mod_cast h3

variable [PartialOrder α]

/-! ### The comparison of two orders, with lower bounds on some labels -/

/-- The maps that are over `g` on `Q`. -/
noncomputable def Gd (M : ℕ) [NeZero M] (T Q : Finset α) (g : α → ℕ) : Finset (α → Fin M) :=
  (Cm M T).filter fun f => ∀ z ∈ Q, g z ≤ (f z : ℕ)

/-- The same with a small value at `x`. -/
noncomputable def Gs (M : ℕ) [NeZero M] (T Q : Finset α) (g : α → ℕ) (x : α) (m : ℕ) : Finset (α → Fin M) :=
  (Gd M T Q g).filter fun f => (f x : ℕ) < m

lemma Gd_lat (E Q : Finset α) (g : α → ℕ) : (∀ a ∈ Gd M E Q g, ∀ b ∈ Gd M E Q g, a ⊓ b ∈ Gd M E Q g) ∧
    ∀ a ∈ Gd M E Q g, ∀ b ∈ Gd M E Q g, a ⊔ b ∈ Gd M E Q g := by
  constructor
  · intro a ha b hb
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
    rw [mem_Cm] at ha hb
    refine Finset.mem_filter.2 ⟨mem_Cm.2 ⟨fun i hi j hj hij => inf_le_inf (ha.1 i hi j hj hij) (hb.1 i hi j hj hij),
      fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩, fun z hz => ?_⟩
    rcases le_total (a z) (b z) with h | h
    · rw [Pi.inf_apply, inf_eq_left.2 h]; exact ha' z hz
    · rw [Pi.inf_apply, inf_eq_right.2 h]; exact hb' z hz
  · intro a ha b hb
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
    rw [mem_Cm] at ha hb
    refine Finset.mem_filter.2 ⟨mem_Cm.2 ⟨fun i hi j hj hij => sup_le_sup (ha.1 i hi j hj hij) (hb.1 i hi j hj hij),
      fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩, fun z hz => ?_⟩
    exact (ha' z hz).trans (Fin.le_def.1 le_sup_left)

variable {Q : Finset α} {g : α → ℕ}

/-- Points below raise the labels. -/
lemma gs_up {D E : Finset α} (hE : E ⊆ D) (hup : ∀ x ∈ E, ∀ y ∈ D, x ≤ y → y ∈ E) (hQ : Q ⊆ E) {x : α}
    (hx : x ∈ E) (m : ℕ) : (Gd M E Q g).card * (Gs M D Q g x m).card ≤ (Gd M D Q g).card * (Gs M E Q g x m).card := by
  set U := D \ E
  have hUD : U ⊆ D := Finset.sdiff_subset
  have hDU : D \ U = E := Finset.sdiff_sdiff_eq_self hE
  have key := neg_corr (Gd M E Q g) (Gd_lat E Q g).1 (Gd_lat E Q g).2
    (fun h => ((lo M U E h).card : ℝ)) (fun h => if (h x : ℕ) < m then (1 : ℝ) else 0)
    (fun h => Nat.cast_nonneg _) (fun a b hab => Nat.cast_le.2 (lo_mono U E hab))
    (fun a b hab => by
      have h : (a x : ℕ) ≤ b x := hab x
      dsimp only
      split_ifs <;> first | omega | norm_num)
    1 (fun h => by split_ifs <;> norm_num)
  have c1 : ((Gs M D Q g x m).card : ℝ)
      ≤ ∑ h ∈ Gd M E Q g, ((lo M U E h).card : ℝ) * (if (h x : ℕ) < m then (1 : ℝ) else 0) := by
    have e : ∑ h ∈ Gd M E Q g, ((lo M U E h).card : ℝ) * (if (h x : ℕ) < m then (1 : ℝ) else 0)
        = ((∑ h ∈ Gs M E Q g x m, (lo M U E h).card : ℕ) : ℝ) := by
      rw [Gs, Finset.sum_filter]; push_cast
      exact Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
    rw [e, Nat.cast_le, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun f => ⟨rs E f, rs U f⟩) ?_ ?_
    · intro f hf
      obtain ⟨hf, hfx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hf)
      obtain ⟨hf, hfQ⟩ := Finset.mem_filter.1 hf
      refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨rs_mem hE hf, fun z hz => ?_⟩, ?_⟩,
        Finset.mem_filter.2 ⟨rs_mem hUD hf, fun i hi j hj hij => ?_⟩⟩)
      · simpa only [rs, hQ hz, ite_true] using hfQ z hz
      · simpa only [rs, hx, ite_true] using hfx
      · simpa only [rs, hi, hj, ite_true] using (mem_Cm.1 hf).1 i (hUD hi) j (hE hj) hij
    · intro f hf g' hg hfg
      have hf := (mem_Cm.1 (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).1).1).2
      have hg := (mem_Cm.1 (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).1).1).2
      simp only [Sigma.mk.injEq, heq_eq_eq] at hfg
      funext y
      have e1 := congrFun hfg.1 y
      have e2 := congrFun hfg.2 y
      by_cases hD : y ∈ D
      · by_cases hy : y ∈ E
        · simpa [rs, hy] using e1
        · simpa [rs, U, hy, hD] using e2
      · rw [hf y hD, hg y hD]
  have c2 : ∑ h ∈ Gd M E Q g, ((lo M U E h).card : ℝ) ≤ (Gd M D Q g).card := by
    norm_cast
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => gl U p.2 p.1) ?_ ?_
    · rintro ⟨h, k⟩ hp
      obtain ⟨hh, hk⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      obtain ⟨hh, hQh⟩ := Finset.mem_filter.1 hh
      obtain ⟨hk, hkh⟩ := Finset.mem_filter.1 hk
      rw [mem_Cm] at hh hk
      have hUE : ∀ i ∈ D, i ∉ U → i ∈ E := fun i hi h => by
        by_contra h'; exact h (Finset.mem_sdiff.2 ⟨hi, h'⟩)
      have hEU : ∀ i ∈ E, i ∉ U := fun i hi h => (Finset.mem_sdiff.1 h).2 hi
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_Cm.2 ⟨fun i hi j hj hij => ?_, fun i hi => ?_⟩, fun z hz => ?_⟩)
      · simp only [gl]
        by_cases hiU : i ∈ U <;> by_cases hjU : j ∈ U
        · simp only [hiU, hjU, ite_true]; exact hk.1 i hiU j hjU hij
        · simp only [hiU, hjU, ite_true, ite_false]; exact hkh i hiU j (hUE j hj hjU) hij
        · exact absurd (hup i (hUE i hi hiU) j hj hij) (Finset.mem_sdiff.1 hjU).2
        · simp only [hiU, hjU, ite_false]; exact hh.1 i (hUE i hi hiU) j (hUE j hj hjU) hij
      · have h1 : i ∉ U := fun h => hi (hUD h)
        simp only [gl, h1, ite_false]; exact hh.2 i fun h => hi (hE h)
      · simp only [gl, hEU z (hQ hz), ite_false]; exact hQh z hz
    · rintro ⟨h, k⟩ hp ⟨h', k'⟩ hp' he
      obtain ⟨hh, hk⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      obtain ⟨hh', hk'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp')
      have hh := (mem_Cm.1 (Finset.mem_filter.1 hh).1).2
      have hh' := (mem_Cm.1 (Finset.mem_filter.1 hh').1).2
      have hk := (mem_Cm.1 (Finset.mem_filter.1 hk).1).2
      have hk' := (mem_Cm.1 (Finset.mem_filter.1 hk').1).2
      have e := fun y => congrFun he y
      simp only [gl] at e hh hh' hk hk'
      have e1 : h = h' := by
        funext y
        by_cases hy : y ∈ U
        · rw [hh y (Finset.mem_sdiff.1 hy).2, hh' y (Finset.mem_sdiff.1 hy).2]
        · simpa [hy] using e y
      have e2 : k = k' := by
        funext y
        by_cases hy : y ∈ U
        · simpa [hy] using e y
        · rw [hk y hy, hk' y hy]
      rw [e1, e2]
  have c3 : ∑ h ∈ Gd M E Q g, (if (h x : ℕ) < m then (1 : ℝ) else 0) = (Gs M E Q g x m).card := by
    rw [Gs, Finset.card_filter]; push_cast; rfl
  rw [c3] at key
  have := (mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg (Gd M E Q g).card)).trans
    (key.trans (mul_le_mul_of_nonneg_right c2 (Nat.cast_nonneg _)))
  exact_mod_cast this

/-- Points above lower the labels. -/
lemma gs_low {S E : Finset α} (hE : E ⊆ S) (hlow : ∀ x ∈ E, ∀ y ∈ S, y ≤ x → y ∈ E) (hQ : Q ⊆ E) {x : α}
    (hx : x ∈ E) (m : ℕ) : (Gd M S Q g).card * (Gs M E Q g x m).card ≤ (Gd M E Q g).card * (Gs M S Q g x m).card := by
  set F := S \ E
  have hFS : F ⊆ S := Finset.sdiff_subset
  have key := neg_corr (Gd M E Q g) (Gd_lat E Q g).1 (Gd_lat E Q g).2
    (fun h => if ¬ (h x : ℕ) < m then (1 : ℝ) else 0) (fun h => ((up M F E h).card : ℝ))
    (fun h => by split_ifs <;> norm_num)
    (fun a b hab => by
      have h : (a x : ℕ) ≤ b x := hab x
      dsimp only
      split_ifs <;> first | omega | norm_num)
    (fun a b hab => Nat.cast_le.2 (up_anti F E hab))
    ((Finset.univ : Finset (α → Fin M)).card : ℝ)
    (fun h => Nat.cast_le.2 (Finset.card_le_card (Finset.subset_univ _)))
  have hSE : ∀ i ∈ S, i ∉ F → i ∈ E := fun i hi h => by by_contra h'; exact h (Finset.mem_sdiff.2 ⟨hi, h'⟩)
  have hEF : ∀ i ∈ E, i ∉ F := fun i hi h => (Finset.mem_sdiff.1 h).2 hi
  have c1 : (((Gd M S Q g).filter fun f => ¬ (f x : ℕ) < m).card : ℝ)
      ≤ ∑ h ∈ Gd M E Q g, (if ¬ (h x : ℕ) < m then (1 : ℝ) else 0) * ((up M F E h).card : ℝ) := by
    have e : ∑ h ∈ Gd M E Q g, (if ¬ (h x : ℕ) < m then (1 : ℝ) else 0) * ((up M F E h).card : ℝ)
        = ((∑ h ∈ (Gd M E Q g).filter fun f => ¬ (f x : ℕ) < m, (up M F E h).card : ℕ) : ℝ) := by
      rw [Finset.sum_filter]; push_cast
      exact Finset.sum_congr rfl fun h _ => by split_ifs <;> simp
    rw [e, Nat.cast_le, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun f => ⟨rs E f, rs F f⟩) ?_ ?_
    · intro f hf
      obtain ⟨hf, hfx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hf)
      obtain ⟨hf, hfQ⟩ := Finset.mem_filter.1 hf
      refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨rs_mem hE hf, fun z hz => ?_⟩, ?_⟩,
        Finset.mem_filter.2 ⟨rs_mem hFS hf, fun i hi j hj hij => ?_⟩⟩)
      · simpa only [rs, hQ hz, ite_true] using hfQ z hz
      · simpa only [rs, hx, ite_true] using hfx
      · simpa only [rs, hi, hj, ite_true] using (mem_Cm.1 hf).1 i (hE hi) j (hFS hj) hij
    · intro f hf g' hg hfg
      have hf := (mem_Cm.1 (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).1).1).2
      have hg := (mem_Cm.1 (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).1).1).2
      simp only [Sigma.mk.injEq, heq_eq_eq] at hfg
      funext y
      have e1 := congrFun hfg.1 y
      have e2 := congrFun hfg.2 y
      by_cases hD : y ∈ S
      · by_cases hy : y ∈ E
        · simpa [rs, hy] using e1
        · simpa [rs, F, hy, hD] using e2
      · rw [hf y hD, hg y hD]
  have c2 : ∑ h ∈ Gd M E Q g, ((up M F E h).card : ℝ) ≤ (Gd M S Q g).card := by
    norm_cast
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => gl F p.2 p.1) ?_ ?_
    · rintro ⟨h, k⟩ hp
      obtain ⟨hh, hk⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      obtain ⟨hh, hQh⟩ := Finset.mem_filter.1 hh
      obtain ⟨hk, hkh⟩ := Finset.mem_filter.1 hk
      rw [mem_Cm] at hh hk
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_Cm.2 ⟨fun i hi j hj hij => ?_, fun i hi => ?_⟩, fun z hz => ?_⟩)
      · simp only [gl]
        by_cases hiU : i ∈ F <;> by_cases hjU : j ∈ F
        · simp only [hiU, hjU, ite_true]; exact hk.1 i hiU j hjU hij
        · exact absurd (hlow j (hSE j hj hjU) i hi hij) (Finset.mem_sdiff.1 hiU).2
        · simp only [hiU, hjU, ite_true, ite_false]; exact hkh i (hSE i hi hiU) j hjU hij
        · simp only [hiU, hjU, ite_false]; exact hh.1 i (hSE i hi hiU) j (hSE j hj hjU) hij
      · have h1 : i ∉ F := fun h => hi (hFS h)
        simp only [gl, h1, ite_false]; exact hh.2 i fun h => hi (hE h)
      · simp only [gl, hEF z (hQ hz), ite_false]; exact hQh z hz
    · rintro ⟨h, k⟩ hp ⟨h', k'⟩ hp' he
      obtain ⟨hh, hk⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      obtain ⟨hh', hk'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp')
      have hh := (mem_Cm.1 (Finset.mem_filter.1 hh).1).2
      have hh' := (mem_Cm.1 (Finset.mem_filter.1 hh').1).2
      have hk := (mem_Cm.1 (Finset.mem_filter.1 hk).1).2
      have hk' := (mem_Cm.1 (Finset.mem_filter.1 hk').1).2
      have e := fun y => congrFun he y
      simp only [gl] at e hh hh' hk hk'
      have e1 : h = h' := by
        funext y
        by_cases hy : y ∈ F
        · rw [hh y (Finset.mem_sdiff.1 hy).2, hh' y (Finset.mem_sdiff.1 hy).2]
        · simpa [hy] using e y
      have e2 : k = k' := by
        funext y
        by_cases hy : y ∈ F
        · simpa [hy] using e y
        · rw [hk y hy, hk' y hy]
      rw [e1, e2]
  have c3 : ∑ h ∈ Gd M E Q g, (if ¬ (h x : ℕ) < m then (1 : ℝ) else 0)
      = ((Gd M E Q g).filter fun f => ¬ (f x : ℕ) < m).card := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [c3] at key
  have h := (mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg (Gd M E Q g).card)).trans
    (key.trans (mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg _)))
  have s1 : ((Gs M S Q g x m).card : ℝ) + ((Gd M S Q g).filter fun f => ¬ (f x : ℕ) < m).card = (Gd M S Q g).card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have s2 : ((Gs M E Q g x m).card : ℝ) + ((Gd M E Q g).filter fun f => ¬ (f x : ℕ) < m).card = (Gd M E Q g).card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have : ((Gd M S Q g).card : ℝ) * (Gs M E Q g x m).card ≤ (Gd M E Q g).card * (Gs M S Q g x m).card := by
    rw [← eq_sub_iff_add_eq'] at s1 s2
    rw [s1, s2] at h
    nlinarith
  exact_mod_cast this

/-- **The comparison.** -/
theorem gs_compare {D E S : Finset α} (hED : E ⊆ D) (hup : ∀ x ∈ E, ∀ y ∈ D, x ≤ y → y ∈ E)
    (hES : E ⊆ S) (hlow : ∀ x ∈ E, ∀ y ∈ S, y ≤ x → y ∈ E) (hQ : Q ⊆ E) {x : α} (hx : x ∈ E) (m : ℕ) :
    (Gd M S Q g).card * (Gs M D Q g x m).card ≤ (Gd M D Q g).card * (Gs M S Q g x m).card := by
  rcases Nat.eq_zero_or_pos (Gd M E Q g).card with h0 | h0
  · -- no map on `E`: no map on `D`
    have : (Gd M D Q g).card = 0 := by
      rw [Finset.card_eq_zero] at h0 ⊢
      refine Finset.eq_empty_of_forall_notMem fun f hf => ?_
      obtain ⟨hf, hfQ⟩ := Finset.mem_filter.1 hf
      exact Finset.notMem_empty (rs E f) (h0 ▸ Finset.mem_filter.2 ⟨rs_mem hED hf, fun z hz => by
        simpa only [rs, hQ hz, ite_true] using hfQ z hz⟩)
    have h2 : (Gs M D Q g x m).card = 0 := Nat.le_zero.1 (this ▸ Finset.card_filter_le _ _)
    rw [h2, mul_zero]; exact Nat.zero_le _
  · have a := gs_up (M := M) (g := g) hED hup hQ hx m
    have b := gs_low (M := M) (g := g) hES hlow hQ hx m
    refine Nat.le_of_mul_le_mul_left ?_ h0
    calc _ = (Gd M S Q g).card * ((Gd M E Q g).card * (Gs M D Q g x m).card) := by ring
      _ ≤ (Gd M S Q g).card * ((Gd M D Q g).card * (Gs M E Q g x m).card) := Nat.mul_le_mul_left _ a
      _ = (Gd M D Q g).card * ((Gd M S Q g).card * (Gs M E Q g x m).card) := by ring
      _ ≤ (Gd M D Q g).card * ((Gd M E Q g).card * (Gs M S Q g x m).card) := Nat.mul_le_mul_left _ b
      _ = _ := by ring

end Rank

end UniverseBirth
