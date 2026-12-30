/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthBig
public import UniverseBirth.NoPeaks.NoBirthTopStep
public import UniverseBirth.NoFirstEvent.DescentStep

/-!
# The big step for subsets of an infinite order
-/

@[expose] public section

open Finset MeasureTheory

namespace UniverseBirth

open UniverseBirth.LinearExtension UniverseBirth.OrderPolytope Classical

namespace Big

/-- Relabeling the coordinates does not change the volume. -/
lemma vol_relabel {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {A : Set (ι → ℝ)} {B : Set (κ → ℝ)}
    (h : ∀ f ∈ A, (fun j => f (e.symm j)) ∈ B) : volume A ≤ volume B := by
  have h2 := volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) e
  rw [← h2.measure_preimage_equiv B]
  refine measure_mono fun f hf => ?_
  have : MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e f = fun j => f (e.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    exact Equiv.piCongrLeft_apply_apply (fun _ : κ => ℝ) e f i
  rw [Set.mem_preimage, this]; exact h f hf

variable {M : Type*} [PartialOrder M] {ι : Type*} [Fintype ι]

/-- Admissible ranks. -/
def AdmX (B : ι → Set M) (n : ℕ) (K : ℝ) (lam : ι → ℕ) : Prop :=
  (∀ q, lam q ≤ Nat.log 2 n) ∧ ∑ q, ((B q).ncard : ℝ) / 2 ^ lam q ≤ 2 * K

/-- **The big step.** -/
theorem bigStepX {X : Set M} {D : Finset X} (hD : IsLowerSet (D : Set X)) {n k m a : ℕ} (hDn : #D = n) (hk : k ≤ n) (hm : 0 < m)
    {R Q : Set M} (hRX : R ⊆ X) (hR : R.Finite) (hQD : ∀ x ∈ Q, ∃ h : x ∈ X, (⟨x, h⟩ : X) ∈ D)
    (hup : ∀ x ∈ R ∪ Q, ∀ y : X, y ∈ D → x ≤ y → (y : M) ∈ R ∪ Q)
    {B C : ι → Set M} (hC : ∀ q, (C q).Nonempty) (hCQ : ∀ q, C q ⊆ Q) (hcov : ∀ z ∈ Q, ∃ q, z ∈ C q) (hBX : ∀ q, B q ⊆ X)
    (hBk : ∀ q, (B q).Finite → k ≤ (B q).ncard) (hBC : ∀ q, ∀ b ∈ B q, ∀ c ∈ C q, b < c)
    (hB : ∀ q q', q ≠ q' → ∀ b ∈ B q, ∀ b' ∈ B q', ¬ b ≤ b')
    {K : ℝ} (hK : 0 < K) {c : ℕ → ℕ} (hk1 : 64 * (Nat.log 2 n + 2) ≤ k) (ham : a ≤ m) (ha : (2 * k : ℝ) ≤ n * (a / m))
    (hc : ∀ j, k < 2 ^ (j + 1) → j ≤ Nat.log 2 n → c j ≤ m ∧ (n : ℝ) * (c j / m) ≤ ((2 ^ j - 1 : ℕ) : ℝ) / 2)
    {κ : (ι → ℕ) → M → ℕ} (hκ1 : ∀ lam, Monotone (κ lam)) (hκm : ∀ lam z, κ lam z + 1 ≤ m)
    (hκ : ∀ lam, AdmX B n K lam → ∀ z ∈ Q, ∃ q, z ∈ C q ∧ κ lam z = c (lam q))
    {W : (ι → ℕ) → M → ℝ} {g ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∀ lam, AdmX B n K lam → topBad m R Q (κ lam) (W lam) g ≤ ε * (topBounds hm Q (κ lam) (hκ1 lam) (hκm lam)).vol (R ∪ Q))
    (hsm : 1 / K + 2 * ε * (n * (Nat.log 2 n + 1 : ℝ) ^ Fintype.card ι) ≤ 1 / 4) (Y : Set X) :
    ∃ A ⊆ D, IsLowerSet (A : Set X) ∧ #A = k ∧ (∀ x ∈ A, (x : M) ∉ Q) ∧
      (∃ lam, AdmX B n K lam ∧ ∀ x ∈ A, (x : M) ∈ R → W lam x ≤ a / m + g) ∧
      massIn D Y ≤ massIn A Y + 2 * (1 / K + 2 * ε * (n * (Nat.log 2 n + 1 : ℝ) ^ Fintype.card ι)) := by
  let DM : Finset M := D.map (Function.Embedding.subtype _)
  have hDM : ∀ y, y ∈ DM ↔ ∃ h : y ∈ X, (⟨y, h⟩ : X) ∈ D := by
    intro y; simp [DM]
  have hQDM : Q ⊆ DM := fun x hx => (hDM x).2 (hQD x hx)
  have hQf : Q.Finite := DM.finite_toSet.subset hQDM
  let T : Set M := DM ∪ R
  have hT : T.Finite := DM.finite_toSet.union hR
  have : Fintype T := hT.fintype
  have hBD : ∀ q, B q ⊆ DM := fun q b hb => by
    obtain ⟨c, hc⟩ := hC q
    obtain ⟨h1, h2⟩ := hQD c (hCQ q hc)
    exact (hDM b).2 ⟨hBX q hb, hD (show (⟨b, hBX q hb⟩ : X) ≤ ⟨c, h1⟩ from (hBC q b hb c hc).le) h2⟩
  let tr : Set M → Finset T := fun s => univ.filter fun a => (a : M) ∈ s
  have mt : ∀ s (a : T), a ∈ tr s ↔ (a : M) ∈ s := fun s a => by simp [tr]
  have ct : ∀ s, s ⊆ T → #(tr s) = s.ncard := fun s hs => by
    have h1 : Subtype.val '' (tr s : Set T) = s := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩; exact (mt s a).1 ha
      · intro hy; exact ⟨⟨y, hs hy⟩, (mt s _).2 hy, rfl⟩
    conv_rhs => rw [← h1]
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hDT : (DM : Set M) ⊆ T := Set.subset_union_left
  have hRQT : R ∪ Q ⊆ T := Set.union_subset Set.subset_union_right (hQDM.trans hDT)
  have hcD : #(tr DM) = n := by
    rw [ct _ hDT, Set.ncard_coe_finset, card_map, hDn]
  have hadm : ∀ lam, Adm (fun q => tr (B q)) n K lam → AdmX B n K lam := fun lam h => by
    refine ⟨h.1, le_of_eq_of_le ?_ h.2⟩
    exact Finset.sum_congr rfl fun q _ => by rw [ct _ ((hBD q).trans hDT)]
  let e : (tr (R ∪ Q)) ≃ (R ∪ Q : Set M) :=
    { toFun := fun i => ⟨i.1.1, (mt _ _).1 i.2⟩
      invFun := fun i => ⟨⟨i.1, hRQT i.2⟩, (mt _ _).2 i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hRQ : (R ∪ Q).Finite := hR.union hQf
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have v1 : ∀ lam, (topBounds hm Q (κ lam) (hκ1 lam) (hκm lam)).vol (R ∪ Q) ≤ Rank.vG (tr (R ∪ Q)) (tr Q) (fun a => κ lam a) m := fun lam => by
    haveI := hRQ.fintype
    rw [Bounds.vol, Zb_eq, Rank.vG]
    refine ENNReal.toReal_mono (Rank.fin_OPs fun f hf => hf.1) (vol_relabel e.symm fun f hf => ?_)
    refine ⟨⟨fun i => ⟨le_trans (by positivity) (hf.1 (e i)).1, (hf.1 (e i)).2.trans ?_⟩, fun i j hij => hf.2 _ _ hij⟩, fun z hz => ?_⟩
    · change ((m : ℕ) : ℝ) / m ≤ 1
      rw [div_self m0.ne']
    · refine le_trans (le_of_eq ?_) (hf.1 (e z)).1
      have h2 : ∃ q ∈ Q, q ≤ ((e z : (R ∪ Q : Set M)) : M) := ⟨_, (mt _ _).1 hz, le_rfl⟩
      change _ = (((if ∃ q ∈ Q, q ≤ ((e z : (R ∪ Q : Set M)) : M) then κ lam (e z : (R ∪ Q : Set M)) else 0 : ℕ)) : ℝ) / m
      rw [ite_eq_left h2]; rfl
  have v2 : ∀ lam (x : T), (x : M) ∈ R → a / m + g < W lam x →
      Rank.vS (tr (R ∪ Q)) (tr Q) (fun a => κ lam a) m x a ≤ topBad m R Q (κ lam) (W lam) g := fun lam x hx hW => by
    letI := hRQ.fintype
    rw [topBad, dite_eq_left hRQ, Rank.vS]
    refine ENNReal.toReal_mono ?_ (vol_relabel e fun f hf => ?_)
    · refine ne_top_of_le_ne_top (volume_labelings_one (R ∪ Q) ▸ ENNReal.ofReal_ne_top) (measure_mono fun f hf => hf.1)
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hf
      refine ⟨⟨fun i => h1.1 _, fun i j hij => h1.2 _ _ hij⟩, fun z hz => h2 (e.symm z) ((mt _ _).2 hz), ⟨x, Or.inl hx⟩, hx, ?_⟩
      have := h3 (e.symm ⟨x, Or.inl hx⟩) rfl
      change f (e.symm ⟨x, Or.inl hx⟩) + g ≤ W lam x
      linarith
  obtain ⟨A', hA', h1, h2, h3, h4⟩ := bigStep (D := tr DM) (S := tr (R ∪ Q)) (Q := tr Q) (n := n) (k := k) (m := m) (a := a) hcD hk hm
    (fun a ha => (mt _ _).2 (hQDM ((mt _ _).1 ha))) (fun a ha => (mt _ _).2 (Or.inr ((mt _ _).1 ha)))
    (fun x hx _ y hy hxy => by
      obtain ⟨h1, h2⟩ := (hDM _).1 ((mt _ _).1 hy)
      exact (mt _ _).2 (hup x ((mt _ _).1 hx) ⟨y, h1⟩ h2 hxy))
    (fun x hx _ y hy hyx => by
      obtain ⟨h1, h2⟩ := (hDM _).1 ((mt _ _).1 hx)
      have h3 : (y : M) ∈ X := by
        rcases (mt _ _).1 hy with h | h
        · exact hRX h
        · exact (hQD _ h).1
      exact (mt _ _).2 ((hDM _).2 ⟨h3, hD (show (⟨y, h3⟩ : X) ≤ ⟨x, h1⟩ from hyx) h2⟩))
    (B := fun q => tr (B q)) (C := fun q => tr (C q))
    (fun q => by
      obtain ⟨c, hc⟩ := hC q
      exact ⟨⟨c, hDT (hQDM (hCQ q hc))⟩, (mt _ _).2 hc⟩)
    (fun q a ha => (mt _ _).2 (hCQ q ((mt _ _).1 ha)))
    (fun z hz => by obtain ⟨q, hq⟩ := hcov _ ((mt _ _).1 hz); exact ⟨q, (mt _ _).2 hq⟩)
    (fun q a ha => (mt _ _).2 (hBD q ((mt _ _).1 ha)))
    (fun q => by rw [ct _ ((hBD q).trans hDT)]; exact hBk q (DM.finite_toSet.subset (hBD q)))
    (fun q b hb c hc => hBC q b ((mt _ _).1 hb) c ((mt _ _).1 hc))
    (fun q q' hq b hb b' hb' => hB q q' hq b ((mt _ _).1 hb) b' ((mt _ _).1 hb'))
    hK hk1 ham ha hc (κ := fun lam a => κ lam a) (fun lam z => hκm lam z)
    (fun lam hl z hz => by
      obtain ⟨q, h1, h2⟩ := hκ lam (hadm lam hl) z ((mt _ _).1 hz)
      exact ⟨q, (mt _ _).2 h1, h2⟩)
    (W := fun lam a => W lam a) (θ := a / m + g) (ε := ε) hε
    (fun lam hl => (Bounds.vol_pos _ hRQ).trans_le (v1 lam))
    (fun lam hl x hx hxQ hxD hW => by
      have hxR : (x : M) ∈ R := by
        rcases (mt _ _).1 hx with h | h
        · exact h
        · exact absurd ((mt _ _).2 h) hxQ
      exact (v2 lam x hxR hW).trans ((hbad lam (hadm lam hl)).trans (mul_le_mul_of_nonneg_left (v1 lam) hε)))
    hsm ((OrderEmbedding.subtype (· ∈ T)) ⁻¹' (Subtype.val '' Y))
  -- back to the infinite order
  have hmap : (tr DM).map (Function.Embedding.subtype _) = DM := by
    ext y
    simp only [mem_map, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (mt _ a).1 ha
    · intro hy; exact ⟨⟨y, Or.inl hy⟩, (mt _ _).2 hy, rfl⟩
  have hB' : (OrderEmbedding.subtype (· ∈ X)) ⁻¹' (Subtype.val '' Y) = Y :=
    Set.preimage_image_eq Y Subtype.val_injective
  have hmass : ∀ (A : Finset X) (A' : Finset T),
      A'.map (Function.Embedding.subtype _) = A.map (Function.Embedding.subtype _) →
      massIn A' ((OrderEmbedding.subtype (· ∈ T)) ⁻¹' (Subtype.val '' Y)) = massIn A Y := by
    intro A A' h
    have h1 := massIn_map (OrderEmbedding.subtype (· ∈ T)) A' (Subtype.val '' Y)
    have h2 := massIn_map (OrderEmbedding.subtype (· ∈ X)) A (Subtype.val '' Y)
    rw [hB'] at h2
    rw [← h1, ← h2]
    exact congrArg (massIn · (Subtype.val '' Y)) h
  obtain ⟨hA'D, hA'l⟩ := mem_lows.1 hA'
  let A : Finset X := D.filter fun x => ∃ a ∈ A', (a : M) = x
  have mA : ∀ x : X, x ∈ A ↔ x ∈ D ∧ ∃ a ∈ A', (a : M) = x := fun x => mem_filter
  have hAmap : A'.map (Function.Embedding.subtype _) = A.map (Function.Embedding.subtype _) := by
    ext y
    simp only [mem_map, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨h4, h5⟩ := (hDM _).1 ((mt _ a).1 (hA'D ha))
      exact ⟨⟨a, h4⟩, (mA _).2 ⟨h5, a, ha, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨-, a, ha, h⟩ := (mA x).1 hx
      exact ⟨a, ha, h⟩
  have hcA : #A' = #A := by
    have h4 := card_map (s := A') (Function.Embedding.subtype (· ∈ T))
    have h5 := card_map (s := A) (Function.Embedding.subtype (· ∈ X))
    rw [hAmap] at h4
    exact h4.symm.trans h5
  refine ⟨A, filter_subset _ _, ?_, by rw [← hcA]; exact h1, fun x hx hxQ => ?_, ?_, ?_⟩
  · intro x y hyx hx
    obtain ⟨hxD, a, ha, hax⟩ := (mA x).1 (mem_coe.1 hx)
    have hyD : y ∈ D := hD hyx hxD
    have hyT : (y : M) ∈ T := Or.inl ((hDM _).2 ⟨y.2, hyD⟩)
    refine mem_coe.2 ((mA y).2 ⟨hyD, ⟨y, hyT⟩, hA'l a ha ⟨y, hyT⟩
      ((mt _ _).2 ((hDM _).2 ⟨y.2, hyD⟩)) ?_, rfl⟩)
    change (y : M) ≤ a
    rw [hax]; exact hyx
  · obtain ⟨-, a, ha, hax⟩ := (mA x).1 hx
    exact disjoint_left.1 h2 ha ((mt _ _).2 (hax ▸ hxQ))
  · obtain ⟨lam, hl, h5⟩ := h3
    refine ⟨lam, hadm lam hl, fun x hx hxR => ?_⟩
    obtain ⟨-, a, ha, hax⟩ := (mA x).1 hx
    have := h5 a ha ((mt _ _).2 (Or.inl (hax ▸ hxR)))
    rwa [hax] at this
  · rw [hmass D (tr DM) hmap, hmass A A' hAmap] at h4
    exact h4

end Big

end UniverseBirth
