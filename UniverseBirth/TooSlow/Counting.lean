/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.Escape
public import UniverseBirth.NoFirstEvent.SlowGrowth
public import UniverseBirth.TooSlow.Statement

/-!
# Counting above the first births, and volumes of pasts
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Classical Expansion

/-- **Counting above the places.** Only the elements above a possible first birth are counted. -/
lemma counting_up {P : Type*} [PartialOrder P] {ι : Type*} (Y : Finset ι) (D : ι → Finset P)
    (B : ι → Set P) {K : ℕ}
    (hK : 0 < K) (hc : ∀ y ∈ Y, (D y).card = K) (hl : ∀ y ∈ Y, IsLowerSet (D y : Set P))
    (hB : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → Disjoint (B y) (B z)) {ε : ℝ}
    (h : ∀ y ∈ Y, ε ≤ massIn (D y) (B y)) :
    ε * K * Y.card ≤
      ((Y.biUnion D).filter fun x => ∃ y ∈ Y, ∃ f ∈ D y, f ∈ B y ∧ f ≤ x).card := by
  set U := Y.biUnion D
  have hU : IsLowerSet (U : Set P) := by
    intro x z hzx hx
    obtain ⟨y, hy, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y, hy, hl y hy hzx hx⟩)
  set p : P → Prop := fun x => ∃ y ∈ Y, ∃ f ∈ D y, f ∈ B y ∧ f ≤ x
  set A := U.filter fun x => ¬ p x
  have hAU : A ⊆ U := Finset.filter_subset _ _
  have hA : IsLowerSet (A : Set P) := by
    intro x z hzx hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hU hzx h1, fun h3 => h2 ?_⟩)
    obtain ⟨y, hy, f, hf, hfB, hfz⟩ := h3
    exact ⟨y, hy, f, hf, hfB, hfz.trans hzx⟩
  have h1 : ∀ y ∈ Y, ε * K ≤ ∑ x ∈ D y with x ∈ B y, r U x := by
    intro y hy
    have hne : (D y).Nonempty := Finset.card_pos.1 ((hc y hy).symm ▸ hK)
    have hs : D y ⊆ U := Finset.subset_biUnion_of_mem D hy
    calc ε * K ≤ massIn (D y) (B y) * K := mul_le_mul_of_nonneg_right (h y hy) (Nat.cast_nonneg _)
      _ = ∑ x ∈ D y with x ∈ B y, r (D y) x := by
        rw [massIn, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [r, hc y hy, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x hx =>
        (contraction hs hne (hl y hy) hU).1 x (Finset.mem_filter.1 hx).1
  have h2 : (A.card : ℝ) ≤ ∑ x ∈ A, r U x := by
    rw [← sum_r A]
    rcases A.eq_empty_or_nonempty with h0 | h0
    · rw [h0]; simp
    · exact Finset.sum_le_sum fun x hx => (contraction hAU h0 hA hU).1 x hx
  have h3 : ∑ x ∈ U with p x, r U x + ∑ x ∈ A, r U x = U.card := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_r]
  have h4 : ((U.filter p).card : ℝ) + A.card = U.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) p
  have h5 : ε * K * Y.card ≤ ∑ x ∈ U with p x, r U x := by
    calc ε * K * Y.card = ∑ y ∈ Y, ε * K := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ Y, ∑ x ∈ D y with x ∈ B y, r U x := Finset.sum_le_sum h1
      _ = ∑ x ∈ Y.biUnion (fun y => (D y).filter (· ∈ B y)), r U x := by
        rw [Finset.sum_biUnion]
        intro y hy z hz hyz
        refine Finset.disjoint_left.2 fun x hx hx' => ?_
        exact Set.disjoint_left.1 (hB y hy z hz hyz) (Finset.mem_filter.1 hx).2
          (Finset.mem_filter.1 hx').2
      _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => r_nonneg U x
        obtain ⟨y, hy, hx⟩ := Finset.mem_biUnion.1 hx
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, a⟩, y, hy, x, a, b, le_rfl⟩
  change ε * K * Y.card ≤ ((U.filter p).card : ℝ)
  linarith

/-- The same for the event `Bad`. -/
lemma counting_up_bad {M : Type*} [PartialOrder M] {S : Set M} {ι : Type*} (Y : Finset ι)
    (C B : ι → Set M) {K : ℕ} (hK : 0 < K) {ε : ℝ} (h : ∀ y ∈ Y, Bad S (C y) (B y) K ε)
    (hB : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → Disjoint (B y) (B z)) :
    ∃ U : Finset M, (∀ x ∈ U, x ∈ S ∧ (∃ y ∈ Y, ∃ f ∈ B y, f ≤ x) ∧ (S ∩ Iic x).encard ≤ K) ∧
      ε * K * Y.card ≤ U.card := by
  have h' : ∀ y, ∃ D : Finset M, y ∈ Y → (D : Set M) ⊆ S ∩ C y ∧
      (∀ x ∈ D, ∀ z ∈ S, z ≤ x → z ∈ D) ∧ D.card = K ∧ ε < massIn D (B y) := fun y => by
    by_cases hy : y ∈ Y
    · obtain ⟨D, hD⟩ := h y hy; exact ⟨D, fun _ => hD⟩
    · exact ⟨∅, fun h => absurd h hy⟩
  choose D hD using h'
  let i : S ↪o M := OrderEmbedding.subtype _
  let D₁ : ι → Finset S := fun y => (D y).subtype (· ∈ S)
  have hD₁ : ∀ y ∈ Y, (D₁ y).map i.toEmbedding = D y := fun y hy =>
    Finset.subtype_map_of_mem fun x hx => ((hD y hy).1 hx).1
  have hc := counting_up (P := S) Y D₁ (fun y => i ⁻¹' B y) hK
    (fun y hy => by rw [← (hD y hy).2.2.1, ← hD₁ y hy, Finset.card_map])
    (fun y hy x z hzx hx => Finset.mem_coe.2 (Finset.mem_subtype.2
      ((hD y hy).2.1 x (Finset.mem_subtype.1 (Finset.mem_coe.1 hx)) z z.2 hzx)))
    (fun y hy z hz hyz => (hB y hy z hz hyz).preimage i) (ε := ε) (fun y hy => by
      have := (hD y hy).2.2.2
      rw [← hD₁ y hy, massIn_map] at this
      exact this.le)
  refine ⟨((Y.biUnion D₁).filter fun x => ∃ y ∈ Y, ∃ f ∈ D₁ y, f ∈ i ⁻¹' B y ∧ f ≤ x).map
    i.toEmbedding, fun x hx => ?_, by rw [Finset.card_map]; convert hc⟩
  obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨hx', y', hy', f, -, hf, hfx⟩ := Finset.mem_filter.1 hx'
  obtain ⟨y, hy, hx'⟩ := Finset.mem_biUnion.1 hx'
  have hx : (x : M) ∈ D y := Finset.mem_subtype.1 hx'
  refine ⟨x.2, ⟨y', hy', f, hf, hfx⟩, ?_⟩
  have h1 : S ∩ Iic (x : M) ⊆ D y := fun z hz => (hD y hy).2.1 x hx z hz.1 hz.2
  refine (encard_le_encard h1).trans ?_
  rw [encard_coe_eq_coe_finsetCard, (hD y hy).2.2.1]

variable {E : Expansion} {d : ℕ}

/-- The volume of a past, by slices. -/
lemma vol_past (x : E.Spacetime d) : E.vol d (Iic x) =
    ∫⁻ s in E.I ∩ Iic x.time, ENNReal.ofReal (E.a s ^ d) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (E.eta s x.time)) := by
  have hm : AEMeasurable (fun s => ENNReal.ofReal (E.a s ^ d)) (volume.restrict E.I) :=
    measurable_pow_a
  obtain ⟨S, hS, hsub, hmem, hvol⟩ : ∃ S : Set (ℝ × EuclideanSpace ℝ (Fin d)), MeasurableSet S ∧
      S ⊆ E.I ×ˢ univ ∧ (∀ s ∈ E.I, ∀ y, (s, y) ∈ S ↔
        s ≤ x.time ∧ ‖x.position - y‖ ≤ E.eta s x.time) ∧ E.vol d (Iic x) =
      (volume.withDensity fun p : ℝ × EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (E.a p.1 ^ d)) S := by
    let val : E.Spacetime d → ℝ × EuclideanSpace ℝ (Fin d) := Subtype.val
    let J : Set (E.Spacetime d) := Iic x
    refine ⟨val '' J, (E.measurableEmbedding_val d).measurableSet_image.2 (measurableSet_past x), ?_,
      fun s hs y => ?_, (E.measurableEmbedding_val d).comap_apply _ _⟩
    · rintro _ ⟨p, _, rfl⟩; exact ⟨p.2, mem_univ _⟩
    · constructor
      · rintro ⟨p, hp, hpe⟩
        have a1 : p.time = s := congrArg Prod.fst hpe
        have a2 : p.position = y := congrArg Prod.snd hpe
        have := Expansion.le_def.1 (show p ≤ x from hp)
        rwa [a1, a2] at this
      · intro h
        let p : E.Spacetime d := ⟨(s, y), hs⟩
        exact ⟨p, (⟨h.1, h.2⟩ : p ≤ x), rfl⟩
  rw [hvol]
  have key : ∀ S : Set (ℝ × EuclideanSpace ℝ (Fin d)), MeasurableSet S → S ⊆ E.I ×ˢ univ →
      (volume.withDensity fun p : ℝ × EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (E.a p.1 ^ d)) S
      = ∫⁻ s in E.I, ∫⁻ y, S.indicator (fun p => ENNReal.ofReal (E.a p.1 ^ d)) (s, y) := by
    intro S hS hsub
    have h0 : volume.restrict S = ((volume.restrict E.I).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict S := by
      have : (volume.restrict E.I).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
          = volume.restrict (E.I ×ˢ univ) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [this, Measure.restrict_restrict hS, inter_eq_left.2 hsub]
    rw [withDensity_apply _ hS, h0, ← lintegral_indicator hS, lintegral_prod]
    exact AEMeasurable.indicator
      (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst) hS
  refine (key _ hS hsub).trans ?_
  · rw [inter_comm, ← Measure.restrict_restrict measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic]
    refine setLIntegral_congr_fun measurableSet_I fun s hs => ?_
    have h1 : ∀ y, S.indicator
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (E.a p.1 ^ d)) (s, y)
        = ({y | s ≤ x.time ∧ ‖x.position - y‖ ≤ E.eta s x.time}).indicator
          (fun _ => ENNReal.ofReal (E.a s ^ d)) y := by
      intro y
      by_cases h : (s, y) ∈ S
      · rw [indicator_of_mem h, indicator_of_mem ((hmem s hs y).1 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((hmem s hs y).2 h')]
    simp only [h1]
    by_cases hsx : s ≤ x.time
    · have h2 : {y | s ≤ x.time ∧ ‖x.position - y‖ ≤ E.eta s x.time}
          = Metric.closedBall x.position (E.eta s x.time) := by
        ext y; simp [hsx, dist_eq_norm, norm_sub_rev]
      rw [h2, lintegral_indicator measurableSet_closedBall, setLIntegral_const,
        indicator_of_mem (show s ∈ Iic x.time from hsx),
        Measure.addHaar_closedBall_center volume x.position]
    · have h2 : {y | s ≤ x.time ∧ ‖x.position - y‖ ≤ E.eta s x.time} = ∅ := by
        ext y; simp [hsx]
      rw [h2, indicator_of_notMem (show s ∉ Iic x.time from hsx)]; simp

/-- One unit of conformal time earlier, the past keeps a fixed fraction of its volume, up to a
multiple of `V`. -/
lemma past_le {x x' : E.Spacetime d} (h1 : E.eta x'.time x.time = 1) (h2 : x'.time ≤ x.time) :
    E.vol d (Iic x) ≤ E.V d x.time * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) +
      2 ^ d * E.vol d (Iic x') := by
  rw [vol_past x, vol_past x', V]
  set c := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)
  have hm : AEMeasurable (fun s => ENNReal.ofReal (E.a s ^ d)) (volume.restrict (E.I ∩ Iic x.time)) :=
    measurable_pow_a.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have h3 : ∫⁻ s in E.I ∩ Iic x'.time, ENNReal.ofReal (E.a s ^ d) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (E.eta s x'.time))
      = ∫⁻ s in E.I ∩ Iic x.time, (Iic x'.time).indicator (fun s => ENNReal.ofReal (E.a s ^ d) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (E.eta s x'.time))) s := by
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    congr 2
    ext s; constructor
    · rintro ⟨a, b⟩; exact ⟨b, a, le_trans b h2⟩
    · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
  rw [h3, ← lintegral_const_mul' _ _ (by simp), ← lintegral_mul_const'' _ hm,
    ← lintegral_add_left' (hm.mul_const _)]
  refine setLIntegral_mono' (measurableSet_I.inter measurableSet_Iic) fun s hs => ?_
  rcases le_or_gt (E.eta s x.time) 2 with h | h
  · refine le_add_right (mul_le_mul_right ?_ _)
    exact measure_mono (Metric.closedBall_subset_closedBall h)
  · refine le_add_left ?_
    have h4 := eta_add hs.1 x'.time_mem x.time_mem
    have h5 : s ≤ x'.time := by
      by_contra hc
      have := eta_mono x'.time_mem hs.1 x.time_mem x.time_mem (not_le.1 hc).le le_rfl
      linarith
    rw [indicator_of_mem (show s ∈ Iic x'.time from h5), ← mul_assoc, mul_comm (2 ^ d), mul_assoc]
    refine mul_le_mul_right ?_ _
    have h6 : 0 ≤ E.eta s x'.time := by linarith
    calc volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (E.eta s x.time))
        ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * E.eta s x'.time)) :=
          measure_mono (Metric.closedBall_subset_closedBall (by linarith))
      _ = _ := by
        rw [Measure.addHaar_closedBall_mul volume _ zero_le_two h6, finrank_euclideanSpace_fin,
          ENNReal.ofReal_pow zero_le_two]
        simp

/-- The past contains a column. -/
lemma le_past {s : ℝ} (hs : s ∈ E.I) (hE : E.FinitePasts d) {x : E.Spacetime d} (h : s ≤ x.time) :
    ENNReal.ofReal (E.v d s * (unitVol d * E.eta s x.time ^ d)) ≤ E.vol d (Iic x) := by
  have h0 := eta_nonneg hs x.time_mem h
  rw [← vol_column hE hs h0 x.position]
  refine measure_mono fun p hp => ?_
  have h1 : p.time ≤ s := hp.1
  have h2 : ‖p.position - x.position‖ ≤ E.eta s x.time := by rw [← dist_eq_norm]; exact hp.2
  refine Expansion.le_def.2 ⟨h1.trans h, ?_⟩
  rw [norm_sub_rev]
  exact h2.trans (eta_mono p.time_mem hs x.time_mem x.time_mem h1 le_rfl)

end UniverseBirth
