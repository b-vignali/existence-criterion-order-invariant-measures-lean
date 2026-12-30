/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.TooSlow.Counting
public import UniverseBirth.Threshold.NoBirth.PastVolumes

/-!
# The probability of a bad place

Outside a desert, every event above a low place that has few events in its past is early.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Classical Expansion RDep

variable {E : Expansion} {d : ℕ}

/-- The events over the cube `[-s, s)^d` that are not before `τ`. -/
def slowCube (E : Expansion) (d : ℕ) (τ s : ℝ) : Set (E.Spacetime d) :=
  {p | τ ≤ p.time} ∩ overCube E d s

lemma measurableSet_slowCube (τ s : ℝ) : MeasurableSet (slowCube E d τ s) :=
  (measurable_time measurableSet_Ici).inter (measurableSet_overCube s)

/-- A point at intermediate distances. -/
lemma exists_between {x z : EuclideanSpace ℝ (Fin d)} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ‖z - x‖ ≤ a + b) : ∃ q, ‖q - x‖ ≤ a ∧ ‖z - q‖ ≤ b := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · have : z - x = 0 := norm_le_zero_iff.1 (h.trans h0.symm.le)
    exact ⟨x, by simpa using ha, by simpa [this] using hb⟩
  · refine ⟨x + (a / (a + b)) • (z - x), ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_mul_eq_mul_div, div_le_iff₀ h0]
      exact mul_le_mul_of_nonneg_left h ha
    · have : z - (x + (a / (a + b)) • (z - x)) = (b / (a + b)) • (z - x) := by
        have h1 : b / (a + b) = 1 - a / (a + b) := by field_simp; ring
        rw [h1, sub_smul, one_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_iff₀ h0]
      exact mul_le_mul_of_nonneg_left h hb

/-- The event of time `t` at the place `q`. -/
def at' (E : Expansion) (d : ℕ) {t : ℝ} (ht : t ∈ E.I) (q : EuclideanSpace ℝ (Fin d)) :
    E.Spacetime d := ⟨(t, q), ht⟩

/-- **No desert, no late event.** If every net point at time `t'` has more than `K` events in its
past, then an event above a point of the box `‖·‖ᵢ ≤ R₀` with at most `K` events in its past is not
after `t`. -/
lemma time_le_of_no_desert {S : Set (E.Spacetime d)} {t' t : ℝ} (ht' : t' ∈ E.I) (ht : t ∈ E.I)
    (htt : t' ≤ t) (h1 : E.eta t' t = 1) {h : ℝ} (hh : 0 < h) (hdh : √d * h ≤ 1) {R : ℕ} {R₀ : ℝ}
    (hR : R₀ / h ≤ R) {K : ℕ}
    (hN : ∀ j ∈ cells d R, ∃ q ∈ cell h j, (K : ℕ∞) < (S ∩ Iic (at' E d ht' q)).encard)
    {τ : ℝ} (hτ : τ ∈ E.I) (hτt : τ ≤ t) {f x : E.Spacetime d} (hfx : f ≤ x) (hf : τ ≤ f.time)
    (hfR : ‖f.position‖ + E.eta τ t ≤ R₀) (hx : (S ∩ Iic x).encard ≤ K) : x.time ≤ t := by
  by_contra hc
  have hc := (not_le.1 hc).le
  obtain ⟨a1, a2⟩ := Expansion.le_def.1 hfx
  obtain ⟨q, hq1, hq2⟩ : ∃ q : EuclideanSpace ℝ (Fin d), ‖q‖ ≤ R₀ ∧
      ‖x.position - q‖ ≤ E.eta t x.time := by
    rcases le_total f.time t with h2 | h2
    · have h3 := eta_add f.time_mem ht x.time_mem
      obtain ⟨q, b1, b2⟩ := exists_between (eta_nonneg f.time_mem ht h2)
        (eta_nonneg ht x.time_mem hc) (a2.trans_eq h3.symm)
      refine ⟨q, ?_, b2⟩
      have h4 := eta_mono hτ f.time_mem ht ht hf le_rfl
      have h5 := norm_add_le (q - f.position) f.position
      rw [sub_add_cancel] at h5
      linarith
    · refine ⟨f.position, ?_, a2.trans (eta_mono ht f.time_mem x.time_mem x.time_mem h2 le_rfl)⟩
      have := eta_nonneg hτ ht hτt
      linarith
  obtain ⟨q', hq', hK⟩ := hN _ (mem_cells hh ((div_le_div_of_nonneg_right hq1 hh.le).trans hR))
  have h2 : ‖q - q'‖ ≤ 1 := (norm_sub_le_of_cell hh (fun i => rfl) hq').trans hdh
  have h3 : at' E d ht' q' ≤ x := by
    refine Expansion.le_def.2 ⟨htt.trans hc, ?_⟩
    change ‖x.position - q'‖ ≤ E.eta t' x.time
    rw [← eta_add ht' ht x.time_mem, h1]
    have := norm_add_le (x.position - q) (q - q')
    rw [sub_add_sub_cancel] at this
    linarith
  exact absurd (hK.trans_le ((encard_le_encard (inter_subset_inter_right _
    (Iic_subset_Iic.2 h3))).trans hx)) (lt_irrefl _)

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {X : Ω → Set (E.Spacetime d)}

/-- The volume of a past does not depend on the position. -/
lemma vol_Iic_eq {x y : E.Spacetime d} (h : x.time = y.time) :
    E.vol d (Iic x) = E.vol d (Iic y) := by
  rw [vol_past, vol_past, h]

/-- The probability of a desert. -/
lemma prob_desert (hE : E.FinitePasts d) (hX : IsPoissonProcess (E.vol d) Pr X) {t' : ℝ}
    (ht' : t' ∈ E.I) {K : ℕ} (hK : 2 * (K : ℝ) ≤ (E.vol d (Iic (at' E d ht' 0))).toReal)
    (h : ℝ) (R : ℕ) :
    Pr {ω | ¬ ∀ j ∈ cells d R, (K : ℕ∞) <
        (X ω ∩ Iic (at' E d ht' (WithLp.toLp 2 fun i => h * (j i : ℝ)))).encard}
      ≤ ENNReal.ofReal ((2 * R + 1) ^ d *
        Real.exp (-((E.vol d (Iic (at' E d ht' 0))).toReal / 8))) := by
  have h1 : {ω | ¬ ∀ j ∈ cells d R, (K : ℕ∞) <
        (X ω ∩ Iic (at' E d ht' (WithLp.toLp 2 fun i => h * (j i : ℝ)))).encard}
      ⊆ ⋃ j ∈ cells d R, {ω | (X ω ∩ Iic (at' E d ht' (WithLp.toLp 2 fun i => h * (j i : ℝ)))).encard
        ≤ K} := by
    intro ω hω
    simp only [mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨j, hj, hω⟩ := hω
    exact mem_iUnion₂.2 ⟨j, hj, hω⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h2 : ∀ q, E.vol d (Iic (at' E d ht' q)) = E.vol d (Iic (at' E d ht' 0)) := fun q =>
    vol_Iic_eq rfl
  refine (Finset.sum_le_sum fun j _ => prob_few hX (measurableSet_past _) (hE _)
    (by rw [h2]; exact hK)).trans ?_
  simp only [h2]
  rw [Finset.sum_const, card_cells, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  congr 1
  rw [← ENNReal.ofReal_natCast]; push_cast; rfl

end UniverseBirth
