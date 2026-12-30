/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.TooSlow.Bound

/-!
# Averaging over translations
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Classical Expansion RDep

variable {E : Expansion} {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {X : Ω → Set (E.Spacetime d)}

/-- `Bad` has the same probability at all places. -/
lemma prob_bad_shift (hE : E.FinitePasts d) (hX : IsPoissonProcess (E.vol d) Pr X) {T : ℝ}
    (hT : T ∈ E.I) (Λ : ℝ) {B : Set (E.Spacetime d)} (hB : MeasurableSet B) (K : ℕ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    NullMeasurableSet {ω | Bad (X ω) (shift y '' window E d T Λ) (shift y '' B) K ε} Pr ∧
    Pr {ω | Bad (X ω) (shift y '' window E d T Λ) (shift y '' B) K ε}
      = Pr {ω | Bad (X ω) (window E d T Λ) B K ε} := by
  constructor
  · have him : ∀ A : Set (E.Spacetime d), shift y '' A = (shift y).symm ⁻¹' A := fun A =>
      (shift y).image_eq_preimage_symm A
    refine (prob_bad measurableSet_le hX (OrderIso.refl _) MeasurableEmbedding.id (fun _ => rfl)
      (A := fun j : ℕ => shift y '' window E d T (Λ + j)) (fun j => ?_) (fun j => ?_)
      (fun i j hij => ?_) ?_ ?_ ?_ ?_ K ε).1
    · exact (measurableEmbedding_shift _).measurableSet_image.2 (measurableSet_window _ _)
    · rw [← vol_shift y, preimage_image_eq _ (shift y).injective]
      exact vol_window hE hT _
    · refine image_mono fun q hq => ⟨hq.1, Metric.closedBall_subset_closedBall ?_ hq.2⟩
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    · exact image_mono fun q hq => ⟨hq.1, Metric.closedBall_subset_closedBall (by simp) hq.2⟩
    · rintro _ ⟨x, hx, rfl⟩ z hz
      obtain ⟨j, hj⟩ := exists_nat_ge (‖((shift y).symm z).position‖ - Λ)
      refine ⟨j, (shift y).symm z, ⟨le_trans hz.1 hx.1, ?_⟩, (shift y).apply_symm_apply z⟩
      rw [mem_closedBall_zero_iff]; linarith
    · exact (measurableEmbedding_shift _).measurableSet_image.2 (measurableSet_window _ _)
    · exact (measurableEmbedding_shift _).measurableSet_image.2 hB
  · exact (prob_bad measurableSet_le hX (shift y) (measurableEmbedding_shift _)
      (vol_shift y) (A := fun j : ℕ => window E d T (Λ + j)) (C := window E d T Λ)
      (B := B) (fun j => measurableSet_window _ _) (fun j => vol_window hE hT _)
      (fun i j hij q hq => ⟨hq.1, Metric.closedBall_subset_closedBall
        (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
            linarith) hq.2⟩)
      (fun q hq => ⟨hq.1, Metric.closedBall_subset_closedBall (by simp) hq.2⟩)
      (fun x hx z hz => by
        obtain ⟨j, hj⟩ := exists_nat_ge (‖z.position‖ - Λ)
        exact ⟨j, le_trans hz.1 hx.1, by
          rw [mem_closedBall_zero_iff]; linarith⟩)
      (measurableSet_window _ _) hB K ε).2

/-- **The probability of a bad place.** -/
lemma prob_bad_late (hd : 1 ≤ d) (hE : E.FinitePasts d) (hX : IsPoissonProcess (E.vol d) Pr X)
    {τ t' t : ℝ} (hτ : τ ∈ E.I) (ht' : t' ∈ E.I) (ht : t ∈ E.I) (hτt : τ ≤ t) (htt : t' ≤ t)
    (h1 : E.eta t' t = 1) {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) (hsn : E.eta τ t ≤ s * n)
    {K : ℕ} (hK0 : 0 < K) (hK : 2 * (K : ℝ) ≤ (E.vol d (Iic (at' E d ht' 0))).toReal)
    {R : ℕ} (hR : 4 * d ^ 2 * (s * n) ≤ R) {ε : ℝ} (hε : 0 < ε) {T : ℝ} (hT : T ∈ E.I) (Λ : ℝ) :
    Pr {ω | Bad (X ω) (window E d T Λ) (slowCube E d τ s) K ε}
      ≤ ENNReal.ofReal (E.v d t * (5 * s) ^ d / (ε * K) + (2 * R + 1) ^ d *
        Real.exp (-((E.vol d (Iic (at' E d ht' 0))).toReal / 8))) := by
  set p := Pr {ω | Bad (X ω) (window E d T Λ) (slowCube E d τ s) K ε}
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hssn : s ≤ s * n := le_mul_of_one_le_right hs.le hn1
  have hsn0 : 0 < s * n := hs.trans_le hssn
  let y : (Fin d → Fin n) → EuclideanSpace ℝ (Fin d) := fun k =>
    WithLp.toLp 2 fun i => 2 * s * (k i : ℝ)
  have hy : ∀ k i, y k i = 2 * s * (k i : ℝ) := fun k i => rfl
  let B := slowCube E d τ s
  have hBm : MeasurableSet B := measurableSet_slowCube τ s
  let Ev : (Fin d → Fin n) → Set Ω := fun k => {ω | Bad (X ω) (shift (y k) '' window E d T Λ)
      (shift (y k) '' B) K ε}
  have hinv := fun k => prob_bad_shift hE hX hT Λ hBm K ε (y k)
  let Q : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Icc (-(2 * (s * n))) (3 * (s * n))}
  have hQ : MeasurableSet Q := by
    have : Q = ⋂ i, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹'
        Icc (-(2 * (s * n))) (3 * (s * n)) := by
      ext p; simp [Q]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    have h : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i := by fun_prop
    exact h measurableSet_Icc
  let W : Set (E.Spacetime d) := {p | p.time ∈ Iic t ∧ p.position ∈ Q}
  have hW : MeasurableSet W := (measurable_time measurableSet_Iic).inter (measurable_position hQ)
  have hvW : E.vol d W = ENNReal.ofReal (E.v d t * (5 * (s * n)) ^ d) := by
    rw [Expansion.v, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (V_lt_top hE ht).ne, ENNReal.ofReal_pow (by positivity)]
    refine (vol_prod measurableSet_Iic hQ).trans ?_
    rw [volume_cube, V]
    congr 3; ring
  have hεK : 0 < ε * K := mul_pos hε (by exact_mod_cast hK0)
  have hdisj : ∀ k k' : Fin d → Fin n, k ≠ k' →
      Disjoint (shift (y k) '' B) (shift (y k') '' B) := by
    intro k k' hkk
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    refine hkk (funext fun i => ?_)
    have h1 := ha.2 i
    have h2 := hb.2 i
    have h3 : b.position i + 2 * s * (k' i : ℝ) = a.position i + 2 * s * (k i : ℝ) := by
      have := congrArg (fun q : E.Spacetime d => q.position i) hab
      simpa [hy] using this
    have h4 : |((k i : ℕ) : ℝ) - (k' i : ℕ)| < 1 := by
      have : 2 * s * (((k i : ℕ) : ℝ) - (k' i : ℕ)) = b.position i - a.position i := by linarith
      rw [abs_lt]
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    have h5 : |((k i : ℕ) : ℤ) - (k' i : ℕ)| < 1 := by exact_mod_cast h4
    have h6 := Int.abs_lt_one_iff.1 h5
    exact Fin.ext (by omega)
  let h : ℝ := 1 / d
  have hh : 0 < h := by positivity
  let De : Set Ω := {ω | ¬ ∀ j ∈ cells d R, (K : ℕ∞) <
        (X ω ∩ Iic (at' E d ht' (WithLp.toLp 2 fun i => h * (j i : ℝ)))).encard}
  have hDe := prob_desert hE hX ht' hK h R
  -- the counting outside a desert
  have hcount : ∀ ω, ω ∉ De → ENNReal.ofReal (ε * K) * ∑ k, (Ev k).indicator 1 ω
      ≤ ((X ω ∩ W).encard : ℝ≥0∞) := by
    intro ω hω
    have hω : ∀ j ∈ cells d R, (K : ℕ∞) <
        (X ω ∩ Iic (at' E d ht' (WithLp.toLp 2 fun i => h * (j i : ℝ)))).encard := by
      simpa only [De, mem_ofPred_eq, not_not] using hω
    let Y : Finset (Fin d → Fin n) := Finset.univ.filter fun k => ω ∈ Ev k
    obtain ⟨U, hU, hUc⟩ := counting_up_bad (S := X ω) Y (fun k => shift (y k) '' window E d T Λ)
      (fun k => shift (y k) '' B) hK0 (ε := ε)
      (fun k hk => (Finset.mem_filter.1 hk).2) fun k _ k' _ h => hdisj k k' h
    have h2 : ∑ k, (Ev k).indicator (1 : Ω → ℝ≥0∞) ω = (Y.card : ℝ≥0∞) := by
      simp only [indicator_apply, Pi.one_apply, Finset.sum_boole, Y]
    have h3 : (U : Set (E.Spacetime d)) ⊆ X ω ∩ W := by
      intro x hx
      obtain ⟨b1, ⟨k, _, f, ⟨g, hg, rfl⟩, hfx⟩, b3⟩ := hU x hx
      have hf : τ ≤ (shift (y k) g).time := hg.1
      have hfc : ∀ i, (shift (y k) g).position i ∈ Icc (-(s * n)) (2 * (s * n)) := by
        intro i
        have b4 := hg.2 i
        have b5 : ((k i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (k i).2
        have b6 : (0 : ℝ) ≤ (k i : ℕ) := Nat.cast_nonneg _
        change g.position i + 2 * s * _ ∈ _
        constructor <;> nlinarith [b4.1, b4.2]
      have hfn : ‖(shift (y k) g).position‖ ≤ d * (2 * (s * n)) :=
        norm_le_of_coord fun i => abs_le.2
          ⟨by linarith [(hfc i).1], (hfc i).2⟩
      have hR' : (d * (2 * (s * n)) + s * n) / h ≤ R := by
        refine le_trans ?_ hR
        have : (d * (2 * (s * n)) + s * n) / h = 2 * d ^ 2 * (s * n) + d * (s * n) := by
          simp only [h]; field_simp
        rw [this]
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ d) (by linarith : (0:ℝ) ≤ d - 1))
          hsn0.le, mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ d) (by linarith : (0:ℝ) ≤ d))
          hsn0.le]
      have hxt : x.time ≤ t := by
        refine time_le_of_no_desert ht' ht htt h1 hh ?_ hR' (fun j hj => ⟨_, fun i => ?_, hω j hj⟩)
          hτ hτt hfx hf (by linarith) b3
        · have : √(d : ℝ) ≤ d := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
          simp only [h]
          rw [mul_one_div, div_le_one (by positivity)]
          exact this
        · change ⌊h * (j i : ℝ) / h⌋ = j i
          rw [mul_div_cancel_left₀ _ hh.ne']; exact Int.floor_intCast _
      refine ⟨b1, hxt, fun i => ?_⟩
      have b7 := (Expansion.le_def.1 hfx).2
      have b8 := eta_mono hτ (shift (y k) g).time_mem x.time_mem ht hf hxt
      have b9 := abs_le.1 ((abs_coord_le (x.position - (shift (y k) g).position) i).trans
        (b7.trans (b8.trans hsn)))
      have b10 : (x.position - (shift (y k) g).position) i
          = x.position i - (shift (y k) g).position i := rfl
      rw [b10] at b9
      have := hfc i
      constructor
      · linarith [this.1, b9.1]
      · linarith [this.2, b9.2]
    rw [h2]
    calc ENNReal.ofReal (ε * K) * (Y.card : ℝ≥0∞) = ENNReal.ofReal (ε * K * Y.card) := by
          rw [ENNReal.ofReal_mul hεK.le, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal U.card := ENNReal.ofReal_le_ofReal hUc
      _ = ((U : Set (E.Spacetime d)).encard : ℝ≥0∞) := by
          rw [ENNReal.ofReal_natCast, encard_coe_eq_coe_finsetCard]; simp
      _ ≤ _ := by exact_mod_cast encard_le_encard h3
  let De' := toMeasurable Pr De
  have hpt : ∀ ω, ENNReal.ofReal (ε * K) * ∑ k, (Ev k).indicator 1 ω
      ≤ ((X ω ∩ W).encard : ℝ≥0∞) + ENNReal.ofReal (ε * K) * (n : ℝ≥0∞) ^ d *
        De'.indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ De
    · refine le_add_left ?_
      rw [indicator_of_mem (subset_toMeasurable _ _ hω), Pi.one_apply, mul_one]
      refine mul_le_mul_right ((Finset.sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans ?_) _
      · exact indicator_le (fun _ _ => le_rfl) ω
      · simp
    · exact le_add_right (hcount ω hω)
  have hsum : ENNReal.ofReal (ε * K) * ((n : ℝ≥0∞) ^ d * p) ≤
      ENNReal.ofReal (E.v d t * (5 * (s * n)) ^ d) + ENNReal.ofReal (ε * K) * (n : ℝ≥0∞) ^ d * Pr De := by
    have h2 : ENNReal.ofReal (ε * K) * ((n : ℝ≥0∞) ^ d * p)
        = ∫⁻ ω, ENNReal.ofReal (ε * K) * ∑ k, (Ev k).indicator 1 ω ∂Pr := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h1 : ∀ k, AEMeasurable (fun ω => (Ev k).indicator (1 : Ω → ℝ≥0∞) ω) Pr := fun k =>
        (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀ (hinv k).1
      rw [lintegral_finsetSum' _ fun k _ => h1 k]
      congr 1
      have h2 : ∀ k, ∫⁻ ω, (Ev k).indicator (1 : Ω → ℝ≥0∞) ω ∂Pr = p := fun k =>
        (lintegral_indicator_one₀ (hinv k).1).trans (hinv k).2
      simp [h2]
    rw [h2]
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_add_left (measurable_encard hX hW),
      lintegral_encard hX hW (by rw [hvW]; exact ENNReal.ofReal_lt_top), hvW,
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)),
      lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
  have hpf : p ≠ ∞ := measure_ne_top _ _
  set e := (2 * (R : ℝ) + 1) ^ d * Real.exp (-((E.vol d (Iic (at' E d ht' 0))).toReal / 8))
  have he : 0 ≤ e := by positivity
  have hv0 : 0 ≤ E.v d t := ENNReal.toReal_nonneg
  have h2 := hsum.trans (add_le_add_right (mul_le_mul_right hDe _) _)
  have hreal : ε * K * (n ^ d * p.toReal) ≤ E.v d t * (5 * (s * n)) ^ d + ε * K * n ^ d * e := by
    rw [← ENNReal.ofReal_toReal hpf, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hεK.le, ← ENNReal.ofReal_mul hεK.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  rw [← ENNReal.ofReal_toReal hpf]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnd : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  rw [← sub_le_iff_le_add, le_div_iff₀ hεK]
  refine le_of_mul_le_mul_right ?_ hnd
  have : (5 * (s * n)) ^ d = (5 * s) ^ d * (n : ℝ) ^ d := by rw [← mul_pow]; ring
  rw [this] at hreal
  nlinarith

end UniverseBirth
