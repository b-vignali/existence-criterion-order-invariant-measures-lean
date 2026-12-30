/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.CeilingStep

/-!
# One step with a density that is only increasing

The density may jump. It is enough that it is a nondecreasing function of the time, with a bounded
total variation of its logarithm in the window. The gradient of the ceiling may jump with it.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

/-- **The jumps of a nondecreasing density fill a small volume.** Here `g` is the logarithm of the
density, up to a constant `b`. The conclusion is the field `rough` of `RCeil`. -/
theorem rough_of_monotone {Λ rA b : ℝ} (hΛ : 16 ≤ Λ) (hrA : 0 ≤ rA)
    (hsect : 16 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (rA + 2))).toReal ≤ Λ)
    {N : Set (Mink d)} (hN : ∀ z ∈ N, ‖z‖ ≤ rA + 1) {g : ℝ → ℝ} (hg : Monotone g)
    (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ Λ) {ϱ : Mink d → ℝ} {U' : Mink d → Mink d →L[ℝ] ℝ}
    (hϱ : ∀ c ∈ N, ∀ z : Mink d, ‖z‖ ≤ 1 / Λ → ϱ (c + z) = Real.exp (b + g (c + z).t))
    (hU : ∀ c ∈ N, ∀ z : Mink d, ‖z‖ ≤ 1 / Λ →
      ‖U' (c + z) - U' c‖ ≤ Λ * ‖z‖ + Λ * |g (c + z).t - g c.t|) :
    ∀ r δ : ℝ, 0 < r → Λ ^ 2 * r ≤ δ → δ ≤ 1 / Λ → ∃ E : Set (Mink d), MeasurableSet E ∧
      volume E ≤ ENNReal.ofReal (Λ ^ 3 * r / δ) ∧
      ∀ c ∈ N, ¬ Metric.closedBall c r ⊆ E → ∀ z : Mink d, ‖z‖ ≤ r →
        |ϱ (c + z) - ϱ c| ≤ δ * ϱ c ∧ ‖U' (c + z) - U' c‖ ≤ δ := by
  intro r δ hr h1 h2
  have hΛ0 : 0 < Λ := by linarith
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) h1
  have hrΛ : r ≤ 1 / Λ :=
    (le_mul_of_one_le_left hr.le (one_le_pow₀ (by linarith))).trans (h1.trans h2)
  have hδ1 : δ ≤ 1 := h2.trans (by rw [div_le_one hΛ0]; linarith)
  have hr1 : r ≤ 1 := hrΛ.trans (by rw [div_le_one hΛ0]; linarith)
  let A : Set (Mink d) := Metric.closedBall 0 (rA + 2)
  have hAm : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hAf : volume A < ∞ := measure_closedBall_lt_top
  -- the logarithm of the density, normalized, a little before
  let f : Mink d → ℝ := fun v => g (v.t - 2 * r) / Λ
  have hfm : Monotone f := fun v w h => by
    have h3 : v.t ≤ w.t := by
      have h4 : ‖w.x - v.x‖ ≤ w.t - v.t := h
      linarith [norm_nonneg (w.x - v.x)]
    change g _ / Λ ≤ g _ / Λ
    gcongr; exact hg (by linarith)
  have hf : Measurable f :=
    (hg.measurable.comp (continuous_t.measurable.sub_const _)).div_const _
  have hf0 : ∀ z, 0 ≤ f z := fun z => div_nonneg (hg0 _) hΛ0.le
  have hf1 : ∀ z, f z ≤ 1 := fun z => (div_le_one hΛ0).2 (hg1 _)
  have htel := telescope hfm hf hf0 hf1 (by linarith : 0 ≤ rA + 2)
    (A := A) (fun z hz => by simpa [A] using hz) (k := 4 * r) (by linarith)
  set S := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (rA + 2))).toReal
  let F : Mink d → ℝ := fun v => f (v + time (4 * r)) - f v
  have hFm : Measurable F := (hf.comp (measurable_add_const _)).sub hf
  have hF0 : ∀ v, 0 ≤ F v := fun v => sub_nonneg.2 (hfm (by
    have := (shiftBy v).monotone (time_nonneg (d := d) (by linarith : 0 ≤ 4 * r))
    rwa [shiftBy_apply, shiftBy_apply, add_zero] at this))
  have hFi : IntegrableOn F A := Measure.integrableOn_of_bounded (M := 1) hAf.ne hFm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hF0 v)]; change f _ - f _ ≤ 1; linarith [hf0 v, hf1 (v + time (4 * r))])
  set η := δ / (4 * Λ ^ 2) with hη
  have hη0 : 0 < η := by positivity
  let E : Set (Mink d) := {v | η ≤ F v} ∩ A
  have hE : ∀ v : Mink d, F v = (g (v.t + 2 * r) - g (v.t - 2 * r)) / Λ := fun v => by
    change g (v.t + 4 * r - 2 * r) / Λ - g (v.t - 2 * r) / Λ = _
    rw [← sub_div]; congr 3; ring
  refine ⟨E, (measurableSet_le measurable_const hFm).inter hAm, ?_, ?_⟩
  · have h3 := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict A)
      (Filter.Eventually.of_forall hF0) hFi η
    have h4 : (volume.restrict A).real {v | η ≤ F v} = (volume E).toReal := by
      rw [Measure.real, Measure.restrict_apply (measurableSet_le measurable_const hFm)]
    rw [h4] at h3
    have h5 : (volume E).toReal ≤ Λ ^ 3 * r / δ := by
      have h6 := h3.trans htel
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h6
      rw [le_div_iff₀ hδ]
      calc _ = δ * (volume E).toReal := mul_comm _ _
        _ ≤ 4 * r * S * (4 * Λ ^ 2) := h6
        _ = Λ ^ 2 * r * (16 * S) := by ring
        _ ≤ Λ ^ 2 * r * Λ := by gcongr
        _ = _ := by ring
    have h7 : volume E ≠ ∞ := ne_top_of_le_ne_top hAf.ne (measure_mono inter_subset_right)
    rw [← ENNReal.ofReal_toReal h7]
    exact ENNReal.ofReal_le_ofReal h5
  · intro c hc hcE z hz
    obtain ⟨y, hy, hyE⟩ := not_subset.1 hcE
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hyA : y ∈ A := by
      rw [mem_closedBall_zero_iff]
      have := norm_add_le (y - c) c
      rw [sub_add_cancel] at this
      linarith [hN c hc]
    have h3 : F y < η := by
      by_contra h; exact hyE ⟨not_lt.1 h, hyA⟩
    rw [hE, div_lt_iff₀ hΛ0] at h3
    have h4 : η * Λ = δ / (4 * Λ) := by rw [hη]; field_simp
    rw [h4] at h3
    have ty := abs_le.1 ((norm_fst_le (y - c : ℝ × EuclideanSpace ℝ (Fin d))).trans hy)
    have tz := abs_le.1 ((norm_fst_le (z : ℝ × EuclideanSpace ℝ (Fin d))).trans hz)
    have ty1 : -r ≤ y.t - c.t := ty.1
    have ty2 : y.t - c.t ≤ r := ty.2
    have tz1 : -r ≤ z.t := tz.1
    have tz2 : z.t ≤ r := tz.2
    have e1 : (c + z).t = c.t + z.t := rfl
    have g1 := hg (show y.t - 2 * r ≤ c.t by linarith)
    have g2 := hg (show c.t ≤ y.t + 2 * r by linarith)
    have g3 := hg (show y.t - 2 * r ≤ (c + z).t by rw [e1]; linarith)
    have g4 := hg (show (c + z).t ≤ y.t + 2 * r by rw [e1]; linarith)
    have h5 : |g (c + z).t - g c.t| ≤ δ / (4 * Λ) := abs_le.2 ⟨by linarith, by linarith⟩
    have h6 : δ / (4 * Λ) ≤ δ / 4 := by
      gcongr; linarith
    constructor
    · have k1 := hϱ c hc z (hz.trans hrΛ)
      have k2 := hϱ c hc 0 (by rw [norm_zero]; positivity)
      rw [add_zero] at k2
      set x := g (c + z).t - g c.t
      have k3 : ϱ (c + z) = ϱ c * Real.exp x := by
        rw [k1, k2, ← Real.exp_add]; congr 1; simp only [x]; ring
      have k4 : 0 < ϱ c := by rw [k2]; exact Real.exp_pos _
      have k5 : |Real.exp x - 1| ≤ 2 * |x| := Real.abs_exp_sub_one_le (by linarith)
      rw [k3, show ϱ c * Real.exp x - ϱ c = ϱ c * (Real.exp x - 1) by ring, abs_mul, abs_of_pos k4,
        mul_comm]
      gcongr
      linarith
    · refine (hU c hc z (hz.trans hrΛ)).trans ?_
      have k1 : Λ * ‖z‖ ≤ δ / 2 := by
        have : Λ * ‖z‖ ≤ Λ * r := by gcongr
        nlinarith
      have k2 : Λ * |g (c + z).t - g c.t| ≤ δ / 4 := by
        calc _ ≤ Λ * (δ / (4 * Λ)) := by gcongr
          _ = _ := by field_simp
      linarith

end UniverseBirth
