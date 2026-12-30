/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.Ceiling

/-!
# Ceilings: local estimates
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d : ℕ}

namespace RCeil

variable {Λ n : ℝ} (S : RCeil d Λ n)

/-- A bound for the increments of the ceiling around a derivative. -/
lemma increment_aux {R δ : ℝ} (hR : R ≤ 1 / Λ) {c : Mink d} (hc : c ∈ S.N) (φ : Mink d →L[ℝ] ℝ)
    (h : ∀ y : Mink d, ‖y‖ ≤ R → ‖S.U' (c + y) - φ‖ ≤ δ) {z z' : Mink d}
    (hz : ‖z‖ ≤ R) (hz' : ‖z'‖ ≤ R) :
    |S.U (c + z') - S.U (c + z) - φ (z' - z)| ≤ δ * ‖z' - z‖ := by
  have mem : ∀ y : Mink d, ‖y‖ ≤ R → c + y ∈ Metric.closedBall c R := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hy
  have hform : ∀ x ∈ Metric.closedBall c R, ∃ y, x = c + y ∧ ‖y‖ ≤ R := fun x hx => ⟨x - c, by abel, by
    rwa [Metric.mem_closedBall, dist_eq_norm] at hx⟩
  have := (convex_closedBall c R).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := S.U) (f' := S.U')
    (φ := φ) (C := δ) (fun x hx => by
      obtain ⟨y, rfl, hy⟩ := hform x hx
      exact (S.deriv c hc y (hy.trans hR)).hasFDerivWithinAt)
    (fun x hx => by
      obtain ⟨y, rfl, hy⟩ := hform x hx
      exact h y hy)
    (mem z hz) (mem z' hz')
  rwa [show c + z' - (c + z) = z' - z by abel, Real.norm_eq_abs] at this

/-- The ceiling increases slowly. -/
lemma increment_le {R : ℝ} (hR : R ≤ 1 / Λ) {c : Mink d} (hc : c ∈ S.N) {z z' : Mink d}
    (hz : ‖z‖ ≤ R) (hz' : ‖z'‖ ≤ R) : |S.U (c + z') - S.U (c + z)| ≤ 4 * Λ ^ 2 * ‖z' - z‖ := by
  have := S.increment_aux hR hc 0 (δ := 4 * Λ ^ 2)
    (fun y hy => by rw [sub_zero]; exact S.deriv_bdd c hc y (hy.trans hR)) hz hz'
  simpa using this

/-- The centers where the density and the gradient vary little. -/
def Smooth (R δ : ℝ) (c : Mink d) : Prop := ∀ z : Mink d, ‖z‖ ≤ R →
  |S.ϱ (c + z) - S.ϱ c| ≤ δ * S.ϱ c ∧ ‖S.U' (c + z) - S.U' c‖ ≤ δ

lemma osc {R : ℝ} (hR : R ≤ 1 / Λ) {c : Mink d} (hc : c ∈ S.N) {z : Mink d} (hz : ‖z‖ ≤ R) :
    |S.U (c + z) - S.U c| ≤ 4 * Λ ^ 2 * R := by
  have hR0 := (norm_nonneg z).trans hz
  have h1 := S.increment_le hR hc (z := 0) (by rwa [norm_zero]) hz
  rw [add_zero, sub_zero] at h1
  exact h1.trans (by gcongr)

lemma ϱ_pos (hn : 0 < n) {c : Mink d} (hc : c ∈ S.N) : 0 < S.ϱ c :=
  lt_of_lt_of_le (div_pos hn S.Λ_pos) (S.ϱ_ge c hc)

/-- The bounds on the whole neighborhood. -/
lemma near (hn : 0 < n) {R η : ℝ} (hR : R ≤ 1 / Λ) (h0 : 0 ≤ η) (hη : η ≤ 1 / 2) :
    Near S.U S.A S.N S.ϱ S.σ S.p R η (n / Λ) (Λ * n) (1 / Λ) Λ := by
  have hΛ := S.Λ_pos
  exact ⟨S.measN, (Metric.isBounded_closedBall (x := (0 : Mink d)) (r := S.rA + 1)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]; exact S.N_bdd z hz, fun v hv c h => S.thick v hv c (h.trans hR),
    S.ϱ_meas, S.σ_meas, S.p_meas, h0, hη, by positivity, by positivity, by positivity,
    S.ϱ_ge, S.ϱ_le, S.σ_ge, S.σ_le⟩

/-- The local data at the smooth centers. -/
lemma nice (hn : 0 < n) {R η : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / Λ) (h0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    {Ng : Set (Mink d)} (hNg : Ng ⊆ S.N) (hs : ∀ c ∈ Ng, S.Smooth R η c) :
    Nice S.U S.μ S.A Ng S.ϱ S.σ S.p R (η * R) η (n / Λ) (Λ * n) (1 / Λ) Λ := by
  have hΛ := S.Λ_pos
  have hvar : ∀ c ∈ Ng, ∀ z ∈ Metric.closedBall c R, |S.ϱ z - S.ϱ c| ≤ η * S.ϱ c := by
    intro c hc z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := (hs c hc (z - c) hz).1
    rwa [add_sub_cancel] at h1
  have hN := S.near hn hR h0 hη
  refine ⟨hN.N_bdd.subset hNg, S.ϱ_meas, S.σ_meas, S.p_meas,
    h0, hη, by positivity, by positivity, by positivity, fun c hc => S.ϱ_ge c (hNg hc),
    fun c hc => S.ϱ_le c (hNg hc), fun c hc => S.σ_ge c (hNg hc), fun c hc => S.σ_le c (hNg hc),
    fun c hc z hz => ?_, fun c hc E hE hEm => ?_, fun c hc E hE hEm => ?_⟩
  · have h1 := S.increment_aux hR (hNg hc) (S.U' c) (fun y hy => (hs c hc y hy).2) (z := 0)
      (by rwa [norm_zero]) hz
    rw [add_zero, sub_zero, S.grad c (hNg hc)] at h1
    exact h1.trans (by gcongr)
  · rw [S.dens E hEm (fun z hz => ⟨c, hNg hc, by
      have := hE hz; rw [Metric.mem_closedBall, dist_eq_norm] at this; exact this.trans hR⟩), ← setLIntegral_const]
    refine setLIntegral_mono' hEm fun z hz => ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.1 (hvar c hc z (hE hz))).1
    linarith
  · rw [S.dens E hEm (fun z hz => ⟨c, hNg hc, by
      have := hE hz; rw [Metric.mem_closedBall, dist_eq_norm] at this; exact this.trans hR⟩), ← setLIntegral_const]
    refine setLIntegral_mono' hEm fun z hz => ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.1 (hvar c hc z (hE hz))).2
    linarith

/-- The factor of the frames is comparable to `dil d n`. -/
lemma dil_bounds (hn : 0 < n) {η : ℝ} (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2) {c : Mink d} (hc : c ∈ S.N) :
    (∀ q, (1 - η) * S.ϱ c ≤ q → dil d q ≤ 2 * Λ * dil d n) ∧
    dil d n / (2 * Λ) ≤ dil d ((1 - η) * S.ϱ c) ∧ dil d n / (2 * Λ) ≤ dil d ((1 + η) * S.ϱ c) := by
  have hΛ := S.Λ_pos
  have hΛ1 := S.one_le_Λ
  have hϱ := S.ϱ_pos hn hc
  have h1 := S.ϱ_ge c hc
  have h2 := S.ϱ_le c hc
  have h3 : n / (2 * Λ) ≤ (1 - η) * S.ϱ c := by
    have : n / (2 * Λ) = 1 / 2 * (n / Λ) := by field_simp
    rw [this]; exact mul_le_mul (by linarith) h1 (by positivity) (by linarith)
  have h4 : (1 + η) * S.ϱ c ≤ 2 * Λ * n := by
    calc _ ≤ 2 * (Λ * n) := mul_le_mul (by linarith) h2 hϱ.le (by norm_num)
      _ = _ := by ring
  have h5 : dil d n / (2 * Λ) ≤ dil d (2 * Λ * n) := by
    rw [div_le_iff₀' (by positivity)]
    exact (dil_mul hn (by linarith)).1
  refine ⟨fun q hq => ?_, h5.trans (dil_le (mul_pos (by linarith) hϱ) ?_),
    h5.trans (dil_le (mul_pos (by linarith) hϱ) h4)⟩
  · exact (dil_le (by positivity) (h3.trans hq)).trans (dil_mul hn (by linarith)).2
  · refine le_trans ?_ h4
    exact mul_le_mul_of_nonneg_right (by linarith) hϱ.le

/-- Size of a small box in the rest frame. -/
lemma frame_le (hn : 0 < n) {η : ℝ} (hη : 0 ≤ η) (hη2 : η ≤ 1 / 2) {c : Mink d} (hc : c ∈ S.N)
    {q : ℝ} (hq : (1 - η) * S.ϱ c ≤ q) (z : Mink d) :
    ‖frame q (S.p c) z‖ ≤ 6 * Λ ^ 2 * dil d n * ‖z‖ := by
  have hΛ := S.Λ_pos
  have hϱ := S.ϱ_pos hn hc
  have hq0 : 0 < q := lt_of_lt_of_le (mul_pos (by linarith) hϱ) hq
  rw [frame_eq, norm_smul, Real.norm_of_nonneg (dil_pos hq0).le]
  have h1 := (S.dil_bounds hn hη hη2 hc).1 q hq
  have h2 := norm_boost_le (S.p c) z
  have h3 : 3 * lf (S.p c) * ‖z‖ ≤ 3 * Λ * ‖z‖ := by have := S.p_le c hc; gcongr
  calc _ ≤ 2 * Λ * dil d n * (3 * Λ * ‖z‖) :=
        mul_le_mul h1 (h2.trans h3) (norm_nonneg _) (by have := dil_pos (d := d) hn; positivity)
    _ = _ := by ring

end RCeil

end UniverseBirth
