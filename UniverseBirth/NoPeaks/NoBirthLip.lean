/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthHeat

/-!
# The barrier made from a solution of the heat equation satisfies `Bar`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

namespace Heat

/-- Functions that are bounded and Lipschitz, with a constant `X ^ n`, for the distance that sees the density. -/
def Lp (U : Mon d ξ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) (X : ℝ) (n : ℕ) {F : Type*} [NormedAddCommGroup F]
    (f : ℝ × EuclideanSpace ℝ (Fin d) → F) : Prop :=
  (∀ z ∈ Ω, ‖f z‖ ≤ X ^ n) ∧ ∀ z ∈ Ω, ∀ w ∈ Ω, ‖f z - f w‖ ≤ X ^ n * (‖z - w‖ + |U.logd z.1 - U.logd w.1|)

namespace Lp

variable {U : Mon d ξ} {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {X : ℝ} {a b : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℝ × EuclideanSpace ℝ (Fin d) → F} {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}

lemma mono (hX : 2 ≤ X) (hab : a ≤ b) (h : Lp U Ω X a f) : Lp U Ω X b f := by
  have := pow_le_pow_right₀ (by linarith : 1 ≤ X) hab
  exact ⟨fun z hz => (h.1 z hz).trans this, fun z hz w hw => (h.2 z hz w hw).trans (mul_le_mul_of_nonneg_right this (by positivity))⟩

lemma smul (hX : 2 ≤ X) (h : Lp U Ω X a φ) (h' : Lp U Ω X b f) : Lp U Ω X (a + b + 1) fun z => φ z • f z := by
  have h0 : 0 < X := by linarith
  have e : 2 * (X ^ a * X ^ b) ≤ X ^ (a + b + 1) := by
    rw [pow_succ, pow_add, mul_comm 2]; exact mul_le_mul_of_nonneg_left hX (by positivity)
  have hp : 0 ≤ X ^ a * X ^ b := by positivity
  refine ⟨fun z hz => ?_, fun z hz w hw => ?_⟩
  · rw [norm_smul]
    exact (mul_le_mul (h.1 z hz) (h'.1 z hz) (norm_nonneg _) (by positivity)).trans (by linarith)
  · obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖z - w‖ + |U.logd z.1 - U.logd w.1| := ⟨_, rfl⟩
    have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
    have e1 : φ z • f z - φ w • f w = φ z • (f z - f w) + (φ z - φ w) • f w := by module
    rw [e1, ← hδ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h1 := mul_le_mul (h.1 z hz) (h'.2 z hz w hw) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (h.2 z hz w hw) (h'.1 w hw) (norm_nonneg _) (by positivity)
    rw [← hδ] at h1 h2
    have h3 := mul_le_mul_of_nonneg_right e hδ0
    linarith

lemma mul (hX : 2 ≤ X) {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : Lp U Ω X a φ) (h' : Lp U Ω X b ψ) :
    Lp U Ω X (a + b + 1) fun z => φ z * ψ z := h.smul hX h'

lemma add (hX : 2 ≤ X) (h : Lp U Ω X a f) (h' : Lp U Ω X b g) : Lp U Ω X (max a b + 1) fun z => f z + g z := by
  have h1 := h.mono hX (le_max_left a b)
  have h2 := h'.mono hX (le_max_right a b)
  have e : 2 * X ^ (max a b) ≤ X ^ (max a b + 1) := by
    rw [pow_succ, mul_comm 2]; exact mul_le_mul_of_nonneg_left hX (by positivity)
  refine ⟨fun z hz => (norm_add_le _ _).trans (by linarith [h1.1 z hz, h2.1 z hz]), fun z hz w hw => ?_⟩
  rw [show f z + g z - (f w + g w) = (f z - f w) + (g z - g w) by abel]
  have h3 := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ ‖z - w‖ + |U.logd z.1 - U.logd w.1|)
  exact (norm_add_le _ _).trans (by linarith [h1.2 z hz w hw, h2.2 z hz w hw])

lemma neg (h : Lp U Ω X a f) : Lp U Ω X a fun z => -f z :=
  ⟨fun z hz => by rw [norm_neg]; exact h.1 z hz, fun z hz w hw => by
    rw [show -f z - -f w = -(f z - f w) by abel, norm_neg]; exact h.2 z hz w hw⟩

lemma sub (hX : 2 ≤ X) (h : Lp U Ω X a f) (h' : Lp U Ω X b g) : Lp U Ω X (max a b + 1) fun z => f z - g z := by
  simp only [sub_eq_add_neg]; exact h.add hX h'.neg

lemma const (hX : 2 ≤ X) {c : F} (hc : ‖c‖ ≤ X ^ a) : Lp U Ω X a fun _ => c :=
  ⟨fun _ _ => hc, fun _ _ _ _ => by rw [sub_self, norm_zero]; positivity⟩

lemma inv (hX : 2 ≤ X) (h : Lp U Ω X a φ) (h0 : ∀ z ∈ Ω, 1 ≤ X ^ b * φ z) : Lp U Ω X (a + b + b) fun z => (φ z)⁻¹ := by
  have hX0 : 0 < X := by linarith
  have hb : 0 < X ^ b := by positivity
  have hpos : ∀ z ∈ Ω, 0 < φ z := fun z hz => by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hb.le (not_lt.1 hc)
    linarith [h0 z hz]
  have hi : ∀ z ∈ Ω, (φ z)⁻¹ ≤ X ^ b := fun z hz => by
    rw [inv_le_iff_one_le_mul₀ (hpos z hz)]; exact h0 z hz
  refine ⟨fun z hz => ?_, fun z hz w hw => ?_⟩
  · rw [Real.norm_of_nonneg (inv_pos.2 (hpos z hz)).le]
    exact (hi z hz).trans (pow_le_pow_right₀ (by linarith) (by omega))
  · have e : (φ z)⁻¹ - (φ w)⁻¹ = -((φ z - φ w) * (φ z)⁻¹ * (φ w)⁻¹) := by
      have := (hpos z hz).ne'; have := (hpos w hw).ne'; field_simp; ring
    rw [e, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg (inv_pos.2 (hpos z hz)).le, Real.norm_of_nonneg (inv_pos.2 (hpos w hw)).le]
    have h1 := h.2 z hz w hw
    calc _ ≤ X ^ a * (‖z - w‖ + |U.logd z.1 - U.logd w.1|) * X ^ b * X ^ b :=
          mul_le_mul (mul_le_mul h1 (hi z hz) (inv_pos.2 (hpos z hz)).le (by positivity)) (hi w hw) (inv_pos.2 (hpos w hw)).le (by positivity)
      _ = _ := by rw [pow_add, pow_add]; ring

/-- A bound of the derivative is enough. -/
lemma of_deriv (hX : 2 ≤ X) (hc : Convex ℝ Ω) {f' : ℝ × EuclideanSpace ℝ (Fin d) → (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] F}
    (h0 : ∀ z ∈ Ω, ‖f z‖ ≤ X ^ a) (hf : ∀ z ∈ Ω, HasFDerivAt f (f' z) z) (h1 : ∀ z ∈ Ω, ‖f' z‖ ≤ X ^ a) : Lp U Ω X a f :=
  ⟨h0, fun z hz w hw => (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun x hx => (hf x hx).hasFDerivWithinAt) h1 hc hw hz).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity))⟩

/-- A quotient by `h`, when the derivatives are bounded by `h`. -/
lemma rel {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hX : 2 ≤ X) (hc : Convex ℝ Ω) {f' : ℝ × EuclideanSpace ℝ (Fin d) → (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] F}
    {h' : ℝ × EuclideanSpace ℝ (Fin d) → (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ} (hh : ∀ z ∈ Ω, 0 < h z)
    (h0 : ∀ z ∈ Ω, ‖f z‖ ≤ X ^ 4 * h z) (hf : ∀ z ∈ Ω, HasFDerivAt f (f' z) z) (h1 : ∀ z ∈ Ω, ‖f' z‖ ≤ X ^ 8 * h z)
    (dh : ∀ z ∈ Ω, HasFDerivAt h (h' z) z) (h2 : ∀ z ∈ Ω, ‖h' z‖ ≤ X ^ 8 * h z) : Lp U Ω X 13 fun z => (h z)⁻¹ • f z := by
  have hX0 : 0 < X := by linarith
  have b0 : ∀ z ∈ Ω, ‖(h z)⁻¹ • f z‖ ≤ X ^ 4 := fun z hz => by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hh z hz)).le, inv_mul_le_iff₀ (hh z hz), mul_comm]; exact h0 z hz
  refine of_deriv hX hc (f' := fun z => (h z)⁻¹ • f' z + (-(h z ^ 2)⁻¹ • h' z).smulRight (f z)) (fun z hz => (b0 z hz).trans (pow_le_pow_right₀ (by linarith) (by norm_num)))
    (fun z hz => ?_) (fun z hz => ?_)
  · exact ((hasDerivAt_inv (hh z hz).ne').comp_hasFDerivAt z (dh z hz)).smul (hf z hz)
  · have hp := hh z hz
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖(h z)⁻¹ • f' z‖ ≤ X ^ 8 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hp).le, inv_mul_le_iff₀ hp, mul_comm]; exact h1 z hz
    have e2 : ‖(-(h z ^ 2)⁻¹ • h' z).smulRight (f z)‖ ≤ X ^ 8 * X ^ 4 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ (h z ^ 2)⁻¹ * (X ^ 8 * h z) * (X ^ 4 * h z) := by
            gcongr
            · exact h2 z hz
            · exact h0 z hz
        _ = _ := by field_simp
    have e3 : X ^ 8 ≤ X ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e4 : 2 * X ^ 12 ≤ X ^ 13 := by rw [pow_succ X 12, mul_comm 2]; exact mul_le_mul_of_nonneg_left hX (by positivity)
    have e5 : X ^ 8 * X ^ 4 = X ^ 12 := by ring
    linarith

/-- A function of the time. -/
lemma time (hX : 2 ≤ X) (hc : Convex ℝ Ω) {q q' : ℝ → ℝ} (hq : ∀ z ∈ Ω, HasDerivAt q (U.g z.1 * q' z.1) z.1)
    (hg : ∀ z ∈ Ω, U.g z.1 ≤ X) (h0 : ∀ z ∈ Ω, |q z.1| ≤ X ^ 5) (h1 : ∀ z ∈ Ω, |q' z.1| ≤ X ^ 4) :
    Lp U Ω X 5 fun z => q z.1 := by
  refine of_deriv hX hc h0 (fun z hz => dv_time z.2 (hq z hz)) fun z hz => (norm_dv_le _ _).trans ?_
  rw [norm_zero, add_zero, abs_mul, abs_of_pos (U.g_pos _)]
  calc _ ≤ X * X ^ 4 := mul_le_mul (hg z hz) (h1 z hz) (abs_nonneg _) (by linarith)
    _ = _ := by ring

end Lp

/-- All the bounds by a power of the scale. -/
structure Sz (U : Mon d ξ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) (X C K : ℝ) (Z p Θ : ℝ → ℝ) (h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  X2 : 2 ≤ X
  cX : 11 * C ≤ X
  C1 : 1 ≤ C
  kX : K ≤ X
  K1 : 1 ≤ K
  bg : ∀ z ∈ Ω, U.g z.1 ≤ X
  bLa : ∀ z ∈ Ω, U.La z.1 ≤ X
  La0 : ∀ z ∈ Ω, 0 < U.La z.1
  bel : ∀ z ∈ Ω, U.el z.1 ≤ 3 * U.La z.1
  bZ : ∀ z ∈ Ω, Z z.1 ≤ X
  Θ1 : ∀ z ∈ Ω, 1 ≤ Θ z.1
  ΘX : ∀ z ∈ Ω, Θ z.1 ≤ X
  sm : ∀ z ∈ Ω, U.La z.1 * Z z.1 + p z.1 ≤ 1

section Bd

variable {U : Mon d ξ} {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {X C K : ℝ} {Z p Θ : ℝ → ℝ} {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (s : Sz U Ω X C K Z p Θ h) (P : Prof U Ω C Z h) {I : Set ℝ} (c : Clk U I Z p Θ) (hI : ∀ z ∈ Ω, z.1 ∈ I) (hc : Convex ℝ Ω)
include s hI hc

omit hI in
lemma lp_el : Lp U Ω X 5 fun z => U.el z.1 := by
  have hX := s.X2
  have hX0 : 0 < X := by linarith
  have h1 : ∀ z ∈ Ω, U.el z.1 ≤ X ^ 3 := fun z hz => by
    have h2 := s.bel z hz
    have h3 := s.bLa z hz
    have h4 : 4 * X ≤ X ^ 3 := by nlinarith [mul_nonneg hX0.le (by nlinarith : 0 ≤ X ^ 2 - 4)]
    linarith
  have hv := Lp.time (U := U) (Ω := Ω) (q := U.v) (q' := fun _ => 1) hX hc
  refine ⟨fun z hz => ?_, fun z hz w hw => ?_⟩
  · rw [Real.norm_of_nonneg (U.el_pos _).le]; exact (h1 z hz).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  · -- `el = exp (2 v - 2 logd)`
    have e : ∀ t, U.el t = Real.exp (2 * (U.v t - U.logd t)) := fun t => by
      rw [Reg.logd, sub_add_cancel_left, Mon.el, inv_pow, ← Real.exp_log (pow_pos (U.g_pos t) 2), ← Real.exp_neg, Real.log_pow]
      congr 1; push_cast; ring
    have hvd : |U.v z.1 - U.v w.1| ≤ X * ‖z - w‖ := by
      have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun z : ℝ × EuclideanSpace ℝ (Fin d) => U.v z.1) (C := X)
        (fun x _ => (dv_time (η := x.1) x.2 (U.deriv_v x.1)).hasFDerivWithinAt) (fun x hx => by
          refine (norm_dv_le _ _).trans ?_
          rw [norm_zero, add_zero, abs_of_pos (U.g_pos _)]; exact s.bg x hx) hc hw hz
      exact this
    have key : ∀ a b : ℝ, Real.exp a ≤ X ^ 3 → Real.exp b ≤ X ^ 3 → |Real.exp a - Real.exp b| ≤ X ^ 3 * |a - b| := by
      have k0 : ∀ a b : ℝ, b ≤ a → Real.exp a ≤ X ^ 3 → |Real.exp a - Real.exp b| ≤ X ^ 3 * |a - b| := fun a b hab ha => by
        rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab)), abs_of_nonneg (sub_nonneg.2 hab)]
        have h2 := Real.add_one_le_exp (b - a)
        have h3 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; congr 1; ring
        have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le
        have h5 := mul_le_mul_of_nonneg_right ha (sub_nonneg.2 hab)
        rw [h3]; linarith
      intro a b ha hb
      rcases le_total b a with h | h
      · exact k0 a b h ha
      · rw [abs_sub_comm, abs_sub_comm a]; exact k0 b a h hb
    have h2 := key _ _ ((e z.1) ▸ h1 z hz) ((e w.1) ▸ h1 w hw)
    rw [← e, ← e] at h2
    rw [Real.norm_eq_abs]
    refine h2.trans ?_
    have h3 : |2 * (U.v z.1 - U.logd z.1) - 2 * (U.v w.1 - U.logd w.1)| ≤ 2 * (X * ‖z - w‖) + 2 * |U.logd z.1 - U.logd w.1| := by
      rw [show 2 * (U.v z.1 - U.logd z.1) - 2 * (U.v w.1 - U.logd w.1) = 2 * (U.v z.1 - U.v w.1) - 2 * (U.logd z.1 - U.logd w.1) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two]; linarith
    have h4 := norm_nonneg (z - w)
    have h5 := abs_nonneg (U.logd z.1 - U.logd w.1)
    have h6 : 2 * (X * ‖z - w‖) ≤ X * X * ‖z - w‖ := by
      have := mul_le_mul_of_nonneg_right hX (mul_nonneg hX0.le h4); linarith
    have h7 : 2 * |U.logd z.1 - U.logd w.1| ≤ X * X * |U.logd z.1 - U.logd w.1| := mul_le_mul_of_nonneg_right (by nlinarith) h5
    calc _ ≤ X ^ 3 * (X * X * (‖z - w‖ + |U.logd z.1 - U.logd w.1|)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

lemma lp_time : Lp U Ω X 5 (fun z => U.La z.1) ∧ Lp U Ω X 5 (fun z => Z z.1) ∧ Lp U Ω X 5 (fun z => c.Z1 z.1) ∧
    Lp U Ω X 5 (fun z => p z.1) ∧ Lp U Ω X 5 (fun z => c.p1 z.1) ∧ Lp U Ω X 5 (fun z => Θ z.1) := by
  have hX := s.X2
  have hX0 : 0 < X := by linarith
  have w1 : X ≤ X ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have w2 : X ≤ X ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have w3 : 10 ≤ X ^ 4 := by have := pow_le_pow_left₀ (by norm_num) hX 4; linarith
  have w4 : X ^ 4 ≤ X ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w5 : 3 * X ≤ X ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hX 3
    calc 3 * X ≤ X ^ 3 * X := by gcongr; linarith
      _ = _ := by ring
  have hp : ∀ z ∈ Ω, 0 < p z.1 ∧ p z.1 ≤ 1 := fun z hz => ⟨c.p0 _ (hI z hz), by
    have := mul_pos (s.La0 z hz) (c.Z0 _ (hI z hz)); linarith [s.sm z hz]⟩
  have hs : ∀ z ∈ Ω, 10 * (U.La z.1 * Z z.1 + p z.1) ≤ 10 := fun z hz => by linarith [s.sm z hz]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Lp.time (q' := fun t => U.el t - U.La t) hX hc (fun z _ => U.deriv_La z.1) s.bg (fun z hz => ?_) fun z hz => ?_
    · rw [abs_of_pos (s.La0 z hz)]; exact (s.bLa z hz).trans w2
    · have := s.bel z hz; have := s.bLa z hz; have := U.el_pos z.1; have := s.La0 z hz
      rw [abs_le]; constructor <;> linarith
  · refine Lp.time hX hc (fun z hz => c.dZ _ (hI z hz)) s.bg (fun z hz => ?_) fun z hz => ?_
    · rw [abs_of_pos (c.Z0 _ (hI z hz))]; exact (s.bZ z hz).trans w2
    · exact (c.bZ1 _ (hI z hz)).trans ((s.bZ z hz).trans w1)
  · exact Lp.time hX hc (fun z hz => c.dZ1 _ (hI z hz)) s.bg (fun z hz => (c.bZ1 _ (hI z hz)).trans ((s.bZ z hz).trans w2))
      fun z hz => (c.bZ2 _ (hI z hz)).trans ((s.bZ z hz).trans w1)
  · refine Lp.time hX hc (fun z hz => c.dp _ (hI z hz)) s.bg (fun z hz => ?_) fun z hz => ?_
    · rw [abs_of_pos (hp z hz).1]; linarith [(hp z hz).2]
    · exact (c.bp1 _ (hI z hz)).trans ((hs z hz).trans w3)
  · exact Lp.time hX hc (fun z hz => c.dp1 _ (hI z hz)) s.bg (fun z hz => (c.bp1 _ (hI z hz)).trans ((hs z hz).trans (w3.trans w4)))
      fun z hz => (c.bp2 _ (hI z hz)).trans ((hs z hz).trans w3)
  · refine Lp.time (q' := fun t => -(p t * Θ t)) hX hc (fun z hz => (c.dΘ _ (hI z hz)).congr_deriv (by ring)) s.bg (fun z hz => ?_) fun z hz => ?_
    · rw [abs_of_pos (c.Θ0 _ (hI z hz))]; exact (s.ΘX z hz).trans w2
    · rw [abs_neg, abs_mul, abs_of_pos (hp z hz).1, abs_of_pos (c.Θ0 _ (hI z hz))]
      have := mul_le_mul (hp z hz).2 (s.ΘX z hz) (c.Θ0 _ (hI z hz)).le (by norm_num)
      linarith

include c in
lemma lp_space : Lp U Ω X 13 (fun z => (h z)⁻¹ * P.S z) ∧ Lp U Ω X 13 (fun z => (h z)⁻¹ * P.h1 z) ∧
    Lp U Ω X 13 (fun z => (h z)⁻¹ * P.S1 z) ∧ Lp U Ω X 13 (fun z => (h z)⁻¹ • P.Gh z) ∧ Lp U Ω X 13 (fun z => (h z)⁻¹ • P.GS z) := by
  have hX := s.X2
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hC := s.C1
  have hCX := s.cX
  have hZ : ∀ z ∈ Ω, 0 < Z z.1 := fun z hz => c.Z0 _ (hI z hz)
  have hr : ∀ z ∈ Ω, √(Z z.1) ≤ X := fun z hz => Real.sqrt_le_iff.2 ⟨hX0.le, (s.bZ z hz).trans (le_self_pow₀ hX1 (by norm_num))⟩
  -- monomials
  have mZ : ∀ z ∈ Ω, ∀ i j : ℕ, C * (Z z.1 ^ i * √(Z z.1) ^ j * h z) ≤ X ^ (i + j + 1) / 11 * h z := fun z hz i j => by
    have h1 := pow_le_pow_left₀ (hZ z hz).le (s.bZ z hz) i
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr z hz) j
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := P.pos z hz
    calc _ = C * (Z z.1 ^ i * √(Z z.1) ^ j) * h z := by ring
      _ ≤ (X / 11) * (X ^ i * X ^ j) * h z :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) h3 (by have := hZ z hz; positivity) (by linarith)) h4.le
      _ = _ := by ring
  have up : ∀ n m : ℕ, n ≤ m → X ^ n / 11 ≤ X ^ m := fun n m h => by
    have := pow_le_pow_right₀ hX1 h
    have : 0 < X ^ n := by positivity
    linarith
  have gL : ∀ z ∈ Ω, ∀ a : ℝ, |a| ≤ X ^ 4 / 11 * h z → |-(U.g z.1 * U.La z.1 * a)| ≤ X ^ 6 / 11 * h z := fun z hz a ha => by
    have h1 := s.bg z hz; have h2 := s.bLa z hz; have h3 := s.La0 z hz; have h4 := U.g_pos z.1; have h5 := P.pos z hz
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos h3, abs_of_pos h4]
    calc _ ≤ X * X * (X ^ 4 / 11 * h z) := by gcongr
      _ = _ := by ring
  have gL' : ∀ z ∈ Ω, ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ ≤ X ^ 4 / 11 * h z → ‖-(U.g z.1 * U.La z.1) • a‖ ≤ X ^ 6 / 11 * h z := fun z hz a ha => by
    have h1 := s.bg z hz; have h2 := s.bLa z hz; have h3 := s.La0 z hz; have h4 := U.g_pos z.1; have h5 := P.pos z hz
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ X * X * (X ^ 4 / 11 * h z) := by gcongr
      _ = _ := by ring
  have to4 : ∀ z ∈ Ω, ∀ n : ℕ, n ≤ 4 → ∀ a : ℝ, a ≤ X ^ n / 11 * h z → a ≤ X ^ 4 / 11 * h z := fun z hz n hn a ha => by
    have := pow_le_pow_right₀ hX1 hn
    have := P.pos z hz
    exact ha.trans (by gcongr)
  have fin : ∀ z ∈ Ω, ∀ a b : ℝ, a ≤ X ^ 6 / 11 * h z → b ≤ X ^ 4 / 11 * h z → a + b ≤ X ^ 8 * h z := fun z hz a b ha hb => by
    have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 (show 6 ≤ 8 by norm_num)) (P.pos z hz).le
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 (show 4 ≤ 8 by norm_num)) (P.pos z hz).le
    have h3 := mul_pos (pow_pos hX0 8) (P.pos z hz)
    linarith
  have f4 : ∀ z ∈ Ω, ∀ a : ℝ, a ≤ X ^ 4 / 11 * h z → a ≤ X ^ 4 * h z := fun z hz a ha =>
    ha.trans (mul_le_mul_of_nonneg_right (up 4 4 le_rfl) (P.pos z hz).le)
  have c1 : ∀ z ∈ Ω, |P.h1 z| ≤ X ^ 4 / 11 * h z := fun z hz => to4 z hz 2 (by norm_num) _ (by simpa using (P.bh1 z hz).trans (by simpa using mZ z hz 1 0))
  have c2 : ∀ z ∈ Ω, |P.h2 z| ≤ X ^ 4 / 11 * h z := fun z hz => to4 z hz 3 (by norm_num) _ (by simpa using (P.bh2 z hz).trans (by simpa using mZ z hz 2 0))
  have c3 : ∀ z ∈ Ω, |P.S z| ≤ X ^ 4 / 11 * h z := fun z hz => to4 z hz 2 (by norm_num) _ (by simpa using (P.bS z hz).trans (by simpa using mZ z hz 1 0))
  have c4 : ∀ z ∈ Ω, |P.S1 z| ≤ X ^ 4 / 11 * h z := fun z hz => to4 z hz 3 (by norm_num) _ (by simpa using (P.bS1 z hz).trans (by simpa using mZ z hz 2 0))
  have c5 : ∀ z ∈ Ω, |P.S2 z| ≤ X ^ 4 / 11 * h z := fun z hz => to4 z hz 4 (by norm_num) _ (by simpa using (P.bS2 z hz).trans (by simpa using mZ z hz 3 0))
  have c6 : ∀ z ∈ Ω, ‖P.Gh z‖ ≤ X ^ 4 / 11 * h z := fun z hz => to4 z hz 2 (by norm_num) _ (by simpa using (P.bGh z hz).trans (by simpa using mZ z hz 0 1))
  have c7 : ∀ z ∈ Ω, ‖P.Gh1 z‖ ≤ X ^ 4 / 11 * h z := fun z hz => to4 z hz 3 (by norm_num) _ (by simpa using (P.bGh1 z hz).trans (by simpa using mZ z hz 1 1))
  have c8 : ∀ z ∈ Ω, ‖P.GS z‖ ≤ X ^ 4 / 11 * h z := fun z hz => to4 z hz 3 (by norm_num) _ (by simpa using (P.bGS z hz).trans (by simpa using mZ z hz 1 1))
  have c9 : ∀ z ∈ Ω, ‖P.GS1 z‖ ≤ X ^ 4 / 11 * h z := fun z hz => to4 z hz 4 (by norm_num) _ (by simpa using (P.bGS1 z hz).trans (by simpa using mZ z hz 2 1))
  have c10 : ∀ z ∈ Ω, ‖P.Hh z‖ ≤ X ^ 4 / 11 * h z := fun z hz => to4 z hz 2 (by norm_num) _ (by simpa using (P.bHh z hz).trans (by simpa using mZ z hz 1 0))
  have c11 : ∀ z ∈ Ω, ‖P.HS z‖ ≤ X ^ 4 / 11 * h z := fun z hz => to4 z hz 3 (by norm_num) _ (by simpa using (P.bHS z hz).trans (by simpa using mZ z hz 2 0))
  have dhb : ∀ z ∈ Ω, ‖dv (-(U.g z.1 * U.La z.1 * P.h1 z)) (P.Gh z)‖ ≤ X ^ 8 * h z := fun z hz =>
    (norm_dv_le _ _).trans (fin z hz _ _ (gL z hz _ (c1 z hz)) (c6 z hz))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Lp.rel hX hc P.pos (fun z hz => f4 z hz _ (c3 z hz)) P.dS (fun z hz => (norm_dv_le _ _).trans (fin z hz _ _ (gL z hz _ (c4 z hz)) (c8 z hz))) P.dh dhb
  · exact Lp.rel hX hc P.pos (fun z hz => f4 z hz _ (c1 z hz)) P.dh1 (fun z hz => (norm_dv_le _ _).trans (fin z hz _ _ (gL z hz _ (c2 z hz)) (c7 z hz))) P.dh dhb
  · exact Lp.rel hX hc P.pos (fun z hz => f4 z hz _ (c4 z hz)) P.dS1 (fun z hz => (norm_dv_le _ _).trans (fin z hz _ _ (gL z hz _ (c5 z hz)) (c9 z hz))) P.dh dhb
  · exact Lp.rel hX hc P.pos (fun z hz => f4 z hz _ (c6 z hz)) P.dGh (fun z hz => (norm_dV_le₂ _ _).trans (fin z hz _ _ (gL' z hz _ (c7 z hz)) (c10 z hz))) P.dh dhb
  · exact Lp.rel hX hc P.pos (fun z hz => f4 z hz _ (c8 z hz)) P.dGS (fun z hz => (norm_dV_le₂ _ _).trans (fin z hz _ _ (gL' z hz _ (c9 z hz)) (c11 z hz))) P.dh dhb

/-- `P` and `k` are Lipschitz. -/
lemma lp_quot (hM : ∀ z ∈ Ω, Θ z.1 * h z / 2 ≤ M P c K z) : Lp U Ω X 100 (fun z => 1 - V P c K z * (M P c K z)⁻¹) ∧
    Lp U Ω X 100 fun z => (M P c K z)⁻¹ • G P c K z := by
  have hX := s.X2
  have hel := lp_el s hc
  obtain ⟨hL, hZ, hZ1, hp, hp1, hΘ⟩ := lp_time s c hI hc
  obtain ⟨hS, hh1, hS1, hGh, hGS⟩ := lp_space s P c hI hc
  have h2 : Lp U Ω X 1 fun _ => (2 : ℝ) := Lp.const hX (by simpa using hX)
  have h1 : Lp U Ω X 1 fun _ => (1 : ℝ) := Lp.const hX (by simp; linarith)
  have hK : Lp U Ω X 1 fun _ => K := Lp.const hX (by rw [Real.norm_of_nonneg (by linarith [s.K1]), pow_one]; exact s.kX)
  have hy : Lp U Ω X 11 fun z => c.y U z.1 := hL.mul hX hZ
  have hy1 : Lp U Ω X 13 fun z => c.y1 U z.1 := ((hel.sub hX hL).mul hX hZ).add hX (hL.mul hX hZ1)
  have hD : Lp U Ω X 24 fun z => c.D U z.1 := by
    have := (hy.mul hX hy).add hX (hy.mul hX hp)
    have e : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => c.D U z.1) = fun z => c.y U z.1 * c.y U z.1 + c.y U z.1 * p z.1 := by
      funext z; rw [Clk.D, sq]
    rw [e]; exact this
  have hD1 : Lp U Ω X 29 fun z => c.D1 U z.1 := (((h2.mul hX hy).mul hX hy1).add hX (hy1.mul hX hp)).add hX (hy.mul hX hp1)
  have hKD := h1.add hX (hK.mul hX hD)
  have hα : Lp U Ω X 33 fun z => c.α U K z.1 := hΘ.mul hX hKD
  have hα1 : Lp U Ω X 40 fun z => c.α1 U K z.1 := hΘ.mul hX ((hK.mul hX hD1).sub hX (hp.mul hX hKD))
  have hβ : Lp U Ω X 11 fun z => c.β U z.1 := (hΘ.mul hX hL).neg
  have hβ1 : Lp U Ω X 18 fun z => c.β1 U z.1 := hΘ.mul hX ((hp.mul hX hL).sub hX (hel.sub hX hL))
  have hm := hα.add hX (hβ.mul hX hS)
  have hv := (hα1.add hX (hβ1.mul hX hS)).sub hX (hL.mul hX ((hα.mul hX hh1).add hX (hβ.mul hX hS1)))
  have hG := (hα.smul hX hGh).add hX (hβ.smul hX hGS)
  have em : ∀ z ∈ Ω, (h z)⁻¹ * M P c K z = c.α U K z.1 + c.β U z.1 * ((h z)⁻¹ * P.S z) := fun z hz => by
    have := (P.pos z hz).ne'; rw [M]; field_simp
  have hi := hm.inv (b := 1) hX (fun z hz => by
    rw [← em z hz, pow_one]
    have h3 := P.pos z hz
    have h4 : 1 / 2 ≤ (h z)⁻¹ * M P c K z := by
      rw [le_inv_mul_iff₀ h3]
      have := mul_le_mul_of_nonneg_right (s.Θ1 z hz) h3.le
      linarith [hM z hz]
    have := mul_le_mul hX h4 (by norm_num) (by linarith)
    linarith)
  have hA := (h1.sub hX (hv.mul hX hi)).mono hX (show _ ≤ 100 by norm_num)
  have hk := (hi.smul hX hG).mono hX (show _ ≤ 100 by norm_num)
  have cg : ∀ {F : Type} [NormedAddCommGroup F] {f g : ℝ × EuclideanSpace ℝ (Fin d) → F}, Lp U Ω X 100 f → (∀ z ∈ Ω, g z = f z) → Lp U Ω X 100 g :=
    fun h e => ⟨fun z hz => by rw [e z hz]; exact h.1 z hz, fun z hz w hw => by rw [e z hz, e w hw]; exact h.2 z hz w hw⟩
  have hMp : ∀ z ∈ Ω, M P c K z ≠ 0 := fun z hz => by
    have h3 := P.pos z hz
    have := mul_le_mul_of_nonneg_right (s.Θ1 z hz) h3.le
    have := hM z hz
    intro h0; linarith
  refine ⟨cg hA fun z hz => ?_, cg hk fun z hz => ?_⟩
  · have h3 := (P.pos z hz).ne'; have h4 := hMp z hz
    rw [← em z hz, V]; field_simp
  · have h3 := (P.pos z hz).ne'; have h4 := hMp z hz
    rw [← em z hz, G, smul_smul, smul_smul, mul_comm (c.α U K z.1), mul_comm (c.β U z.1), ← smul_smul, ← smul_smul, ← smul_add, smul_smul]
    congr 1; field_simp

end Bd

/-- **The barrier.** -/
theorem heat_bar (d : ℕ) {C : ℝ} (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {ξ : ℝ} {U : Mon d ξ} {T c₀ lam ρ X : ℝ}
    {Z p Θ : ℝ → ℝ} {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (P : Prof U (U.slab T c₀ lam ρ) C Z h) {I : Set ℝ} (c : Clk U I Z p Θ),
    BigLam U T c₀ lam ρ → (∀ z ∈ U.slab T c₀ lam ρ, z.t ∈ I) → Sz U (U.slab T c₀ lam ρ) X C K Z p Θ h →
    X ^ 100 ≤ Real.exp (lam / 8) → (∃ B, ∀ z ∈ U.slab T c₀ lam ρ, h z ≤ B) →
    (∀ z ∈ U.slab T c₀ lam ρ, C₀ * (U.La z.t * Z z.t + p z.t) ≤ 1 ∧ 2 * C₀ * (U.La z.t * Z z.t + p z.t) ^ 2 ≤ p z.t + c.p1 z.t ∧
      Real.exp (-(lam / 4)) ≤ (p z.t + c.p1 z.t) / 200 ∧ 2 * Real.exp (-(lam / 16)) ≤ h z) →
    (∀ z ∈ U.slab T c₀ lam ρ, ρ - 2 ≤ ‖z.x‖ → 32 * Real.exp (lam + c₀ + 1) ≤ h z) →
    ∃ S : Bar U.toReg T c₀ lam ρ, (∀ z : Mink d, S.M z = M P c K z) ∧
      ∀ z : Mink d, z ∈ U.slab T c₀ lam ρ → Θ z.t * h z / 2 ≤ M P c K z ∧ M P c K z ≤ 2 * (Θ z.t * h z) ∧
        ∃ D : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ, HasFDerivAt (M P c K) D z ∧ ‖D‖ ≤ U.g z.t * M P c K z := by
  obtain ⟨K, hK, C1, hC1, hdiv⟩ := heat_div d hC
  refine ⟨K, hK, 200 * C1 ^ 2, by nlinarith, ?_⟩
  intro ξ U T c₀ lam ρ X Z p Θ h P I c hb hI hs hX hup hsm hside
  have hC2 : C1 ≤ C1 ^ 2 := le_self_pow₀ hC1 (by norm_num)
  have hg : ∀ z ∈ U.slab T c₀ lam ρ, 0 < U.g z.t := fun z _ => U.g_pos _
  have hε : ∀ z ∈ U.slab T c₀ lam ρ, 0 < U.La z.t * Z z.t ∧ 0 < p z.t := fun z hz =>
    ⟨mul_pos (hs.La0 z hz) (c.Z0 _ (hI z hz)), c.p0 _ (hI z hz)⟩
  have hd := fun (z : Mink d) (hz : z ∈ U.slab T c₀ lam ρ) => hdiv P c z hz (hI z hz) (hs.La0 z hz) (hs.bel z hz) (by
    have h1 := (hsm z hz).1
    have h2 := hε z hz
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith) (by change 0 ≤ U.La z.t * Z z.t + p z.t; linarith)) h1)
  have hT : ∀ z : Mink d, z ∈ U.slab T c₀ lam ρ → 0 < Θ z.t * h z := fun z hz => mul_pos (c.Θ0 _ (hI z hz)) (P.pos z hz)
  have hM : ∀ z : Mink d, z ∈ U.slab T c₀ lam ρ → 0 < M P c K z := fun z hz => by
    have h1 := (hd z hz).1.1; have h2 := hT z hz
    change Θ z.t * h z / 2 ≤ _ at h1; linarith
  have hh : ∀ z : Mink d, z ∈ U.slab T c₀ lam ρ → h z / 2 ≤ M P c K z := fun z hz => by
    have h1 := (hd z hz).1.1
    have := mul_le_mul_of_nonneg_right (hs.Θ1 z hz) (P.pos z hz).le
    change Θ z.t * h z / 2 ≤ _ at h1; change 1 * h z ≤ Θ z.t * h z at this; linarith
  have hV : ∀ z : Mink d, z ∈ U.slab T c₀ lam ρ → |V P c K z * (M P c K z)⁻¹| ≤ 1 / 50 := fun z hz => by
    rw [← div_eq_mul_inv, abs_div, abs_of_pos (hM z hz), div_le_iff₀ (hM z hz)]
    refine (hd z hz).2.1.trans ?_
    have h1 : C1 * (U.La z.t * Z z.t + p z.t) ≤ 1 / 200 := by
      have h2 := (hsm z hz).1
      have h3 := mul_le_mul_of_nonneg_right hC2 (by linarith [(hε z hz).1, (hε z hz).2] : 0 ≤ U.La z.t * Z z.t + p z.t)
      linarith
    have h4 := mul_le_mul_of_nonneg_right h1 (hT z hz).le
    rw [mul_assoc] at h4
    have h5 := (hd z hz).1.1
    change Θ z.t * h z / 2 ≤ _ at h5
    refine h4.trans ?_
    linarith [hT z hz]
  have hk : ∀ z : Mink d, z ∈ U.slab T c₀ lam ρ → ‖(M P c K z)⁻¹ • G P c K z‖ ≤ U.g z.t / 4 := fun z hz => by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hM z hz)).le, inv_mul_le_iff₀ (hM z hz)]
    refine (hd z hz).2.2.1.trans ?_
    change C1 * (√(Z z.t) * (Θ z.t * h z)) ≤ _
    have hZ := c.Z0 _ (hI z hz)
    have h1 : 8 * (C1 * √(Z z.t)) ≤ U.g z.t := by
      refine abs_le_of_sq_le_sq' ?_ (hg z hz).le |>.2
      have e1 : U.el z.t * U.g z.t ^ 2 = 1 := by rw [Mon.el, ← mul_pow, inv_mul_cancel₀ (hg z hz).ne', one_pow]
      have h2 := (hsm z hz).1
      have h3 : C1 ^ 2 * (U.el z.t * Z z.t) ≤ C1 ^ 2 * (3 * U.La z.t * Z z.t) := by
        have := hs.bel z hz
        change U.el z.t ≤ 3 * U.La z.t at this
        gcongr
      have h4 : 0 ≤ C1 ^ 2 * p z.t := mul_nonneg (sq_nonneg _) (hε z hz).2.le
      have h5 : 64 * C1 ^ 2 * Z z.t * U.el z.t ≤ 1 := by linarith
      calc (8 * (C1 * √(Z z.t))) ^ 2 = 64 * C1 ^ 2 * √(Z z.t) ^ 2 := by ring
        _ = 64 * C1 ^ 2 * Z z.t * (U.el z.t * U.g z.t ^ 2) := by rw [Real.sq_sqrt hZ.le, e1, mul_one]
        _ = (64 * C1 ^ 2 * Z z.t * U.el z.t) * U.g z.t ^ 2 := by ring
        _ ≤ 1 * U.g z.t ^ 2 := by gcongr
        _ = _ := one_mul _
    have h5 := (hd z hz).1.1
    change Θ z.t * h z / 2 ≤ _ at h5
    have h6 := mul_le_mul_of_nonneg_right h1 (hT z hz).le
    have h7 := mul_le_mul_of_nonneg_left h5 (hg z hz).le
    linarith
  have hlp := lp_quot hs P c hI convex_slab (K := K) fun z hz => (hd z hz).1.1
  have hX0 : 0 ≤ X ^ 100 := by have := hs.X2; positivity
  refine ⟨{
    M := M P c K
    P := fun z => 1 - V P c K z * (M P c K z)⁻¹
    k := fun z => (M P c K z)⁻¹ • G P c K z
    M_ge := fun z hz => by linarith [hh z hz, (hsm z hz).2.2.2]
    M_le := ?_
    deriv := fun z hz => ?_
    P_ge := fun z hz => by linarith [(abs_le.1 (hV z hz)).2]
    P_le := fun z hz => by linarith [(abs_le.1 (hV z hz)).1]
    k_le := hk
    lipP := fun z hz w hw => (hlp.1.2 z hz w hw).trans (mul_le_mul_of_nonneg_right hX (by positivity))
    lipk := fun z hz w hw => (hlp.2.2 z hz w hw).trans (mul_le_mul_of_nonneg_right hX (by positivity))
    side := fun z hz hx => ?_
    div := ?_ }, fun _ => rfl, fun z hz => ⟨(hd z hz).1.1, (hd z hz).1.2, _, dM P c K hz (hI z hz), ?_⟩⟩
  · obtain ⟨B, hB⟩ := hup
    refine ⟨2 * (X * B), fun z hz => (hd z hz).1.2.trans ?_⟩
    have := mul_le_mul (hs.ΘX z hz) (hB z hz) (P.pos z hz).le (by linarith [hs.X2])
    linarith
  · have hM' := hM z hz
    refine (dM P c K hz (hI z hz)).congr_fderiv (congrArg₂ dv ?_ ?_)
    · change U.g z.t * V P c K z = _
      field_simp; ring
    · rw [smul_smul, mul_inv_cancel₀ hM'.ne', one_smul]
  · have h1 := hside z hz hx
    have hM' := hM z hz
    rw [div_le_iff₀ hM']
    have h2 := mul_le_mul_of_nonneg_left (show 16 * Real.exp (lam + c₀ + 1) ≤ M P c K z by linarith [hh z hz]) (show 0 ≤ Real.exp (-lam) / 16 by positivity)
    refine le_trans ?_ h2
    have e1 : Real.exp (-lam) / 16 * (16 * Real.exp (lam + c₀ + 1)) = Real.exp (c₀ + 1) := by
      rw [show lam + c₀ + 1 = lam + (c₀ + 1) by ring, Real.exp_add lam, Real.exp_neg]; field_simp
    rw [e1]
    have h3 : U.v z.t < T + c₀ + 1 := hz.2
    exact Real.exp_le_exp.2 (by linarith)
  · obtain ⟨Lg, hLg⟩ := U.lip_g (U.time (T + c₀ + 1))
    have h1 : ∀ᵐ η : ℝ, η ∈ Icc U.η₁ (U.time (T + c₀ + 1)) → DifferentiableWithinAt ℝ U.g (Icc U.η₁ (U.time (T + c₀ + 1))) η :=
      hLg.ae_differentiableWithinAt_of_mem
    have h2 : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d), z.1 ∈ Icc U.η₁ (U.time (T + c₀ + 1)) →
        DifferentiableWithinAt ℝ U.g (Icc U.η₁ (U.time (T + c₀ + 1))) z.1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae h1
    have h3 : ∀ᵐ z : Mink d, z.t ∈ Icc U.η₁ (U.time (T + c₀ + 1)) →
        DifferentiableWithinAt ℝ U.g (Icc U.η₁ (U.time (T + c₀ + 1))) z.t := h2
    filter_upwards [h3] with z hz hzs
    obtain ⟨a1, a2⟩ := slab_after hb hzs
    have hdg := (hz ⟨a1.le, a2.le⟩).differentiableAt (Icc_mem_nhds a1 a2)
    have hzs' := hsm z hzs
    obtain ⟨α, G₀, a₁, L₁, k1, k2, k3⟩ := (hd z hzs).2.2.2 _ hdg.hasDerivAt (U.deriv_g_ge a1 hdg.hasDerivAt) (by
      refine le_trans ?_ hzs'.2.1
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    refine ⟨α, G₀, a₁, L₁, k1, k2, k3.trans (neg_le_neg ?_)⟩
    have h4 := mul_le_mul_of_nonneg_left hzs'.2.2.1 (mul_pos (U.g_pos z.t) (hM z hzs)).le
    change _ ≤ U.g z.t * M P c K z * ((p z.t + c.p1 z.t) / 200)
    linarith
  · have hM' := hM z hz
    have g0 := hg z hz
    refine (norm_dv_le _ _).trans ?_
    have e1 : V P c K z = V P c K z * (M P c K z)⁻¹ * M P c K z := by field_simp
    have e2 : G P c K z = M P c K z • (M P c K z)⁻¹ • G P c K z := by rw [smul_smul, mul_inv_cancel₀ hM'.ne', one_smul]
    change |U.g z.t * V P c K z| + _ ≤ _
    rw [e2, norm_smul, Real.norm_of_nonneg hM'.le, e1, abs_mul, abs_mul, abs_of_pos g0, abs_of_pos hM']
    have h1 := mul_le_mul_of_nonneg_left (hV z hz) (mul_pos g0 hM').le
    have h2 := mul_le_mul_of_nonneg_left (hk z hz) hM'.le
    have h3 := mul_pos g0 hM'
    linarith

end Heat

end UniverseBirth
