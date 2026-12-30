/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthFull

/-!
# The full barrier: existence and comparison with the profile without walls
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Fu

open JMix Sel Hx

variable {d : ℕ} {ξ : ℝ}

/-- The barrier made from a solution of the heat equation. -/
noncomputable def Ph (U : Mon d ξ) (L E N : ℝ) (n : ℕ) (C₁ K₀ : ℝ) (h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Th U C₁ (ee U L N) n N z.1 * (1 + K₀ * ((U.La z.1 * zz U L E N n z.1) ^ 2 + U.La z.1 * zz U L E N n z.1 * pp U C₁ (ee U L N) n N z.1)) *
    h (TT U (KN U L N) z.1, z.2) +
  -(Th U C₁ (ee U L N) n N z.1 * U.La z.1) *
    (h (TT U (KN U L N) z.1, z.2) * ‖(h (TT U (KN U L N) z.1, z.2))⁻¹ • dx h (TT U (KN U L N) z.1, z.2)‖ ^ 2)

lemma cmp1 {a c h w b : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hw : 0 ≤ w) (hc0 : 0 ≤ c) (hc : c ≤ a + b * w) :
    c ^ 2 / (h + w) ≤ a ^ 2 / h + b ^ 2 * w := by
  rw [div_le_iff₀ (by linarith)]
  have h1 : c ^ 2 ≤ (a + b * w) ^ 2 := pow_le_pow_left₀ hc0 hc 2
  refine h1.trans ?_
  have e : (a ^ 2 / h + b ^ 2 * w) * (h + w) - (a + b * w) ^ 2 = w * (a - b * h) ^ 2 / h := by field_simp; ring
  have : 0 ≤ w * (a - b * h) ^ 2 / h := by positivity
  linarith

lemma cmp2 {a c h w b s : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hw : 0 ≤ w) (hb : 0 ≤ b) (hc : a - b * w ≤ c) (hc0 : 0 ≤ c) (hs : a ≤ s * h) (hs0 : 0 ≤ s) :
    a ^ 2 / h - c ^ 2 / (h + w) ≤ (s ^ 2 + 2 * s * b) * w := by
  have h1 : a ^ 2 - 2 * a * (b * w) ≤ c ^ 2 := by
    have hbw := mul_nonneg hb hw
    rcases le_total a (b * w) with h | h
    · nlinarith [sq_nonneg c]
    · have := pow_le_pow_left₀ (sub_nonneg.2 h) hc 2
      nlinarith [sq_nonneg (b * w)]
  have h2 : (a ^ 2 - 2 * a * (b * w)) / (h + w) ≤ c ^ 2 / (h + w) := by gcongr
  have h3 : a ^ 2 / h - (a ^ 2 - 2 * a * (b * w)) / (h + w) = (a / h) * w * ((a + 2 * b * h) / (h + w)) := by field_simp; ring
  have h4 : a / h ≤ s := (div_le_iff₀ hh).2 hs
  have h5 : (a + 2 * b * h) / (h + w) ≤ s + 2 * b := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ (s + 2 * b) * w := by positivity
    linarith
  have h6 : (a / h) * w * ((a + 2 * b * h) / (h + w)) ≤ s * w * (s + 2 * b) := by gcongr
  linarith [h3 ▸ h6]

lemma smul_sq {h : ℝ} (hh : 0 < h) (v : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : h * ‖h⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 / h := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le]; field_simp

lemma wa_nonneg {Ew s₀ : ℝ} (hE : 0 < Ew) (Gr : Finset (EuclideanSpace ℝ (Fin d))) (p) : 0 ≤ wa Ew s₀ Gr p :=
  Finset.sum_nonneg fun u _ => by unfold wl; positivity

lemma dx_wa {Ew s₀ b : ℝ} (hE : 0 < Ew) {Gr : Finset (EuclideanSpace ℝ (Fin d))} (hG : ∀ u ∈ Gr, ‖u‖ ≤ b) (p) :
    ‖dx (wa Ew s₀ Gr) p‖ ≤ b * wa Ew s₀ Gr p := by
  have hc : ∀ u : EuclideanSpace ℝ (Fin d), ContDiff ℝ (1 : ℕ) fun y => wl Ew s₀ u (p.1, y) := fun u => by
    simp only [wl]
    have h1 : ContDiff ℝ (1 : ℕ) fun y : EuclideanSpace ℝ (Fin d) => ⟪u, y⟫ := (innerSL ℝ u).contDiff
    exact contDiff_const.mul ((h1.add contDiff_const).exp)
  have e : dx (wa Ew s₀ Gr) p = ∑ u ∈ Gr, dx (wl Ew s₀ u) p := by
    unfold wa dx
    exact fderiv_fun_sum fun u _ => (hc u).differentiable (by norm_num) _
  rw [e, wa, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [dx_wl, norm_smul, innerSL_apply_norm]
  have : 0 < wl Ew s₀ u p := by unfold wl; positivity
  rw [Real.norm_of_nonneg this.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hG u hu) this.le

/-- **Comparison** of the barrier with and without walls. -/
lemma Ph_cmp {U : Mon d ξ} {L E N : ℝ} {n : ℕ} {C₀ C₁ K₀ Cg b : ℝ} {h w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hh : Hs h) (hw : Hs w)
    (hK : 1 ≤ K₀) (hC₁ : 0 ≤ C₁) (hC₀ : K₀ ≤ C₀) (hCg : 2 * Cg ^ 2 ≤ C₀) (hCg1 : 1 ≤ Cg) (hb : 0 ≤ b) {t : ℝ} (hN : Nu U L E N n C₀ C₁ t) (hbo : b ^ 2 ≤ oo U L N n (U.v t))
    (x : EuclideanSpace ℝ (Fin d)) (h0 : 0 < h (TT U (KN U L N) t, x)) (w0 : 0 ≤ w (TT U (KN U L N) t, x))
    (dh : ‖dx h (TT U (KN U L N) t, x)‖ ≤ Cg * √(zz U L E N n t) * h (TT U (KN U L N) t, x)) (dw : ‖dx w (TT U (KN U L N) t, x)‖ ≤ b * w (TT U (KN U L N) t, x)) :
    (Th U C₁ (ee U L N) n N t * h (TT U (KN U L N) t, x) / 2 ≤ Ph U L E N n C₁ K₀ h (t, x) ∧
      Ph U L E N n C₁ K₀ h (t, x) ≤ 2 * (Th U C₁ (ee U L N) n N t * h (TT U (KN U L N) t, x))) ∧
    Ph U L E N n C₁ K₀ h (t, x) ≤ Ph U L E N n C₁ K₀ (fun p => h p + w p) (t, x) ∧
    Ph U L E N n C₁ K₀ (fun p => h p + w p) (t, x) ≤ Ph U L E N n C₁ K₀ h (t, x) + (2 + 3 * Cg ^ 2) * (Th U C₁ (ee U L N) n N t * w (TT U (KN U L N) t, x)) := by
  have hT := hN.T0
  have hs : 0 < TT U (KN U L N) t + 0 := by linarith
  have ed : dx (fun p => h p + w p) (TT U (KN U L N) t, x) = dx h (TT U (KN U L N) t, x) + dx w (TT U (KN U L N) t, x) :=
    fderiv_fun_add ((sec hh.1 hs 1 x).differentiableAt (by norm_num)) ((sec hw.1 hs 1 x).differentiableAt (by norm_num))
  have hZ := hN.Z0; have hLa := hN.La0; have hΘ := hN.Θ1; have ha := hN.a; have h6 := hN.oZ; have h7 := hN.La1
  have hp : 0 ≤ pp U C₁ (ee U L N) n N t := mul_nonneg hC₁ hN.o0.le
  simp only [Ph, ed]
  rw [smul_sq h0, smul_sq (by linarith)]
  generalize h (TT U (KN U L N) t, x) = H at *
  generalize w (TT U (KN U L N) t, x) = W at *
  have t1 := norm_add_le (dx h (TT U (KN U L N) t, x)) (dx w (TT U (KN U L N) t, x))
  have t2 := norm_sub_le (dx h (TT U (KN U L N) t, x) + dx w (TT U (KN U L N) t, x)) (dx w (TT U (KN U L N) t, x))
  rw [add_sub_cancel_right] at t2
  have hc0 := norm_nonneg (dx h (TT U (KN U L N) t, x) + dx w (TT U (KN U L N) t, x))
  generalize ‖dx h (TT U (KN U L N) t, x) + dx w (TT U (KN U L N) t, x)‖ = c at *
  have ha0 := norm_nonneg (dx h (TT U (KN U L N) t, x))
  generalize ‖dx h (TT U (KN U L N) t, x)‖ = a at *
  generalize ‖dx w (TT U (KN U L N) t, x)‖ = a' at *
  have c1 := cmp1 (b := b) ha0 h0 w0 hc0 (by linarith)
  have c2 := cmp2 ha0 h0 w0 hb (by linarith) hc0 dh (by positivity)
  generalize zz U L E N n t = Z at *
  generalize pp U C₁ (ee U L N) n N t = p at *
  generalize Th U C₁ (ee U L N) n N t = Θ at *
  generalize U.La t = l at *
  have hq := Real.sq_sqrt hZ.le
  have hq0 := Real.sqrt_nonneg Z
  have hbq : b ≤ √Z := Real.le_sqrt_of_sq_le (hbo.trans h6)
  generalize √Z = q at *
  have hy : 0 < l * Z := by positivity
  have hD0 : 0 ≤ K₀ * ((l * Z) ^ 2 + l * Z * p) := by positivity
  have hyp : l * Z + p ≤ 1 := by nlinarith
  have hD1 : K₀ * ((l * Z) ^ 2 + l * Z * p) ≤ 1 := by
    have : K₀ * ((l * Z) ^ 2 + l * Z * p) = K₀ * (l * Z + p) * (l * Z) := by ring
    rw [this]
    have h8 : K₀ * (l * Z + p) ≤ 1 := (mul_le_mul_of_nonneg_right hC₀ (by linarith)).trans ha
    calc _ ≤ 1 * 1 := mul_le_mul h8 (by linarith) hy.le (by norm_num)
      _ = 1 := by norm_num
  generalize K₀ * ((l * Z) ^ 2 + l * Z * p) = D at *
  have hCy : Cg ^ 2 * (l * Z) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hCg hy.le
    have := mul_le_mul_of_nonneg_left (show l * Z ≤ l * Z + p by linarith) (show 0 ≤ C₀ by linarith)
    linarith
  have hS : l * (a ^ 2 / H) ≤ H / 2 := by
    have h8 : a ^ 2 / H ≤ Cg ^ 2 * Z * H := by
      rw [div_le_iff₀ h0]
      calc a ^ 2 ≤ (Cg * q * H) ^ 2 := pow_le_pow_left₀ ha0 dh 2
        _ = _ := by rw [← hq]; ring
    calc _ ≤ l * (Cg ^ 2 * Z * H) := by gcongr
      _ = Cg ^ 2 * (l * Z) * H := by ring
      _ ≤ 1 / 2 * H := by gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ l * (a ^ 2 / H) := by positivity
  have hΘ0 : 0 < Θ := by linarith
  have hlb : l * (b ^ 2 * W) ≤ W := by
    have h8 : l * b ^ 2 ≤ 1 := by
      calc _ ≤ l * Z := by gcongr; linarith
        _ ≤ 1 := by linarith
    calc _ = l * b ^ 2 * W := by ring
      _ ≤ 1 * W := by gcongr
      _ = W := one_mul W
  have c1' := mul_le_mul_of_nonneg_left c1 hLa.le
  have c2' := mul_le_mul_of_nonneg_left c2 hLa.le
  have hl2 : l * (((Cg * q) ^ 2 + 2 * (Cg * q) * b) * W) ≤ 3 * Cg ^ 2 * W := by
    have h8 : (Cg * q) ^ 2 + 2 * (Cg * q) * b ≤ 3 * Cg ^ 2 * Z := by
      have h9 : 2 * (Cg * q) * b ≤ 2 * (Cg * q) * (Cg * q) := by gcongr; nlinarith
      rw [← hq]; linarith
    calc _ ≤ l * ((3 * Cg ^ 2 * Z) * W) := by gcongr
      _ = 3 * Cg ^ 2 * W * (l * Z) := by ring
      _ ≤ 3 * Cg ^ 2 * W * 1 := by gcongr; linarith
      _ = _ := mul_one _
  have d1 : 0 ≤ D * H := by positivity
  have d2 : D * H ≤ H := mul_le_of_le_one_left h0.le hD1
  have d3 : 0 ≤ D * W := by positivity
  have d4 : D * W ≤ W := mul_le_of_le_one_left w0 hD1
  rw [mul_sub] at c2'
  rw [mul_add] at c1'
  have e1 : -(Θ * l) * (a ^ 2 / H) = -(Θ * (l * (a ^ 2 / H))) := by ring
  have e2 : -(Θ * l) * (c ^ 2 / (H + W)) = -(Θ * (l * (c ^ 2 / (H + W)))) := by ring
  rw [e1, e2]
  clear e1 e2 c1 c2 dh dw t1 t2 hs ed
  generalize l * (a ^ 2 / H) = A at *
  generalize l * (c ^ 2 / (H + W)) = B at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (show H / 2 ≤ H + D * H - A by linarith) hΘ0.le
    linarith
  · have := mul_le_mul_of_nonneg_left (show H + D * H - A ≤ 2 * H by linarith) hΘ0.le
    linarith
  · have := mul_le_mul_of_nonneg_left (show H + D * H - A ≤ (H + W) + (D * H + D * W) - B by linarith) hΘ0.le
    linarith
  · have := mul_le_mul_of_nonneg_left (show (H + W) + (D * H + D * W) - B ≤ H + D * H - A + (2 + 3 * Cg ^ 2) * W by linarith) hΘ0.le
    linarith

end UniverseBirth.Fu
