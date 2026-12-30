/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthAct

/-!
# The clocks of the barrier without a list

`el = ℓ²`, `La` is `ℓ²` smoothed over the past volumes, `Ja` is a second smoothing, and `si = ∫ La dv`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

namespace Mon

variable (U : Mon d ξ)

/-- `f` smoothed over the past volumes at the rate `a`. -/
noncomputable def conv (a c₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(a * U.v t)) * (c₀ + ∫ s in U.η₁..t, Real.exp (a * U.v s) * f s * U.g s)

/-- `ℓ²` -/
noncomputable def el (t : ℝ) : ℝ := (U.g t)⁻¹ ^ 2
noncomputable def La : ℝ → ℝ := U.conv 1 (Real.exp (1 * U.v U.η₁) * U.el U.η₁) U.el
noncomputable def Ja : ℝ → ℝ := U.conv (1 / 2) 0 U.La
noncomputable def si (t : ℝ) : ℝ := ∫ s in U.η₁..t, U.La s * U.g s

lemma cont_el : Continuous U.el := (U.cont_g.inv₀ fun t => (U.g_pos t).ne').pow 2

lemma el_pos (t : ℝ) : 0 < U.el t := pow_pos (inv_pos.2 (U.g_pos t)) 2

lemma el_le (t : ℝ) : U.el t ≤ U.g₀⁻¹ ^ 2 :=
  pow_le_pow_left₀ (inv_pos.2 (U.g_pos t)).le (inv_anti₀ U.g₀_pos (U.g_ge t)) 2

variable {U} {a c₀ : ℝ} {f : ℝ → ℝ}

lemma cont_int (hf : Continuous f) : Continuous fun s => Real.exp (a * U.v s) * f s * U.g s :=
  ((Real.continuous_exp.comp (continuous_const.mul U.v_continuous)).mul hf).mul U.cont_g

lemma deriv_int (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun t => c₀ + ∫ s in U.η₁..t, Real.exp (a * U.v s) * f s * U.g s) (Real.exp (a * U.v t) * f t * U.g t) t :=
  ((cont_int hf).integral_hasStrictDerivAt _ _).hasDerivAt.const_add c₀

lemma deriv_conv (hf : Continuous f) (t : ℝ) :
    HasDerivAt (U.conv a c₀ f) (U.g t * (f t - a * U.conv a c₀ f t)) t := by
  have h2 := ((U.deriv_v t).const_mul a).fun_neg.exp.mul (deriv_int (U := U) (c₀ := c₀) (a := a) hf t)
  refine h2.congr_deriv ?_
  have e : Real.exp (-(a * U.v t)) * Real.exp (a * U.v t) = 1 := by rw [← Real.exp_add]; simp
  rw [conv]
  linear_combination (f t * U.g t) * e

lemma cont_conv (hf : Continuous f) : Continuous (U.conv a c₀ f) :=
  continuous_iff_continuousAt.2 fun t => (deriv_conv hf t).continuousAt

lemma conv_nonneg (h0 : 0 ≤ c₀) (hf : ∀ t, U.η₁ ≤ t → 0 ≤ f t) {t : ℝ} (ht : U.η₁ ≤ t) : 0 ≤ U.conv a c₀ f t :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg h0 (intervalIntegral.integral_nonneg ht fun s hs =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (hf s hs.1)) (U.g_pos s).le))

lemma conv_le (ha : 0 < a) {B : ℝ} (hf : Continuous f) (h0 : c₀ ≤ Real.exp (a * U.v U.η₁) * (B / a))
    (hB : ∀ t, U.η₁ ≤ t → f t ≤ B) {t : ℝ} (ht : U.η₁ ≤ t) : U.conv a c₀ f t ≤ B / a := by
  have hd : ∀ t, HasDerivAt (fun t => c₀ + (∫ s in U.η₁..t, Real.exp (a * U.v s) * f s * U.g s) -
      Real.exp (a * U.v t) * (B / a)) (Real.exp (a * U.v t) * f t * U.g t - Real.exp (a * U.v t) * (a * U.g t) * (B / a)) t :=
    fun t => (deriv_int hf t).sub (((U.deriv_v t).const_mul a).exp.mul_const _)
  have h := antitoneOn_of_deriv_nonpos (convex_Ici U.η₁) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      have e : Real.exp (a * U.v t) * (a * U.g t) * (B / a) = Real.exp (a * U.v t) * B * U.g t := by field_simp
      rw [e, sub_nonpos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB t ht.le) (Real.exp_pos _).le) (U.g_pos t).le)
    self_mem_Ici ht ht
  simp only [intervalIntegral.integral_same, add_zero] at h
  rw [conv, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

variable (U)

lemma cont_La : Continuous U.La := cont_conv U.cont_el

lemma deriv_La (t : ℝ) : HasDerivAt U.La (U.g t * (U.el t - U.La t)) t := by
  have := deriv_conv (U := U) (a := 1) (c₀ := Real.exp (1 * U.v U.η₁) * U.el U.η₁) U.cont_el t
  refine this.congr_deriv ?_
  rw [La]; ring

lemma deriv_Ja (t : ℝ) : HasDerivAt U.Ja (U.g t * (U.La t - U.Ja t / 2)) t := by
  refine (deriv_conv (U := U) (a := 1 / 2) (c₀ := 0) U.cont_La t).congr_deriv ?_
  rw [Ja]; ring

lemma deriv_si (t : ℝ) : HasDerivAt U.si (U.g t * U.La t) t :=
  (((U.cont_La.mul U.cont_g).integral_hasStrictDerivAt _ _).hasDerivAt).congr_deriv (mul_comm _ _)

variable {U} {t : ℝ} (ht : U.η₁ ≤ t)
include ht

lemma La_le : U.La t ≤ U.g₀⁻¹ ^ 2 := by
  have := conv_le (U := U) one_pos U.cont_el (B := U.g₀⁻¹ ^ 2) (c₀ := Real.exp (1 * U.v U.η₁) * U.el U.η₁)
    (mul_le_mul_of_nonneg_left (by rw [div_one]; exact U.el_le _) (Real.exp_pos _).le) (fun t _ => U.el_le t) ht
  rwa [div_one] at this

/-- `ℓ` cannot have been much smaller just before. -/
lemma el_le_La : U.el t ≤ 3 * U.La t := by
  obtain ⟨E, hE⟩ : ∃ E, E = U.el t * Real.exp (-(2 * U.v t)) := ⟨_, rfl⟩
  have hs : ∀ s, U.η₁ ≤ s → s ≤ t → E * Real.exp (2 * U.v s) ≤ U.el s := fun s h1 h2 => by
    have h3 := pow_le_pow_left₀ (one_div_pos.2 (U.g_pos t)).le (U.inv_g_le h1 h2) 2
    rw [mul_pow, one_div, one_div, ← Real.exp_nat_mul] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(2 * U.v t) + 2 * U.v s)).le
    have e1 : Real.exp (((2 : ℕ) : ℝ) * (U.v t - U.v s)) * Real.exp (-(2 * U.v t) + 2 * U.v s) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
    rw [hE, mul_assoc, ← Real.exp_add]
    refine h4.trans (le_of_eq ?_)
    rw [el]; linear_combination ((U.g s)⁻¹ ^ 2) * e1
  have hd : ∀ r, HasDerivAt (fun r => Real.exp (1 * U.v U.η₁) * U.el U.η₁ + (∫ s in U.η₁..r, Real.exp (1 * U.v s) * U.el s * U.g s) -
      E / 3 * Real.exp (3 * U.v r)) (Real.exp (1 * U.v r) * U.el r * U.g r - E / 3 * (Real.exp (3 * U.v r) * (3 * U.g r))) r :=
    fun r => (deriv_int U.cont_el r).sub (((U.deriv_v r).const_mul 3).exp.const_mul _)
  have e3 : ∀ r, Real.exp (3 * U.v r) = Real.exp (1 * U.v r) * Real.exp (2 * U.v r) := fun r => by
    rw [← Real.exp_add]; congr 1; ring
  have h := monotoneOn_of_deriv_nonneg (convex_Icc U.η₁ t) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun r hr => by
      rw [interior_Icc] at hr
      rw [(hd r).deriv, e3]
      have := mul_le_mul_of_nonneg_left (hs r hr.1.le hr.2.le) (mul_pos (Real.exp_pos (1 * U.v r)) (U.g_pos r)).le
      linarith) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  have h1 := mul_le_mul_of_nonneg_left (hs _ le_rfl ht) (Real.exp_pos (1 * U.v U.η₁)).le
  have hE0 : 0 ≤ E := hE ▸ mul_nonneg (U.el_pos t).le (Real.exp_pos _).le
  have h2 : 0 ≤ E * Real.exp (3 * U.v U.η₁) := by positivity
  simp only [intervalIntegral.integral_same, add_zero] at h
  rw [e3 U.η₁] at h h2
  have h3 : U.el t * Real.exp (1 * U.v t) = E * Real.exp (3 * U.v t) := by
    rw [hE, mul_assoc, ← Real.exp_add]; congr 2; ring
  have h4 : U.el t * Real.exp (1 * U.v t) ≤ 3 * (Real.exp (1 * U.v U.η₁) * U.el U.η₁ +
      ∫ s in U.η₁..t, Real.exp (1 * U.v s) * U.el s * U.g s) := by rw [h3]; linarith
  rw [La, conv, Real.exp_neg, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  exact h4

lemma La_pos : 0 < U.La t := by linarith [U.el_pos t, el_le_La ht]

lemma Ja_bd : 0 ≤ U.Ja t ∧ U.Ja t ≤ 2 * U.g₀⁻¹ ^ 2 := by
  refine ⟨conv_nonneg le_rfl (fun t ht => (La_pos ht).le) ht, ?_⟩
  have := conv_le (U := U) (a := 1 / 2) (by norm_num) U.cont_La (B := U.g₀⁻¹ ^ 2) (c₀ := 0) (by positivity)
    (fun t ht => La_le ht) ht
  rw [Ja]; linarith

omit ht in
lemma si_mono {s t : ℝ} (hs : U.η₁ ≤ s) (hst : s ≤ t) : U.si s ≤ U.si t := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici U.η₁) (fun t _ => (U.deriv_si t).continuousAt.continuousWithinAt)
    (fun t _ => (U.deriv_si t).differentiableAt.differentiableWithinAt) (fun r hr => ?_) hs (hs.trans hst) hst
  rw [interior_Ici] at hr
  rw [(U.deriv_si r).deriv]; exact mul_nonneg (U.g_pos r).le (La_pos (le_of_lt hr)).le

omit ht in
lemma si_bd {s t : ℝ} (hs : U.η₁ ≤ s) (hst : s ≤ t) : U.si t - U.si s ≤ U.g₀⁻¹ ^ 2 * (U.v t - U.v s) := by
  have hd := fun t => (U.deriv_si t).sub ((U.deriv_v t).const_mul (U.g₀⁻¹ ^ 2))
  have := antitoneOn_of_deriv_nonpos (convex_Ici U.η₁) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun r hr => by
      rw [interior_Ici] at hr
      rw [(hd r).deriv]; linarith [mul_le_mul_of_nonneg_left (La_le (le_of_lt hr)) (U.g_pos r).le]) hs (hs.trans hst : U.η₁ ≤ t) hst
  simp only [Pi.sub_apply] at this
  linarith

omit ht in
/-- The clock diverges when the birth blur does. -/
lemma tendsto_si (hT : U.tail U.η₁ = ∞) : Tendsto U.si atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  by_contra hB
  have h1 : ∀ t, U.η₁ ≤ t → U.si t ≤ B := fun t ht => by
    by_contra h
    exact hB ((eventually_ge_atTop t).mono fun s hs => (not_le.1 h).le.trans (si_mono ht hs))
  have h2 : ∀ᶠ t in (atTop : Filter ℝ), ∫ s in U.η₁..t, ‖1 / U.g s‖ ≤ 3 * B := by
    filter_upwards [eventually_ge_atTop U.η₁] with t ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1 t ht) (by norm_num))
    rw [si, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht (U.cont_inv.norm.intervalIntegrable _ _)
      (((U.cont_La.mul U.cont_g).const_mul 3).intervalIntegrable _ _) fun s hs => ?_
    have h3 := mul_le_mul_of_nonneg_right (el_le_La hs.1) (U.g_pos s).le
    have h4 := U.g_pos s
    rw [Real.norm_of_nonneg (one_div_pos.2 h4).le]
    have e : U.el s * U.g s = 1 / U.g s := by rw [el]; field_simp
    linarith
  have h3 := integrableOn_Ioi_of_intervalIntegral_norm_bounded (3 * B) U.η₁
    (fun i => (U.cont_inv.integrableOn_Icc (a := U.η₁) (b := i)).mono_set Ioc_subset_Icc_self) tendsto_id h2
  have h4 := h3.lintegral_lt_top
  rw [Reg.tail, setLIntegral_congr Ioi_ae_eq_Ici.symm] at hT
  exact h4.ne hT

end Mon

end UniverseBirth
