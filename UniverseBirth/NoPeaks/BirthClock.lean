/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.Outline
public import UniverseBirth.Threshold.RegularBasics

/-!
# The factor in time of the explicit barrier

With a finite birth blur and a nondecreasing density, `ℓ → 0`. After a late time `a`, the function
`clk` satisfies `∂_v clk = s - clk / 4`, where `s = A ℓ² + v⁻²`, and `0 ≤ clk ≤ 1`. The factor is `e^{bt}`,
with `∂_v bt = - clk`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

namespace Mon

variable (U : Mon d ξ)

lemma cont_inv : Continuous fun t => 1 / U.g t := by
  simp_rw [one_div]; exact U.cont_g.inv₀ fun t => (U.g_pos t).ne'

/-- The integral of `ℓ` is at most the birth blur. -/
lemma integral_le {a t : ℝ} (ha : U.η₁ ≤ a) (hat : a ≤ t) (hT : U.tail U.η₁ < ∞) :
    ∫ s in a..t, 1 / U.g s ≤ (U.tail a).toReal := by
  have hfin : U.tail a ≠ ∞ := (lt_of_le_of_lt (lintegral_mono_set (Ici_subset_Ici.2 ha)) hT).ne
  rw [intervalIntegral.integral_of_le hat, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun s => (one_div_pos.2 (U.g_pos s)).le) U.cont_inv.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfin (lintegral_mono_set fun s hs => hs.1.le)

lemma tail_small (hT : U.tail U.η₁ < ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, U.η₁ ≤ a ∧ (U.tail a).toReal ≤ ε := by
  have hm : ∀ n : ℕ, MeasurableSet (Ici (U.η₁ + n)) := fun n => measurableSet_Ici
  have h := tendsto_measure_iInter_atTop (μ := volume.withDensity fun s => ENNReal.ofReal (1 / U.g s))
    (s := fun n : ℕ => Ici (U.η₁ + n)) (fun n => (hm n).nullMeasurableSet)
    (fun m n hmn => Ici_subset_Ici.2 (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
                                         linarith))
    ⟨0, by rw [withDensity_apply _ (hm 0)]; simpa [Reg.tail] using hT.ne⟩
  have e : ⋂ n : ℕ, Ici (U.η₁ + (n : ℝ)) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (x - U.η₁)
    have := mem_iInter.1 hx n
    rw [mem_Ici] at this; linarith
  rw [e, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨U.η₁ + n, by simp, ?_⟩
  change (volume.withDensity _) (Ici _) < _ at hn
  rw [withDensity_apply _ (hm n)] at hn
  exact ENNReal.toReal_le_of_le_ofReal hε.le hn.le

/-- The density is nondecreasing: `ℓ` cannot increase fast. -/
lemma inv_g_le {s t : ℝ} (hs : U.η₁ ≤ s) (hst : s ≤ t) : 1 / U.g t ≤ Real.exp (U.v t - U.v s) * (1 / U.g s) := by
  have h := U.mono s t hs hst
  have g1 := U.g_pos s
  have g2 := U.g_pos t
  have h1 : U.g s ≤ Real.exp (U.v t - U.v s) * U.g t := by
    rw [← Real.exp_log g1, ← Real.exp_log g2, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  rw [mul_one_div, div_le_div_iff₀ g2 g1]; linarith

/-- **`ℓ` tends to `0`.** -/
lemma ell_small (hT : U.tail U.η₁ < ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, U.η₁ ≤ a ∧ ∀ t, a ≤ t → 1 / U.g t ≤ ε := by
  obtain ⟨b, hb, hb'⟩ := U.tail_small hT (show 0 < ε ^ 2 / 9 by positivity)
  refine ⟨U.time (U.v b + 1), (hb.trans (U.le_time_iff.2 (by linarith))), fun t ht => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = U.time (U.v t - 1) := ⟨_, rfl⟩
  have hvs : U.v s = U.v t - 1 := by rw [hs, U.v_time]
  have hbs : b ≤ s := by
    have := U.v_strictMono.monotone ht
    rw [U.v_time] at this
    rw [hs, U.le_time_iff]; linarith
  have hst : s ≤ t := U.v_strictMono.le_iff_le.1 (by linarith)
  have hs1 := hb.trans hbs
  obtain ⟨l, hl⟩ : ∃ l, l = 1 / U.g t := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; exact one_div_pos.2 (U.g_pos t)
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h1 : ∀ r ∈ Icc s t, l / 3 ≤ 1 / U.g r := fun r hr => by
    have h2 := U.inv_g_le (hs1.trans hr.1) hr.2
    have h3 := U.v_strictMono.monotone hr.1
    have h4 : Real.exp (U.v t - U.v r) ≤ 3 := (Real.exp_le_exp.2 (by linarith)).trans he
    have h5 := mul_le_mul_of_nonneg_right h4 (one_div_pos.2 (U.g_pos r)).le
    rw [← hl] at h2; linarith
  have h2 : l / 3 ≤ t - s := by
    have h3 : U.v t - U.v s ≤ 3 / l * (t - s) := by
      refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc s t) U.v_continuous.continuousOn
        (fun r _ => (U.deriv_v r).differentiableAt.differentiableWithinAt) (fun r hr => ?_) s
        (left_mem_Icc.2 hst) t (right_mem_Icc.2 hst) hst
      rw [(U.deriv_v r).deriv]
      have h4 := h1 r (interior_subset hr)
      rw [le_div_iff₀ (U.g_pos r)] at h4
      rw [le_div_iff₀ hl0]; linarith
    rw [hvs, div_mul_eq_mul_div, le_div_iff₀ hl0] at h3
    linarith
  have h3 : ∫ r in s..t, l / 3 ≤ ∫ r in s..t, 1 / U.g r :=
    intervalIntegral.integral_mono_on hst (by simp) (U.cont_inv.intervalIntegrable _ _) h1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3
  have h4 := (h3.trans (U.integral_le hs1 hst hT)).trans
    ((ENNReal.toReal_mono (lt_of_le_of_lt (lintegral_mono_set (Ici_subset_Ici.2 hb)) hT).ne
      (lintegral_mono_set (Ici_subset_Ici.2 hbs))).trans hb')
  have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ l / 3 by positivity)
  rw [← hl]
  refine le_of_sq_le_sq ?_ hε.le
  nlinarith

/-- The source. -/
noncomputable def src (A t : ℝ) : ℝ := A * (1 / U.g t) ^ 2 + (U.v t ^ 2)⁻¹

/-- The logarithmic derivative of the factor. -/
noncomputable def clk (A a t : ℝ) : ℝ :=
  Real.exp (-(U.v t / 4)) * ∫ s in a..t, U.src A s * U.g s * Real.exp (U.v s / 4)

/-- The logarithm of the factor. -/
noncomputable def bt (A a t : ℝ) : ℝ :=
  4 * U.clk A a t + 4 * A * ((U.tail a).toReal - ∫ s in a..t, 1 / U.g s) + 4 / U.v t

/-- `a` is late. -/
structure Late (A a : ℝ) : Prop where
  after : U.η₁ ≤ a
  A0 : 0 ≤ A
  v2 : 4 ≤ U.v a
  small : ∀ t, a ≤ t → A * (1 / U.g t) ^ 2 ≤ 1 / 8

variable {U} {A a : ℝ}

section Late

variable (h : U.Late A a) (hT : U.tail U.η₁ < ∞)

include h

lemma Late.v_ge {t : ℝ} (ht : a ≤ t) : 4 ≤ U.v t := h.v2.trans (U.v_strictMono.monotone ht)

lemma Late.src_nonneg {t : ℝ} : 0 ≤ U.src A t := by
  have := h.A0; rw [src]; positivity

lemma Late.src_le {t : ℝ} (ht : a ≤ t) : U.src A t ≤ 1 / 4 := by
  have h1 := h.v_ge ht
  have h2 : (U.v t ^ 2)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
  rw [src]; linarith [h.small t ht]

end Late

/-- The integrand, made continuous everywhere. -/
lemma cont_src (hv : ∀ t, a ≤ t → U.v t ≠ 0) : ContinuousOn (fun s => U.src A s * U.g s * Real.exp (U.v s / 4)) (Ici a) := by
  have h1 : ContinuousOn (fun s => U.src A s) (Ici a) :=
    ((U.cont_inv.pow 2).const_mul A).continuousOn.add ((U.v_continuous.pow 2).continuousOn.inv₀ fun t ht =>
      pow_ne_zero 2 (hv t ht))
  exact (h1.mul U.cont_g.continuousOn).mul (Real.continuous_exp.comp (U.v_continuous.div_const 4)).continuousOn

section Late

variable (h : U.Late A a)
include h

lemma Late.cont : ContinuousOn (fun s => U.src A s * U.g s * Real.exp (U.v s / 4)) (Ici a) :=
  cont_src fun _ ht => (by linarith [h.v_ge ht] : (0 : ℝ) < _).ne'

lemma Late.int {t : ℝ} (ht : a ≤ t) :
    IntervalIntegrable (fun s => U.src A s * U.g s * Real.exp (U.v s / 4)) volume a t :=
  (h.cont.mono (by rw [uIcc_of_le ht]; exact fun s hs => hs.1)).intervalIntegrable

lemma Late.clk_nonneg {t : ℝ} (ht : a ≤ t) : 0 ≤ U.clk A a t :=
  mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg ht fun s _ =>
    mul_nonneg (mul_nonneg h.src_nonneg (U.g_pos s).le) (Real.exp_pos _).le)

lemma Late.clk_le {t : ℝ} (ht : a ≤ t) : U.clk A a t ≤ 1 := by
  have hc : Continuous fun s => Real.exp (U.v s / 4) * (U.g s / 4) :=
    (Real.continuous_exp.comp (U.v_continuous.div_const 4)).mul (U.cont_g.div_const 4)
  have h1 : ∫ s in a..t, U.src A s * U.g s * Real.exp (U.v s / 4) ≤ ∫ s in a..t, Real.exp (U.v s / 4) * (U.g s / 4) := by
    refine intervalIntegral.integral_mono_on ht (h.int ht) (hc.intervalIntegrable _ _) fun s hs => ?_
    have h2 := mul_le_mul_of_nonneg_right (h.src_le hs.1) (mul_pos (U.g_pos s) (Real.exp_pos (U.v s / 4))).le
    linarith
  have h2 : ∫ s in a..t, Real.exp (U.v s / 4) * (U.g s / 4) = Real.exp (U.v t / 4) - Real.exp (U.v a / 4) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => ((U.deriv_v s).div_const 4).exp)
      (hc.intervalIntegrable _ _)
  rw [h2] at h1
  rw [clk, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  linarith [Real.exp_pos (U.v a / 4)]

/-- **The equation of the factor.** -/
lemma Late.deriv_clk {t : ℝ} (ht : a < t) :
    HasDerivAt (U.clk A a) (U.g t * (U.src A t - U.clk A a t / 4)) t := by
  have hn : Ici a ∈ 𝓝 t := Ici_mem_nhds ht
  have h1 := intervalIntegral.integral_hasDerivAt_right (h.int ht.le)
    (h.cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici t |>.filter_mono (by
      rw [nhdsWithin_eq_nhds.2 hn])) (h.cont.continuousAt hn)
  have h2 := ((U.deriv_v t).div_const 4).fun_neg.exp.mul h1
  refine h2.congr_deriv ?_
  have e : Real.exp (-(U.v t / 4)) * Real.exp (U.v t / 4) = 1 := by rw [← Real.exp_add]; simp
  rw [clk]
  linear_combination (U.src A t * U.g t) * e

lemma Late.deriv_bt {t : ℝ} (ht : a < t) : HasDerivAt (U.bt A a) (-(U.g t * U.clk A a t)) t := by
  have hv : (0 : ℝ) < U.v t := by linarith [h.v_ge ht.le]
  have hg := U.g_pos t
  have h1 := intervalIntegral.integral_hasDerivAt_right (U.cont_inv.intervalIntegrable a t)
    (U.cont_inv.stronglyMeasurableAtFilter _ _) U.cont_inv.continuousAt
  have h2 := (((h.deriv_clk ht).const_mul 4).add ((h1.const_sub (U.tail a).toReal).const_mul (4 * A))).add
    (((U.deriv_v t).fun_inv hv.ne').const_mul 4)
  have e : U.bt A a = fun t => 4 * U.clk A a t + 4 * A * ((U.tail a).toReal - ∫ s in a..t, 1 / U.g s) +
      4 * (U.v t)⁻¹ := by funext t; rw [bt, div_eq_mul_inv]
  rw [e]
  refine h2.congr_deriv ?_
  rw [src]; field_simp; ring

/-- The factor is at least one and bounded. -/
lemma Late.bt_bd (hT : U.tail U.η₁ < ∞) {t : ℝ} (ht : a ≤ t) :
    0 ≤ U.bt A a t ∧ U.bt A a t ≤ 5 + 4 * A * (U.tail a).toReal := by
  have h1 := h.clk_nonneg ht
  have h2 := h.clk_le ht
  have h3 := U.integral_le h.after ht hT
  have h4 : 0 ≤ ∫ s in a..t, 1 / U.g s :=
    intervalIntegral.integral_nonneg ht fun s _ => (one_div_pos.2 (U.g_pos s)).le
  have h5 := h.v_ge ht
  have h6 : 4 / U.v t ≤ 1 := (div_le_one (by linarith)).2 h5
  have h7 : 0 ≤ 4 / U.v t := by positivity
  have h8 : 0 ≤ 4 * A := by linarith [h.A0]
  have h9 := mul_nonneg h8 (sub_nonneg.2 h3)
  have h10 := mul_le_mul_of_nonneg_left (show (U.tail a).toReal - ∫ s in a..t, 1 / U.g s ≤ (U.tail a).toReal by linarith) h8
  rw [bt]; constructor <;> linarith

end Late

/-- There are late times. -/
lemma exists_late (hT : U.tail U.η₁ < ∞) (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, U.Late A a ∧ ∀ t, a ≤ t → 1 / U.g t ≤ ε := by
  obtain ⟨e, he⟩ : ∃ e, e = min ε (min 1 (1 / (8 * (A + 1)))) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  obtain ⟨b, hb, h⟩ := U.ell_small hT he0
  refine ⟨max b (U.time 4), ⟨hb.trans (le_max_left _ _), hA, ?_, fun t ht => ?_⟩, fun t ht =>
    (h t ((le_max_left _ _).trans ht)).trans (he ▸ min_le_left _ _)⟩
  · have := U.v_strictMono.monotone (le_max_right b (U.time 4)); rwa [U.v_time] at this
  · have h1 := h t ((le_max_left _ _).trans ht)
    have h2 : e ≤ 1 := he ▸ (min_le_right _ _).trans (min_le_left _ _)
    have h3 : e ≤ 1 / (8 * (A + 1)) := he ▸ (min_le_right _ _).trans (min_le_right _ _)
    have h4 := (one_div_pos.2 (U.g_pos t)).le
    rw [le_div_iff₀ (by positivity)] at h3
    have h5 : (1 / U.g t) ^ 2 ≤ e := by
      rw [sq]; exact (mul_le_mul h1 (h1.trans h2) h4 he0.le).trans (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 hA
    linarith

/-- `ℓ` increases at most at the speed of light. -/
lemma deriv_g_ge {t g' : ℝ} (ht : U.η₁ < t) (hg : HasDerivAt U.g g' t) : -(U.g t ^ 2) ≤ g' := by
  have hgp := U.g_pos t
  have h1 : HasDerivAt (fun s => U.v s + Real.log (U.g s)) _ t := (U.deriv_v t).add (hg.log hgp.ne')
  have hm : MonotoneOn (fun s => U.v s + Real.log (U.g s)) (Ici U.η₁) := fun x hx y _ hxy => U.mono x y hx hxy
  have h2 : 0 ≤ derivWithin (fun s => U.v s + Real.log (U.g s)) (Ici U.η₁) t := hm.derivWithin_nonneg
  rw [h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ t ht.le)] at h2
  have h3 := mul_nonneg h2 hgp.le
  have e : (U.g t + g' / U.g t) * U.g t = U.g t ^ 2 + g' := by field_simp
  rw [e] at h3; linarith

end Mon

end UniverseBirth
