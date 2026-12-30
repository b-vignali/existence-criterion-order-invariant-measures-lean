/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthTerm

/-!
# The kernel and the wall

The kernel is `τ^{-1/64} e^{J / (192 τ)} / (1 + |x - x₀|² / (48 τ))`, where `τ` decreases at the speed `La` in the past
volume. The wall is `A e^{b (√(1 + |x|²) + μ τ + J)}`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The scalar inequality for the kernel: `L = ℓ² / τ`, `l = La / τ`, `j = Ja / τ`. -/
lemma ker_alg {D L l j w : ℝ} (hD : 1 ≤ D) (hL0 : 0 ≤ L) (hL : L ≤ 3 * l) (hj : 0 ≤ j) (hs : l + j ≤ 1 / 40000)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |1 / 64 * l + 1 / 192 * (l - j / 2 + j * l) - l * (1 - w)| ≤ 10 * (l + j) ∧
    |1 / 64 * (L - l + l ^ 2) + 1 / 192 * ((L - l + l ^ 2) - (l - j / 2 + j * l) / 2 + ((l - j / 2 + j * l) * l + j * (L - l + l ^ 2)))
      - ((L - l + l ^ 2) * (1 - w) + l ^ 2 * (w * (1 - w)))| ≤ 10 * (l + j) ∧
    (1 / 64 * l + 1 / 192 * (l - j / 2 + j * l) - l * (1 - w)) +
    (1 / 64 * (L - l + l ^ 2) + 1 / 192 * ((L - l + l ^ 2) - (l - j / 2 + j * l) / 2 + ((l - j / 2 + j * l) * l + j * (L - l + l ^ 2)))
      - ((L - l + l ^ 2) * (1 - w) + l ^ 2 * (w * (1 - w)))) +
    (-(1 / 24 * D * w * L) + 1 / 12 * (w * (1 - w)) * L) + 5 * (1 / 12 * (w * (1 - w)) * L) ≤ -(1 / 1536 * (l + j)) := by
  have hl : 0 ≤ l := by linarith
  have hl1 : l ≤ 1 / 40000 := by linarith
  have hj1 : j ≤ 1 / 40000 := by linarith
  have q1 : 0 ≤ 1 - w := by linarith
  have hww : 0 ≤ w * (1 - w) := mul_nonneg hw0 q1
  have hww1 : w * (1 - w) ≤ 1 := by nlinarith
  have a1 : 0 ≤ j * l := mul_nonneg hj hl
  have a2 : j * l ≤ 1 / 40000 * l := mul_le_mul_of_nonneg_right hj1 hl
  have a3 : l ^ 2 ≤ 1 / 40000 * l := by rw [sq]; exact mul_le_mul_of_nonneg_right hl1 hl
  have a4 : 0 ≤ l * (1 - w) := mul_nonneg hl q1
  have a5 : l * (1 - w) ≤ l := mul_le_of_le_one_right hl (by linarith)
  have a6 : 0 ≤ l ^ 2 * (w * (1 - w)) := by positivity
  have a7 : l ^ 2 * (w * (1 - w)) ≤ l ^ 2 := mul_le_of_le_one_right (sq_nonneg l) hww1
  have a8 : 0 ≤ L * (1 - w) := mul_nonneg hL0 q1
  have a9 : L * (1 - w) ≤ L := mul_le_of_le_one_right hL0 (by linarith)
  have b1 : 0 ≤ l ^ 2 * (1 - w) := by positivity
  have b2 : l ^ 2 * (1 - w) ≤ l ^ 2 := mul_le_of_le_one_right (sq_nonneg l) (by linarith)
  have b3 : j * L ≤ 1 / 40000 * (3 * l) := (mul_le_mul hj1 hL hL0 (by norm_num))
  have b4 : 0 ≤ j * L := mul_nonneg hj hL0
  have b5 : j * l ^ 2 ≤ 1 / 40000 * l := (mul_le_of_le_one_left (sq_nonneg l) (by linarith)).trans a3
  have b6 : 0 ≤ j * l ^ 2 := by positivity
  have b7 : 0 ≤ l ^ 2 := sq_nonneg l
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · have c1 : 0 ≤ L * w := mul_nonneg hL0 hw0
    have c2 : L * w ≤ L * w * D := le_mul_of_one_le_right c1 hD
    have c3 : L * (w * (1 - w)) ≤ L * (1 - w) := by
      rw [mul_comm w]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right q1 hw1) hL0
    linarith

section Kernel

variable (U : Mon d ξ) (K₀ : ℝ)

/-- The remaining clock. -/
noncomputable def ta (t : ℝ) : ℝ := K₀ - U.si t
noncomputable def lam₁ (t : ℝ) : ℝ := U.La t / ta U K₀ t
noncomputable def jj (t : ℝ) : ℝ := U.Ja t / ta U K₀ t
/-- `1 / (1 + |x - x₀|² / (48 τ))` -/
noncomputable def kw (x₀ : EuclideanSpace ℝ (Fin d)) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + (1 / 48 / ta U K₀ z.1) * ‖z.2 - x₀‖ ^ 2)⁻¹
/-- The logarithm of the kernel. -/
noncomputable def kn (x₀ : EuclideanSpace ℝ (Fin d)) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / 64 * Real.log (ta U K₀ z.1)) + 1 / 192 * jj U K₀ z.1 + Real.log (kw U K₀ x₀ z)
noncomputable def knv (x₀ : EuclideanSpace ℝ (Fin d)) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / 64 * lam₁ U K₀ z.1 + 1 / 192 * (lam₁ U K₀ z.1 - jj U K₀ z.1 / 2 + jj U K₀ z.1 * lam₁ U K₀ z.1) -
    lam₁ U K₀ z.1 * (1 - kw U K₀ x₀ z)

variable {U K₀} {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hτ : 0 < ta U K₀ t)
include hτ

lemma d_ta : HasDerivAt (ta U K₀) (-(U.g t * U.La t)) t := (U.deriv_si t).const_sub K₀

lemma d_lam : HasDerivAt (lam₁ U K₀) (U.g t * (U.el t / ta U K₀ t - lam₁ U K₀ t + lam₁ U K₀ t ^ 2)) t := by
  refine ((U.deriv_La t).div (d_ta hτ) hτ.ne').congr_deriv ?_
  rw [lam₁]; field_simp; ring

lemma d_jj : HasDerivAt (jj U K₀) (U.g t * (lam₁ U K₀ t - jj U K₀ t / 2 + jj U K₀ t * lam₁ U K₀ t)) t := by
  refine ((U.deriv_Ja t).div (d_ta hτ) hτ.ne').congr_deriv ?_
  rw [lam₁, jj]; field_simp; ring

lemma kw_bd : 0 < kw U K₀ x₀ (t, x) ∧ kw U K₀ x₀ (t, x) ≤ 1 ∧
    1 / 48 / ta U K₀ t * ‖x - x₀‖ ^ 2 * kw U K₀ x₀ (t, x) = 1 - kw U K₀ x₀ (t, x) := by
  have h : 0 ≤ (1 / 48 / ta U K₀ t) * ‖x - x₀‖ ^ 2 := by positivity
  rw [kw]
  refine ⟨by positivity, inv_le_one_of_one_le₀ (by linarith), ?_⟩
  field_simp; ring

lemma d_kw : HasFDerivAt (kw U K₀ x₀) (dv (U.g t * -(lam₁ U K₀ t * (kw U K₀ x₀ (t, x) * (1 - kw U K₀ x₀ (t, x)))))
    ((-(2 * (1 / 48 / ta U K₀ t) * kw U K₀ x₀ (t, x) ^ 2)) • (x - x₀))) (t, x) := by
  have h1 : HasFDerivAt (fun w : ℝ × 𝔼 => 1 / 48 / ta U K₀ w.1) _ (t, x) :=
    dv_time x ((hasDerivAt_const t (1 / 48 : ℝ)).div (d_ta hτ) hτ.ne')
  have h2 : HasFDerivAt (fun w : ℝ × 𝔼 => ‖w.2 - x₀‖ ^ 2) (dv 0 ((2 : ℝ) • (x - x₀))) (t, x) := by
    refine (((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x))).sub_const x₀).norm_sq).congr_fderiv ?_
    ext w <;> simp [inner_smul_left, inner_sub_left]
  have h0 : 0 ≤ (1 / 48 / ta U K₀ t) * ‖x - x₀‖ ^ 2 := by positivity
  have h3 := dv_inv (dv_add (dv_const 1 (t, x)) (Jet.dv_mul h1 h2)) (by simp only; positivity)
  obtain ⟨-, -, e⟩ := kw_bd (x₀ := x₀) (x := x) hτ
  refine h3.congr_fderiv (congrArg₂ dv ?_ ?_)
  · rw [← e, lam₁]; simp only [kw]; field_simp; ring
  · simp only [kw, smul_zero, zero_add, smul_smul]; congr 1; field_simp

lemma kn_jet (hd : 1 ≤ d) : J2 (U.g t) (kn U K₀ x₀) (knv U K₀ x₀)
    (1 / 64 * (U.el t / ta U K₀ t - lam₁ U K₀ t + lam₁ U K₀ t ^ 2) + 1 / 192 * ((U.el t / ta U K₀ t - lam₁ U K₀ t + lam₁ U K₀ t ^ 2) -
      (lam₁ U K₀ t - jj U K₀ t / 2 + jj U K₀ t * lam₁ U K₀ t) / 2 + ((lam₁ U K₀ t - jj U K₀ t / 2 + jj U K₀ t * lam₁ U K₀ t) * lam₁ U K₀ t +
        jj U K₀ t * (U.el t / ta U K₀ t - lam₁ U K₀ t + lam₁ U K₀ t ^ 2)))
      - ((U.el t / ta U K₀ t - lam₁ U K₀ t + lam₁ U K₀ t ^ 2) * (1 - kw U K₀ x₀ (t, x)) +
        lam₁ U K₀ t ^ 2 * (kw U K₀ x₀ (t, x) * (1 - kw U K₀ x₀ (t, x)))))
    (fun z => (-(2 * (1 / 48 / ta U K₀ z.1) * kw U K₀ x₀ z)) • (z.2 - x₀))
    ((-(2 * (1 / 48 / ta U K₀ t) * lam₁ U K₀ t * kw U K₀ x₀ (t, x) ^ 2)) • (x - x₀))
    ((-(2 * (1 / 48 / ta U K₀ t) * kw U K₀ x₀ (t, x))) • ContinuousLinearMap.id ℝ _ +
      (4 * (1 / 48 / ta U K₀ t) ^ 2 * kw U K₀ x₀ (t, x) ^ 2) • Act.pj (x - x₀)) (t, x) := by
  obtain ⟨w0, -, e⟩ := kw_bd (x₀ := x₀) (x := x) hτ
  have hw := d_kw (x₀ := x₀) (x := x) hτ
  have hl : HasFDerivAt (fun w : ℝ × 𝔼 => lam₁ U K₀ w.1) _ (t, x) := dv_time x (d_lam hτ)
  have hj : HasFDerivAt (fun w : ℝ × 𝔼 => jj U K₀ w.1) _ (t, x) := dv_time x (d_jj hτ)
  have hlg : HasFDerivAt (fun w : ℝ × 𝔼 => Real.log (ta U K₀ w.1)) _ (t, x) := dv_time x ((d_ta hτ).log hτ.ne')
  have hu : HasFDerivAt (fun w : ℝ × 𝔼 => 1 / 48 / ta U K₀ w.1) _ (t, x) :=
    dv_time x ((hasDerivAt_const t (1 / 48 : ℝ)).div (d_ta hτ) hτ.ne')
  have hy : HasFDerivAt (fun w : ℝ × 𝔼 => w.2 - x₀) (dV 0 (ContinuousLinearMap.id ℝ 𝔼)) (t, x) := by
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x))).sub_const x₀).congr_fderiv ?_
    ext w <;> simp
  constructor
  · have h1 := dv_add (dv_sub (dv_const 0 (t, x)) (Jet.dv_mul (dv_const (1 / 64) (t, x)) hlg)) (Jet.dv_mul (dv_const (1 / 192) (t, x)) hj)
    have h2 := dv_add h1 (dv_chain hw (Real.hasDerivAt_log w0.ne'))
    have e1 : (kn U K₀ x₀) = fun z => 0 - 1 / 64 * Real.log (ta U K₀ z.1) + 1 / 192 * jj U K₀ z.1 + Real.log (kw U K₀ x₀ z) := by
      funext z; rw [kn]; ring
    rw [e1]
    refine h2.congr_fderiv (congrArg₂ dv ?_ ?_)
    · simp only [knv, lam₁]; field_simp; ring
    · simp only [smul_zero, zero_add, sub_zero, smul_smul]; congr 1; field_simp
  · have hc := fun k : ℝ => dv_const (d := d) k (t, x)
    have h1 := dv_add (Jet.dv_mul (hc (1 / 64)) hl) (Jet.dv_mul (hc (1 / 192)) (dv_add (dv_sub hl (Jet.dv_mul (hc (1 / 2)) hj)) (Jet.dv_mul hj hl)))
    have h2 := dv_sub h1 (Jet.dv_mul hl (dv_sub (hc 1) hw))
    have e1 : (knv U K₀ x₀) = fun z => 1 / 64 * lam₁ U K₀ z.1 + 1 / 192 * (lam₁ U K₀ z.1 - 1 / 2 * jj U K₀ z.1 +
        jj U K₀ z.1 * lam₁ U K₀ z.1) - lam₁ U K₀ z.1 * (1 - kw U K₀ x₀ z) := by
      funext z; rw [knv]; ring
    rw [e1]
    refine h2.congr_fderiv (congrArg₂ dv (by ring) ?_)
    simp only [smul_zero, zero_add, sub_zero, zero_sub, smul_smul, add_zero, smul_neg, ← neg_smul, neg_neg]; congr 1; ring
  · have h1 := dV_smul (dv_sub (dv_const 0 (t, x)) (Jet.dv_mul (Jet.dv_mul (dv_const 2 (t, x)) hu) hw)) hy
    have e1 : (fun z : ℝ × 𝔼 => (-(2 * (1 / 48 / ta U K₀ z.1) * kw U K₀ x₀ z)) • (z.2 - x₀)) =
        fun z => (0 - 2 * (1 / 48 / ta U K₀ z.1) * kw U K₀ x₀ z) • (z.2 - x₀) := by
      funext z; rw [zero_sub]
    rw [e1]
    refine h1.congr_fderiv (congrArg₂ dV ?_ ?_)
    · simp only [smul_zero, add_zero, smul_smul]; congr 1; rw [lam₁]; field_simp; ring
    · ext w i
      simp only [Act.pj, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, smul_zero, zero_add, zero_sub, inner_neg_left, ContinuousLinearMap.id_apply]
      ring

omit hτ in
lemma norm_pj_le (y : EuclideanSpace ℝ (Fin d)) : ‖Act.pj y‖ ≤ ‖y‖ ^ 2 := by
  rw [Act.pj, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]; exact (sq _).ge

omit hτ in
lemma tr_pj (y : EuclideanSpace ℝ (Fin d)) : tr (Act.pj y) = ‖y‖ ^ 2 := by
  rw [Act.pj, tr_smulRight, real_inner_self_eq_norm_sq]

omit hτ in
lemma tr_one : tr (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) = d := by simp [tr]

set_option maxHeartbeats 800000 in
/-- **The kernel is a term.** -/
lemma kn_act (hd : 1 ≤ d) (ht : U.η₁ ≤ t) {e : ℝ} (he : 400000 * e ≤ 1) (hs : lam₁ U K₀ t + jj U K₀ t ≤ e) :
    ∃ b Q H, J2 (U.g t) (fun z => Real.exp (kn U K₀ x₀ z)) (fun z => Real.exp (kn U K₀ x₀ z) * knv U K₀ x₀ z) b
      (fun z => Real.exp (kn U K₀ x₀ z) • (-(2 * (1 / 48 / ta U K₀ z.1) * kw U K₀ x₀ z)) • (z.2 - x₀)) Q H (t, x) ∧
    Act 200 (4000 * e) (1 / 3072) (U.el t) (U.La t) (Real.exp (kn U K₀ x₀ (t, x)))
      (Real.exp (kn U K₀ x₀ (t, x)) * knv U K₀ x₀ (t, x)) b (Real.exp (kn U K₀ x₀ (t, x)) * (lam₁ U K₀ t + jj U K₀ t))
      (Real.exp (kn U K₀ x₀ (t, x)) • (-(2 * (1 / 48 / ta U K₀ t) * kw U K₀ x₀ (t, x))) • (x - x₀)) Q H := by
  have J := kn_jet (x₀ := x₀) (x := x) hτ hd
  refine ⟨_, _, _, J.exp, ?_⟩
  obtain ⟨w0, w1, ew⟩ := kw_bd (x₀ := x₀) (x := x) hτ
  have hLa := Mon.La_pos ht
  have hJa := (Mon.Ja_bd ht).1
  have hel := U.el_pos t
  have hl0 : 0 < lam₁ U K₀ t := div_pos hLa hτ
  have hj0 : 0 ≤ jj U K₀ t := div_nonneg hJa hτ.le
  have hL3 : U.el t / ta U K₀ t ≤ 3 * lam₁ U K₀ t := by
    rw [lam₁, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (Mon.el_le_La ht) hτ.le
  have hL0 : 0 ≤ U.el t / ta U K₀ t := by positivity
  obtain ⟨k1, k2, k3⟩ := ker_alg (D := d) (by exact_mod_cast hd) hL0 hL3 hj0 (by linarith) w0.le w1
  obtain ⟨w, hw⟩ : ∃ w, w = kw U K₀ x₀ (t, x) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = lam₁ U K₀ t := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / 48 / ta U K₀ t := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have um : u * U.La t = 1 / 48 * l := by rw [hu, hl, lam₁]; field_simp
  have ul : u * U.el t = 1 / 48 * (U.el t / ta U K₀ t) := by rw [hu]; field_simp
  rw [← hw] at w0 w1 ew k1 k2 k3
  rw [← hu] at ew
  have q0 : 0 ≤ 1 - w := by linarith
  have hww : w * (1 - w) ≤ 1 := by nlinarith
  have hww0 : 0 ≤ w * (1 - w) := mul_nonneg w0.le q0
  have np : ‖(-(2 * u * w)) • (x - x₀)‖ ^ 2 = 4 * u * (w * (1 - w)) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; linear_combination (4 * u * w) * ew
  have h16 := Act.exp (n := kn U K₀ x₀ (t, x)) (nv := knv U K₀ x₀ (t, x)) (C := 10) (e := e) (c := 1 / 1536)
    (l := U.el t) (m := U.La t) (θ := lam₁ U K₀ t + jj U K₀ t) (by norm_num) (by linarith) hs (by linarith) hel.le hLa.le
    (by rw [knv]; simp only [← hw]; exact k1) k2 (p := (-(2 * u * w)) • (x - x₀)) (r := (-(2 * u * lam₁ U K₀ t * w ^ 2)) • (x - x₀))
    (D := (-(2 * u * w)) • ContinuousLinearMap.id ℝ _ + (4 * u ^ 2 * w ^ 2) • Act.pj (x - x₀)) ?_ ?_ ?_ ?_ (by linarith)
  · subst hw hu
    convert h16 using 1 <;> norm_num
  · have n1 : ‖(-(2 * u * w)) • ContinuousLinearMap.id ℝ 𝔼 + (4 * u ^ 2 * w ^ 2) • Act.pj (x - x₀)‖ ≤ 6 * u := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have a1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := 𝔼)) (show 0 ≤ 2 * u * w by positivity)
      have a2 := mul_le_mul_of_nonneg_left (norm_pj_le (x - x₀)) (show 0 ≤ 4 * u ^ 2 * w ^ 2 by positivity)
      have a3 : 4 * u ^ 2 * w ^ 2 * ‖x - x₀‖ ^ 2 = 4 * u * (w * (1 - w)) := by linear_combination (4 * u * w) * ew
      nlinarith
    have := mul_le_mul_of_nonneg_left n1 hLa.le
    linarith
  · rw [np]
    have := mul_le_mul_of_nonneg_left hww (show 0 ≤ 4 * (u * U.La t) by positivity)
    linarith
  · have n1 : ‖(-(2 * u * lam₁ U K₀ t * w ^ 2)) • (x - x₀)‖ ^ 2 = 4 * u * l ^ 2 * (w ^ 2 * (w * (1 - w))) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hl]; linear_combination (4 * u * l ^ 2 * w ^ 3) * ew
    rw [n1]
    have a1 : w ^ 2 * (w * (1 - w)) ≤ 1 := mul_le_one₀ (by nlinarith) hww0 hww
    have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 4 * (u * U.La t) * l ^ 2 by positivity)
    rw [← hl] at hl0 hs ⊢
    have a3 : l ^ 2 ≤ e := by nlinarith
    have a4 := mul_le_mul_of_nonneg_left a3 hl0.le
    have a5 : 0 ≤ e * jj U K₀ t := mul_nonneg (by linarith) hj0
    have a6 : 0 ≤ l * l ^ 2 := by positivity
    refine le_trans (le_of_eq (by ring)) (a2.trans ?_)
    rw [um]; linarith
  · rw [np, tr_add, tr_smul, tr_smul, tr_pj, tr_one]
    have a3 : 4 * u ^ 2 * w ^ 2 * ‖x - x₀‖ ^ 2 = 4 * u * (w * (1 - w)) := by linear_combination (4 * u * w) * ew
    rw [a3, knv]
    simp only [← hw]
    refine le_trans (le_of_eq ?_) (k3.trans (le_of_eq ?_))
    · linear_combination (-(2 * w * d) + 24 * (w * (1 - w))) * ul
    · ring

end Kernel

/-- The logarithm of the wall. -/
noncomputable def wn (U : Mon d ξ) (K₀ a₀ b : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  a₀ + b * (√(1 + ‖z.2‖ ^ 2) + (d + 6) * ta U K₀ z.1 + U.Ja z.1)

/-- **The wall is a term.** -/
lemma wn_act {U : Mon d ξ} {K₀ a₀ b : ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (ht : U.η₁ ≤ t) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {e : ℝ} (he : 72 * (d + 6) ^ 2 * e ≤ 1) (hs : b * (U.La t + U.Ja t) ≤ e) :
    ∃ b' Q H, J2 (U.g t) (fun z => Real.exp (wn U K₀ a₀ b z))
      (fun w => Real.exp (wn U K₀ a₀ b w) * (b * (-((d + 6 : ℝ) - 1) * U.La w.1 - 1 / 2 * U.Ja w.1))) b'
      (fun w => Real.exp (wn U K₀ a₀ b w) • (b * (√(1 + ‖w.2‖ ^ 2))⁻¹) • w.2) Q H (t, x) ∧
    Act (18 * (d + 6) ^ 2) (108 * (d + 6) ^ 3 * e) (1 / 8) (U.el t) (U.La t) (Real.exp (wn U K₀ a₀ b (t, x)))
      (Real.exp (wn U K₀ a₀ b (t, x)) * (b * (-((d + 6 : ℝ) - 1) * U.La t - 1 / 2 * U.Ja t))) b'
      (Real.exp (wn U K₀ a₀ b (t, x)) * (b * (U.La t + U.Ja t)))
      (Real.exp (wn U K₀ a₀ b (t, x)) • (b * (√(1 + ‖x‖ ^ 2))⁻¹) • x) Q H := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = d + 6 := ⟨_, rfl⟩
  have hμ6 : 6 ≤ μ := by rw [hμ]; linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = √(1 + ‖x‖ ^ 2) := ⟨_, rfl⟩
  have hE2 : E ^ 2 = 1 + ‖x‖ ^ 2 := by rw [hE]; exact Real.sq_sqrt (by positivity)
  have hE0 : 0 < E := by rw [hE]; positivity
  have hE1 : 1 ≤ E := by nlinarith [sq_nonneg ‖x‖]
  have hc := fun k : ℝ => dv_const (d := d) k (t, x)
  have dE : HasFDerivAt (fun w : ℝ × 𝔼 => √(1 + ‖w.2‖ ^ 2)) (dv 0 (E⁻¹ • x)) (t, x) := by
    have h2 : HasFDerivAt (fun w : ℝ × 𝔼 => 1 + ‖w.2‖ ^ 2) (dv 0 ((2 : ℝ) • x)) (t, x) := by
      refine (((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x))).norm_sq).const_add 1).congr_fderiv ?_
      ext w <;> simp [inner_smul_left]
    refine (dv_chain h2 (Real.hasDerivAt_sqrt (by positivity))).congr_fderiv (congrArg₂ dv (by ring) ?_)
    rw [smul_smul]; simp only [← hE]; congr 1; field_simp
  have dT : HasFDerivAt (fun w : ℝ × 𝔼 => ta U K₀ w.1) _ (t, x) := dv_time x ((U.deriv_si t).const_sub K₀)
  have dJ : HasFDerivAt (fun w : ℝ × 𝔼 => U.Ja w.1) _ (t, x) := dv_time x (U.deriv_Ja t)
  have dL : HasFDerivAt (fun w : ℝ × 𝔼 => U.La w.1) _ (t, x) := dv_time x (U.deriv_La t)
  have hy : HasFDerivAt (fun w : ℝ × 𝔼 => w.2) (dV 0 (ContinuousLinearMap.id ℝ 𝔼)) (t, x) := by
    refine (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x))).congr_fderiv ?_
    ext w <;> simp
  have J : J2 (U.g t) (wn U K₀ a₀ b) (fun w => b * (-(μ - 1) * U.La w.1 - 1 / 2 * U.Ja w.1))
      (b * (-(μ - 1) * (U.el t - U.La t) - 1 / 2 * (U.La t - U.Ja t / 2))) (fun w => (b * (√(1 + ‖w.2‖ ^ 2))⁻¹) • w.2) 0
      ((b * E⁻¹) • ContinuousLinearMap.id ℝ _ + (-(b * (E⁻¹) ^ 3)) • Act.pj x) (t, x) := by
    constructor
    · refine (dv_add (hc a₀) (Jet.dv_mul (hc b) (dv_add (dv_add dE (Jet.dv_mul (hc (d + 6)) dT)) dJ))).congr_fderiv
        (congrArg₂ dv (by rw [hμ]; ring) ?_)
      simp only [smul_zero, zero_add, add_zero, smul_smul, hE]
    · exact (Jet.dv_mul (hc b) (dv_sub (Jet.dv_mul (hc (-(μ - 1))) dL) (Jet.dv_mul (hc (1 / 2)) dJ))).congr_fderiv
        (congrArg₂ dv (by ring) (by simp))
    · refine (dV_smul (Jet.dv_mul (hc b) (dv_inv dE (by simp only [← hE]; exact hE0.ne'))) hy).congr_fderiv
        (congrArg₂ dV (by simp) ?_)
      simp only [← hE]
      ext w i
      simp only [Act.pj, add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, smul_zero, zero_add]
      field_simp
  refine ⟨_, _, _, by rw [hμ] at J; exact J.exp, ?_⟩
  have hLa := Mon.La_pos ht
  have hJa := (Mon.Ja_bd ht).1
  have hel := U.el_pos t
  have hL3 := Mon.el_le_La ht
  have hEi : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hE1
  have hEi0 : 0 < E⁻¹ := inv_pos.2 hE0
  have hEx : E⁻¹ ^ 2 * ‖x‖ ^ 2 ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), hE2]; linarith
  have b1 : 0 ≤ b * U.La t := by positivity
  have b2 : 0 ≤ b * U.Ja t := by positivity
  have b3 : 0 ≤ b * U.el t := by positivity
  have b4 : b * U.el t ≤ 3 * (b * U.La t) := by linarith [mul_le_mul_of_nonneg_left hL3 hb0]
  have b5 : b * U.La t ≤ μ * (b * U.La t) := le_mul_of_one_le_left b1 (by linarith)
  have b6 : b * U.Ja t ≤ μ * (b * U.Ja t) := le_mul_of_one_le_left b2 (by linarith)
  have b7 : 0 ≤ (μ - 1) * (b * U.el t) := mul_nonneg (by linarith) b3
  have b8 := mul_le_mul_of_nonneg_left b4 (show 0 ≤ μ - 1 by linarith)
  have b9 : 0 ≤ (μ - 1) * (b * U.La t) := mul_nonneg (by linarith) b1
  have hθ : 0 ≤ b * (U.La t + U.Ja t) := by linarith
  have he0 := hθ.trans hs
  have hbb : b ^ 2 ≤ b := by nlinarith
  have np : ‖(b * E⁻¹) • x‖ ^ 2 ≤ b := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, mul_assoc]
    exact (mul_le_of_le_one_right (sq_nonneg b) hEx).trans hbb
  rw [← hμ] at he
  have h16 := Act.exp (n := wn U K₀ a₀ b (t, x)) (nv := b * (-(μ - 1) * U.La t - 1 / 2 * U.Ja t))
    (nvv := b * (-(μ - 1) * (U.el t - U.La t) - 1 / 2 * (U.La t - U.Ja t / 2))) (C := 3 * μ) (e := e) (c := 1 / 4)
    (l := U.el t) (m := U.La t) (θ := b * (U.La t + U.Ja t)) (by linarith) hθ hs (by nlinarith) hel.le hLa.le
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    (p := (b * E⁻¹) • x) (r := 0) (D := (b * E⁻¹) • ContinuousLinearMap.id ℝ _ + (-(b * (E⁻¹) ^ 3)) • Act.pj x)
    ?_ ?_ (by simp; positivity) ?_ (by linarith)
  · subst hE hμ
    refine h16.mono (le_of_eq (by ring)) (le_of_eq (by ring)) (by norm_num)
  · have n1 : ‖(b * E⁻¹) • ContinuousLinearMap.id ℝ 𝔼 + (-(b * (E⁻¹) ^ 3)) • Act.pj x‖ ≤ 2 * b := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have a1 := mul_le_mul (mul_le_of_le_one_right hb0 hEi) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := 𝔼)) (norm_nonneg _) hb0
      have a2 := mul_le_mul_of_nonneg_left (norm_pj_le x) (show 0 ≤ b * E⁻¹ ^ 3 by positivity)
      have a3 := mul_le_mul_of_nonneg_left (mul_le_one₀ hEi (by positivity) hEx) hb0
      linarith
    have := mul_le_mul_of_nonneg_left n1 hLa.le
    linarith
  · have := mul_le_mul_of_nonneg_left np hLa.le
    linarith
  · have a1 : tr ((b * E⁻¹) • ContinuousLinearMap.id ℝ 𝔼 + (-(b * (E⁻¹) ^ 3)) • Act.pj x) ≤ b * d := by
      rw [tr_add, tr_smul, tr_smul, tr_pj, tr_one]
      have a2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb0 hEi) (Nat.cast_nonneg (α := ℝ) d)
      have a3 : 0 ≤ b * E⁻¹ ^ 3 * ‖x‖ ^ 2 := by positivity
      linarith
    have a2 := mul_le_mul_of_nonneg_left a1 hel.le
    have a3 := mul_le_mul_of_nonneg_left np hel.le
    rw [show (d : ℝ) = μ - 6 by rw [hμ]; ring] at a2
    linarith

end UniverseBirth
