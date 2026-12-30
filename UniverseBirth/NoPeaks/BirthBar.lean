/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.BirthProfile
public import UniverseBirth.NoPeaks.BirthClock
public import UniverseBirth.NoPeaks.BarStep

/-!
# The explicit barrier

`W = e^{v - T} / (e^{bt} q)`, with the factor in time of `BirthClock` and the profile of `BirthProfile`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

open Mink

variable {d : ℕ} {ξ : ℝ}

/-- The computation of the divergence. The source `s` absorbs all the terms in `ℓ²`. -/
lemma birth_div_alg {M g c s κ w τ l' C₁ C₂ C₃ R : ℝ} (hM : 0 < M) (hg : 1 ≤ g) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hs : 0 ≤ s) (hκ : 0 ≤ κ) (hκ3 : κ ≤ C₃) (hz : (g⁻¹) ^ 2 * κ ≤ 1 / 16) (hw : w ≤ C₂) (hC₂ : 0 ≤ C₂)
    (hτ : τ ≤ C₁) (hC₁ : 0 ≤ C₁) (hl : l' ≤ 1) (hR : R = (1 + c) ^ 2 - (g⁻¹) ^ 2 * κ) :
    M * ((1 - (1 + c)) * g) * (1 + c) * R⁻¹ + M * (g * (s - c / 4)) * R⁻¹ -
      M * (1 + c) * (2 * (1 + c) * (g * (s - c / 4)) - 2 * g⁻¹ * l' * κ) * (R ^ 2)⁻¹ +
      g⁻¹ * M * (τ * R⁻¹ + κ * R⁻¹ + 2 * (g⁻¹) ^ 2 * w * (R ^ 2)⁻¹) ≤
    g * M * (-(s / 4) + (2 * C₁ + 7 * C₃ + 4 * C₂) * (g⁻¹) ^ 2) := by
  have hg0 : 0 < g := by linarith
  obtain ⟨l, hl0⟩ : ∃ l, l = g⁻¹ := ⟨_, rfl⟩
  have hlp : 0 < l := by rw [hl0]; positivity
  have hl1 : l ≤ 1 := by rw [hl0]; exact inv_le_one_of_one_le₀ hg
  have hgl : g * l = 1 := by rw [hl0]; field_simp
  rw [← hl0] at hz hR ⊢
  obtain ⟨z, hz0⟩ : ∃ z, z = l ^ 2 * κ := ⟨_, rfl⟩
  have hzn : 0 ≤ z := by rw [hz0]; positivity
  rw [← hz0] at hz hR
  have hC₃ : 0 ≤ C₃ := hκ.trans hκ3
  have hR1 : 15 / 16 ≤ R := by rw [hR]; nlinarith
  have hR2 : R ≤ (1 + c) ^ 2 := by rw [hR]; linarith
  have hR0 : 0 < R := by linarith
  have hRR : 7 / 8 ≤ R ^ 2 := by nlinarith
  have key : -c * (1 + c) * R - (s - c / 4) * ((1 + c) ^ 2 + z) + 2 * (1 + c) * z * l' +
      l ^ 2 * R * (τ + κ) + 2 * l ^ 2 * l ^ 2 * w ≤ R ^ 2 * (-(s / 4) + (2 * C₁ + 7 * C₃ + 4 * C₂) * l ^ 2) := by
    have t1 : -c * (1 + c) * R + c / 4 * ((1 + c) ^ 2 + z) ≤ 0 := by
      have : (1 + c) ^ 2 + z ≤ 4 * ((1 + c) * R) := by nlinarith
      nlinarith
    have t2 : R ^ 2 * (s / 4) ≤ s * (1 + c) ^ 2 := by
      have a1 : R ^ 2 ≤ (1 + c) ^ 2 * (1 + c) ^ 2 := by rw [sq R]; exact mul_le_mul hR2 hR2 hR0.le (sq_nonneg _)
      have a2 : (1 + c) ^ 2 ≤ 4 := by nlinarith
      have a3 : (1 + c) ^ 2 * (1 + c) ^ 2 ≤ (1 + c) ^ 2 * 4 := mul_le_mul_of_nonneg_left a2 (sq_nonneg _)
      have := mul_le_mul_of_nonneg_right (a1.trans a3) (show 0 ≤ s / 4 by linarith)
      linarith
    have t3 : 2 * (1 + c) * z * l' ≤ 4 * (l ^ 2 * C₃) := by
      have a1 : z ≤ l ^ 2 * C₃ := by rw [hz0]; exact mul_le_mul_of_nonneg_left hκ3 (sq_nonneg _)
      have a2 : 2 * (1 + c) * z * l' ≤ 2 * (1 + c) * z := mul_le_of_le_one_right (by positivity) hl
      nlinarith
    have t4 : l ^ 2 * R * (τ + κ) ≤ l ^ 2 * R * (C₁ + C₃) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have t5 : 2 * l ^ 2 * l ^ 2 * w ≤ 2 * (l ^ 2 * C₂) := by
      have a1 : l ^ 2 ≤ 1 := by nlinarith
      have a2 : 2 * l ^ 2 * l ^ 2 * w ≤ 2 * l ^ 2 * l ^ 2 * C₂ := mul_le_mul_of_nonneg_left hw (by positivity)
      have a3 : l ^ 2 * (l ^ 2 * C₂) ≤ 1 * (l ^ 2 * C₂) := mul_le_mul_of_nonneg_right a1 (by positivity)
      linarith
    have t6 : R ≤ 2 * R ^ 2 := by nlinarith
    have t7 := mul_le_mul_of_nonneg_left t6 (show 0 ≤ l ^ 2 * (C₁ + C₃) by positivity)
    have t8 := mul_le_mul_of_nonneg_left hRR (show 0 ≤ l ^ 2 * (5 * C₃ + 4 * C₂) by positivity)
    have t9 : 0 ≤ s * z := by positivity
    have t10 : 0 ≤ l ^ 2 * C₃ := by positivity
    have t11 : 0 ≤ l ^ 2 * C₂ := by positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_left key (show 0 ≤ g * M * (R ^ 2)⁻¹ by positivity)
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
  · have e2 : (1 + c) ^ 2 = R + z := by rw [hR]; ring
    have e3 : l * M = g * M * l ^ 2 := by linear_combination (-(l * M)) * hgl
    have e4 : R⁻¹ = R * (R ^ 2)⁻¹ := by field_simp
    have e5 : g * l * l = l := by rw [hgl, one_mul]
    rw [e3, e4]
    have e6 : M * (1 + c) * (2 * (1 + c) * (g * (s - c / 4)) - 2 * l * l' * κ) =
        g * M * (2 * (1 + c) ^ 2 * (s - c / 4) - 2 * (1 + c) * z * l') := by
      rw [hz0]; linear_combination (2 * M * (1 + c) * l * l' * κ) * hgl
    rw [e6, e2]
    ring
  · field_simp

lemma birth_div_aux (M l g c s κ l' τ w R n : ℝ) (hn : n = κ) :
    (M * ((1 - (1 + c)) * g) * (1 + c) + M * (g * (s - c / 4))) * R⁻¹ +
        M * (1 + c) * (-(g * (s - c / 4) * (1 + c) + (1 + c) * (g * (s - c / 4)) - (l' * l + l * l') * κ) / R ^ 2) +
      (M * R⁻¹ * l * τ + (l * (R⁻¹ * (M * n)) + -(l * (M * (-1 / R ^ 2 * (l * l * (2 * w))))))) =
    M * ((1 - (1 + c)) * g) * (1 + c) * R⁻¹ + M * (g * (s - c / 4)) * R⁻¹ -
      M * (1 + c) * (2 * (1 + c) * (g * (s - c / 4)) - 2 * l * l' * κ) * (R ^ 2)⁻¹ +
      l * M * (τ * R⁻¹ + κ * R⁻¹ + 2 * l ^ 2 * w * (R ^ 2)⁻¹) := by
  rw [hn, div_eq_mul_inv, div_eq_mul_inv (-1 : ℝ)]; ring

section Div

variable {U : Mon d ξ} {A a : ℝ} {K : ℝ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
  {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- The denominator of the barrier. -/
noncomputable def bM (U : Mon d ξ) (A a : ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ) (z : Mink d) : ℝ :=
  Real.exp (U.bt A a z.t) * q z.x

lemma dv_space {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d)} {z : ℝ × EuclideanSpace ℝ (Fin d)}
    (h : HasFDerivAt f (innerSL ℝ g) z.2) :
    HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => f z.2) (dv 0 g) z := by
  refine (h.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).congr_fderiv ?_
  ext w <;> simp

lemma dV_space {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {z : ℝ × EuclideanSpace ℝ (Fin d)}
    (h : HasFDerivAt f g z.2) :
    HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => f z.2) (dV 0 g) z := by
  refine (h.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).congr_fderiv ?_
  ext w <;> simp

lemma bM_deriv (h : U.Late A a) (hp : Prof K q G L) {z : Mink d} (hz : a < z.t) :
    HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => bM U A a q z)
      (dv (bM U A a q z * ((1 - (1 + U.clk A a z.t)) * U.g z.t)) (bM U A a q z • Prof.kk q G z.x)) z := by
  have h1 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => Real.exp (U.bt A a q.1)) _ (z.t, z.x) :=
    dv_time z.x (h.deriv_bt hz).exp
  have h2 : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin d) => q w.2) _ (z.t, z.x) := dv_space (hp.dq z.x)
  refine (Jet.dv_mul h1 h2).congr_fderiv ?_
  refine congrArg₂ dv ?_ ?_
  · change Real.exp (U.bt A a z.t) * -(U.g z.t * U.clk A a z.t) * q z.x + Real.exp (U.bt A a z.t) * 0 = _
    rw [bM]; ring
  · change q z.x • (0 : EuclideanSpace ℝ (Fin d)) + Real.exp (U.bt A a z.t) • G z.x = _
    rw [bM, mul_smul, hp.smul_kk, smul_zero, zero_add]

/-- **The divergence.** -/
lemma bar_div (h : U.Late A a) (hp : Prof K q G L) (hK : 1 ≤ K)
    (hA : A = 4 * (2 * (d * (K + K ^ 2)) + 7 * K ^ 2 + 4 * (K ^ 2 * (K + K ^ 2))))
    (hg : ∀ t, a ≤ t → 4 * K ≤ U.g t) {z : Mink d} (hz : a < z.t) {g' : ℝ} (hg' : HasDerivAt U.g g' z.t) :
    ∃ (α : ℝ) (G₀ a₁ : EuclideanSpace ℝ (Fin d)) (L₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
    HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => bM U A a q z * (1 + U.clk A a z.1) /
      ((1 + U.clk A a z.1) ^ 2 - (‖Prof.kk q G z.2‖ / U.g z.1) ^ 2)) (dv α G₀) z ∧
    HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (bM U A a q z /
      ((1 + U.clk A a z.1) ^ 2 - (‖Prof.kk q G z.2‖ / U.g z.1) ^ 2) / U.g z.1) • Prof.kk q G z.2) (dV a₁ L₁) z ∧
    α + tr L₁ ≤ -((U.v z.t ^ 2)⁻¹ / 4 * (U.g z.t * bM U A a q z)) := by
  have hgz := hg _ hz.le
  have hg0 := U.g_pos z.t
  obtain ⟨k, hk⟩ : ∃ k, k = Prof.kk q G z.x := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = Prof.HH q G L z.x := ⟨_, rfl⟩
  have hkK : ‖k‖ ≤ K := hk ▸ hp.kk_le _
  have hHK : ‖H‖ ≤ K + K ^ 2 := hH ▸ hp.HH_le _
  have hc0 := h.clk_nonneg hz.le
  have hc1 := h.clk_le hz.le
  have hsmall : (U.g z.t)⁻¹ ^ 2 * ‖k‖ ^ 2 ≤ 1 / 16 := by
    have h1 : (U.g z.t)⁻¹ * ‖k‖ ≤ 1 / 4 := by rw [inv_mul_le_iff₀ hg0]; linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow] at h2; linarith
  obtain ⟨R, hR⟩ : ∃ R, R = (1 + U.clk A a z.t) ^ 2 - (U.g z.t)⁻¹ ^ 2 * ‖k‖ ^ 2 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; nlinarith
  -- the derivatives
  have dP : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin d) => 1 + U.clk A a w.1) _ (z.t, z.x) :=
    dv_time z.x ((h.deriv_clk hz).const_add 1)
  have dl : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin d) => (U.g w.1)⁻¹) _ (z.t, z.x) :=
    dv_time z.x (hg'.fun_inv hg0.ne')
  have dk : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin d) => Prof.kk q G w.2) _ (z.t, z.x) := dV_space (hp.dkk z.x)
  have dM : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => bM U A a q z) _ (z.t, z.x) := bM_deriv h hp hz
  have dR := dv_sub (Jet.dv_mul dP dP) (Jet.dv_mul (Jet.dv_mul dl dl) (dv_norm_sq dk))
  have eR : (1 + U.clk A a z.t) * (1 + U.clk A a z.t) - (U.g z.t)⁻¹ * (U.g z.t)⁻¹ * ‖Prof.kk q G z.x‖ ^ 2 = R := by
    rw [hR, hk]; ring
  have dRi := dv_inv dR (by
    change (1 + U.clk A a z.t) * (1 + U.clk A a z.t) - (U.g z.t)⁻¹ * (U.g z.t)⁻¹ * ‖Prof.kk q G z.x‖ ^ 2 ≠ 0
    rw [eR]; exact hR0.ne')
  have dF := Jet.dv_mul (Jet.dv_mul dM dP) dRi
  have dV' := dV_smul (Jet.dv_mul (Jet.dv_mul dM dRi) dl) dk
  have e1 : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => bM U A a q z * (1 + U.clk A a z.1) /
      ((1 + U.clk A a z.1) ^ 2 - (‖Prof.kk q G z.2‖ / U.g z.1) ^ 2)) = fun z => bM U A a q z * (1 + U.clk A a z.1) *
      ((1 + U.clk A a z.1) * (1 + U.clk A a z.1) - (U.g z.1)⁻¹ * (U.g z.1)⁻¹ * ‖Prof.kk q G z.2‖ ^ 2)⁻¹ := by
    funext z; rw [div_eq_mul_inv]; congr 2; rw [div_eq_mul_inv]; ring
  have e2 : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (bM U A a q z /
      ((1 + U.clk A a z.1) ^ 2 - (‖Prof.kk q G z.2‖ / U.g z.1) ^ 2) / U.g z.1) • Prof.kk q G z.2) =
      fun z => (bM U A a q z * ((1 + U.clk A a z.1) * (1 + U.clk A a z.1) -
        (U.g z.1)⁻¹ * (U.g z.1)⁻¹ * ‖Prof.kk q G z.2‖ ^ 2)⁻¹ * (U.g z.1)⁻¹) • Prof.kk q G z.2 := by
    funext z; congr 1; rw [div_eq_mul_inv, div_eq_mul_inv]; congr 3; rw [div_eq_mul_inv]; ring
  rw [e1, e2]
  refine ⟨_, _, _, _, dF, dV', ?_⟩
  rw [tr_add, tr_smul, tr_smulRight]
  have hKK : 0 ≤ K + K ^ 2 := by positivity
  have hw : ⟪H.adjoint k, k⟫ ≤ K ^ 2 * (K + K ^ 2) := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    refine (real_inner_le_norm _ _).trans ?_
    have h2 := (H.le_opNorm k).trans (mul_le_mul hHK hkK (norm_nonneg _) hKK)
    calc _ ≤ K * ((K + K ^ 2) * K) := mul_le_mul hkK h2 (norm_nonneg _) (by linarith)
      _ = _ := by ring
  have hτ : tr H ≤ d * (K + K ^ 2) :=
    ((le_abs_self _).trans (abs_tr_le H)).trans (mul_le_mul_of_nonneg_left hHK (Nat.cast_nonneg d))
  have hl' : -g' / U.g z.t ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [U.deriv_g_ge (h.after.trans_lt hz) hg']
  have hM : 0 < bM U A a q z := mul_pos (Real.exp_pos _) (hp.pos _)
  have key := birth_div_alg hM (by linarith) hc0 hc1 (h.src_nonneg (t := z.t)) (sq_nonneg ‖k‖)
    (pow_le_pow_left₀ (norm_nonneg _) hkK 2) hsmall hw (by positivity) hτ (by positivity) hl' hR
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · change _ * (_ * _ - _ * _ * ‖Prof.kk q G z.x‖ ^ 2)⁻¹ + _ + (_ * tr (Prof.HH q G L z.x) + ⟪_, Prof.kk q G z.x⟫) = _
    simp only [smul_zero, add_zero, zero_add, inner_zero_right, mul_zero, inner_add_left, real_inner_smul_left,
      inner_sub_left, zero_sub, inner_neg_left, smul_neg, smul_add, sub_zero, inner_zero_left]
    rw [← eR]
    subst hk hH
    exact birth_div_aux (bM U A a q z) (U.g z.t)⁻¹ (U.g z.t) (U.clk A a z.t) (U.src A z.t)
      (‖Prof.kk q G z.x‖ ^ 2) (-g' / U.g z.t ^ 2) (tr (Prof.HH q G L z.x)) _ _ _ (real_inner_self_eq_norm_sq _)
  · have e3 : U.src A z.t = A * (U.g z.t)⁻¹ ^ 2 + (U.v z.t ^ 2)⁻¹ := by rw [Mon.src, one_div]
    rw [e3, hA]; ring

/-! ### The barrier -/

/-- The parameters are such that the function above is a barrier. -/
structure BCond (U : Mon d ξ) (A a K : ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (T c lam ρ : ℝ) : Prop where
  late : U.Late A a
  blur : U.tail U.η₁ < ∞
  prof : Prof K q G L
  K1 : 1 ≤ K
  hA : A = 4 * (2 * (d * (K + K ^ 2)) + 7 * K ^ 2 + 4 * (K ^ 2 * (K + K ^ 2)))
  hg : ∀ t, a ≤ t → 4 * K ≤ U.g t
  big : BigLam U T c lam ρ
  start : a ≤ U.start T lam
  low : ∀ z ∈ U.slab T c lam ρ, Real.exp (-(lam / 16)) ≤ q z.x
  K2 : K + K ^ 2 ≤ Real.exp (lam / 8)
  wall : ∀ x : EuclideanSpace ℝ (Fin d), ρ - 2 ≤ ‖x‖ → Real.exp (2 * lam - 2) ≤ q x
  last : ∀ t, a ≤ t → U.v t ≤ T + c + 1 → Real.exp (-(lam / 4)) ≤ (U.v t ^ 2)⁻¹ / 4

variable {T c lam ρ : ℝ}

lemma BCond.lt (h : BCond U A a K q G L T c lam ρ) {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : a < z.t :=
  h.start.trans_lt hz.1.1

lemma BCond.le_bM (h : BCond U A a K q G L T c lam ρ) {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : q z.x ≤ bM U A a q z :=
  le_mul_of_one_le_left (h.prof.pos _).le (Real.one_le_exp (h.late.bt_bd h.blur (h.lt hz).le).1)

lemma BCond.clk_lip (h : BCond U A a K q G L T c lam ρ) {z w : Mink d} (hz : z ∈ U.slab T c lam ρ)
    (hw : w ∈ U.slab T c lam ρ) : |U.clk A a z.t - U.clk A a w.t| ≤ Real.exp (lam / 16) * ‖z - w‖ := by
  have hm : ∀ {z : Mink d}, z ∈ U.slab T c lam ρ → z.t ∈ Ioo (U.start T lam) (U.time (T + c + 1)) := fun hz =>
    ⟨hz.1.1, U.v_strictMono.lt_iff_lt.1 (by rw [U.v_time]; exact hz.2)⟩
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := U.clk A a) (C := Real.exp (lam / 16))
    (s := Ioo (U.start T lam) (U.time (T + c + 1))) (x := w.t) (y := z.t)
    (fun t ht => (h.late.deriv_clk (h.start.trans_lt ht.1)).hasDerivWithinAt) (fun t ht => ?_) (convex_Ioo _ _) (hm hw) (hm hz)
  · exact key.trans (mul_le_mul_of_nonneg_left (Bar.abs_t_le z w) (Real.exp_pos _).le)
  · have ha := (h.start.trans_lt ht.1).le
    have h1 := h.late.clk_nonneg ha
    have h2 := h.late.clk_le ha
    have h3 := h.late.src_nonneg (t := t)
    have h4 := h.late.src_le ha
    have hg := U.g_pos t
    have h5 := h.big.g_up t (h.late.after.trans ha) (by
      have := (U.v_strictMono ht.2).le; rwa [U.v_time] at this)
    rw [norm_mul, Real.norm_of_nonneg hg.le, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right hg.le ?_).trans h5
    rw [abs_le]; constructor <;> linarith

/-- **The explicit barrier is a barrier.** -/
noncomputable def BCond.bar (h : BCond U A a K q G L T c lam ρ) : Bar U.toReg T c lam ρ where
  M := bM U A a q
  P := fun z => 1 + U.clk A a z.t
  k := fun z => Prof.kk q G z.x
  M_ge := fun z hz => (h.low z hz).trans (h.le_bM hz)
  M_le := by
    have hc : Continuous q := continuous_iff_continuousAt.2 fun x => (h.prof.dq x).continuousAt
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (U.rad T c lam ρ)).image hc).bddAbove
    refine ⟨Real.exp (5 + 4 * A * (U.tail a).toReal) * B, fun z hz => ?_⟩
    refine mul_le_mul (Real.exp_le_exp.2 (h.late.bt_bd h.blur (h.lt hz).le).2) (hB ⟨z.x, ?_, rfl⟩)
      (h.prof.pos _).le (Real.exp_pos _).le
    rw [mem_closedBall_zero_iff]
    exact (norm_snd_le (z : ℝ × EuclideanSpace ℝ (Fin d))).trans (slab_bdd hz)
  deriv := fun z hz => bM_deriv h.late h.prof (h.lt hz)
  P_ge := fun z hz => by linarith [h.late.clk_nonneg (h.lt hz).le]
  P_le := fun z hz => by linarith [h.late.clk_le (h.lt hz).le]
  k_le := fun z hz => by linarith [h.prof.kk_le z.x, h.hg _ (h.lt hz).le]
  lipP := fun z hz w hw => by
    rw [add_sub_add_left_eq_sub]
    refine (h.clk_lip hz hw).trans (mul_le_mul (Real.exp_le_exp.2 (by linarith [h.big.lam_ge]))
      (le_add_of_nonneg_right (abs_nonneg _)) (norm_nonneg _) (Real.exp_pos _).le)
  lipk := fun z hz w hw => (h.prof.kk_lip _ _).trans (mul_le_mul h.K2
    ((Bar.norm_x_le z w).trans (le_add_of_nonneg_right (abs_nonneg _))) (norm_nonneg _) (Real.exp_pos _).le)
  side := fun z hz hx => by
    have h1 := (h.wall _ hx).trans (h.le_bM hz)
    have h2 : U.v z.t < T + c + 1 := hz.2
    have h3 := h.big.lam_ge
    have h4 := h.big.c_le
    rw [div_le_iff₀ ((Real.exp_pos _).trans_le h1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    have e : Real.exp (-lam) / 16 * Real.exp (2 * lam - 2) = Real.exp (lam - 2) / 16 := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
    have h5 : Real.exp (U.v z.t - T) * 16 ≤ Real.exp (U.v z.t - T) * Real.exp 16 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (16 : ℝ)]) (Real.exp_pos _).le
    rw [e, le_div_iff₀ (by norm_num)]
    refine h5.trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  div := by
    obtain ⟨Lg, hLg⟩ := U.lip_g (U.time (T + c + 1))
    have h1 : ∀ᵐ η : ℝ, η ∈ Icc U.η₁ (U.time (T + c + 1)) → DifferentiableWithinAt ℝ U.g (Icc U.η₁ (U.time (T + c + 1))) η :=
      hLg.ae_differentiableWithinAt_of_mem
    have h2 : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d), z.1 ∈ Icc U.η₁ (U.time (T + c + 1)) →
        DifferentiableWithinAt ℝ U.g (Icc U.η₁ (U.time (T + c + 1))) z.1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae h1
    have h3 : ∀ᵐ z : Mink d, z.t ∈ Icc U.η₁ (U.time (T + c + 1)) →
        DifferentiableWithinAt ℝ U.g (Icc U.η₁ (U.time (T + c + 1))) z.t := h2
    filter_upwards [h3] with z hz hzs
    have ha := h.lt hzs
    have a1 := h.late.after.trans_lt ha
    have a2 : z.t < U.time (T + c + 1) := U.v_strictMono.lt_iff_lt.1 (by rw [U.v_time]; exact hzs.2)
    have hd := (hz ⟨a1.le, a2.le⟩).differentiableAt (Icc_mem_nhds a1 a2)
    obtain ⟨α, G₀, a₁, L₁, k1, k2, k3⟩ := bar_div h.late h.prof h.K1 h.hA h.hg ha hd.hasDerivAt
    refine ⟨α, G₀, a₁, L₁, k1, k2, k3.trans (neg_le_neg ?_)⟩
    exact mul_le_mul_of_nonneg_right (h.last _ ha.le hzs.2.le)
      (mul_pos (U.g_pos _) (mul_pos (Real.exp_pos _) (h.prof.pos _))).le

lemma BCond.bar_W (h : BCond U A a K q G L T c lam ρ) (z : Mink d) :
    h.bar.W z = Real.exp (U.v z.t - T) / bM U A a q z := rfl

end Div

end UniverseBirth
