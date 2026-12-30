/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.BirthBar

/-!
# Pointwise inequalities for a barrier made of several terms

`M` is the denominator of the barrier, `a = ∂_v M`, `b = ∂_v² M`, `G = ∇M`, `Q = ∇ ∂_v M`, `H = D² M`, all at
one point, `l = ℓ²` and `m` a smoothed value of `ℓ²`. The number `s` measures how far the term is from a constant.
These conditions are kept by sums and by bounded concave functions, and they give the sign of the divergence.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The conditions at a point. -/
structure Act (C e c l m : ℝ) (M a b s : ℝ) (G Q : EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : Prop where
  pos : 0 < M
  s0 : 0 ≤ s
  sM : s ≤ e * M
  ha : |a| ≤ C * s
  hb : |b| ≤ C * s
  hH : m * ‖H‖ ≤ C * s
  hG : m * ‖G‖ ^ 2 ≤ C * s * M
  hQ : m * ‖Q‖ ^ 2 ≤ e * s * M
  hS : a + b + l * tr H + 4 * (l * (‖G‖ ^ 2 / M)) ≤ -(c * s)

namespace Act

lemma nsm {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {k : ℝ} (hk : 0 ≤ k) (x : F) : ‖k • x‖ = k * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg hk]

lemma nsL {k : ℝ} (hk : 0 ≤ k) (x : 𝔼 →L[ℝ] 𝔼) : ‖k • x‖ = k * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg hk]

variable {C e c l m M a b s M' a' b' s' : ℝ} {G Q G' Q' : EuclideanSpace ℝ (Fin d)}
  {H H' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

lemma const (hM : 0 < M) (he : 0 ≤ e) : Act (d := d) C e c l m M 0 0 0 0 0 0 := by
  have : tr (0 : 𝔼 →L[ℝ] 𝔼) = 0 := by simp [tr]
  constructor <;> simp [hM, this]
  positivity

lemma mono {C' e' c' : ℝ} (hC : C ≤ C') (he : e ≤ e') (hc : c' ≤ c) (h : Act C e c l m M a b s G Q H) :
    Act C' e' c' l m M a b s G Q H := by
  have h1 := mul_le_mul_of_nonneg_right hC h.s0
  have h2 := mul_le_mul_of_nonneg_right he h.s0
  exact ⟨h.pos, h.s0, h.sM.trans (mul_le_mul_of_nonneg_right he h.pos.le), h.ha.trans h1, h.hb.trans h1, h.hH.trans h1,
    h.hG.trans (mul_le_mul_of_nonneg_right h1 h.pos.le), h.hQ.trans (mul_le_mul_of_nonneg_right h2 h.pos.le),
    h.hS.trans (neg_le_neg (mul_le_mul_of_nonneg_right hc h.s0))⟩

lemma sq_div_add {x y p q : ℝ} (hp : 0 < p) (hq : 0 < q) : (x + y) ^ 2 / (p + q) ≤ x ^ 2 / p + y ^ 2 / q := by
  rw [div_add_div _ _ hp.ne' hq.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hp.le (mul_nonneg hq.le (sq_nonneg (x * q - y * p))), sq_nonneg (x * q - y * p),
    mul_pos hp hq]

lemma cs {E : Type*} [SeminormedAddCommGroup E] {x y : E} {m p q p' q' : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : 0 ≤ p') (hq' : 0 ≤ q') (h : m * ‖x‖ ^ 2 ≤ p * q) (h' : m * ‖y‖ ^ 2 ≤ p' * q') :
    m * ‖x + y‖ ^ 2 ≤ (p + p') * (q + q') := by
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h2 := mul_le_mul_of_nonneg_left h1 hm
  have h3 : 2 * (m * (‖x‖ * ‖y‖)) ≤ p * q' + p' * q := by
    have k : (2 * (m * (‖x‖ * ‖y‖))) ^ 2 ≤ (p * q' + p' * q) ^ 2 := by
      have k1 := mul_le_mul h h' (by positivity) (by positivity)
      nlinarith [sq_nonneg (p * q' - p' * q)]
    exact abs_le_of_sq_le_sq' k (by positivity) |>.2
  nlinarith

lemma add (hC : 0 ≤ C) (he : 0 ≤ e) (hl : 0 ≤ l) (hm : 0 ≤ m) (h : Act C e c l m M a b s G Q H)
    (h' : Act C e c l m M' a' b' s' G' Q' H') :
    Act C e c l m (M + M') (a + a') (b + b') (s + s') (G + G') (Q + Q') (H + H') := by
  have hM := h.pos
  have hM' := h'.pos
  have hs := h.s0
  have hs' := h'.s0
  refine ⟨by linarith, by linarith, by linarith [h.sM, h'.sM], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [abs_add_le a a', h.ha, h'.ha]
  · linarith [abs_add_le b b', h.hb, h'.hb]
  · have := mul_le_mul_of_nonneg_left (norm_add_le H H') hm
    linarith [h.hH, h'.hH]
  · rw [mul_add C]; exact cs hm (by positivity) hM.le (by positivity) hM'.le h.hG h'.hG
  · rw [mul_add e]; exact cs hm (by positivity) hM.le (by positivity) hM'.le h.hQ h'.hQ
  · have h1 : ‖G + G'‖ ^ 2 / (M + M') ≤ ‖G‖ ^ 2 / M + ‖G'‖ ^ 2 / M' :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) (by linarith)).trans
        (sq_div_add hM hM')
    have h2 := mul_le_mul_of_nonneg_left h1 hl
    rw [tr_add]
    linarith [h.hS, h'.hS]

lemma smul {k : ℝ} (hk : 0 < k) (h : Act C e c l m M a b s G Q H) :
    Act C e c l m (k * M) (k * a) (k * b) (k * s) (k • G) (k • Q) (k • H) := by
  have hM := h.pos
  have kk := mul_pos hk hk
  refine ⟨mul_pos hk hM, mul_nonneg hk.le h.s0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h.sM hk.le]
  · rw [abs_mul, abs_of_pos hk]; linarith [mul_le_mul_of_nonneg_left h.ha hk.le]
  · rw [abs_mul, abs_of_pos hk]; linarith [mul_le_mul_of_nonneg_left h.hb hk.le]
  · rw [nsL hk.le]; linarith [mul_le_mul_of_nonneg_left h.hH hk.le]
  · rw [nsm hk.le]; linarith [mul_le_mul_of_nonneg_left h.hG kk.le]
  · rw [nsm hk.le]; linarith [mul_le_mul_of_nonneg_left h.hQ kk.le]
  · rw [nsm hk.le, tr_smul]
    have e1 : (k * ‖G‖) ^ 2 / (k * M) = k * (‖G‖ ^ 2 / M) := by field_simp
    rw [e1]; linarith [mul_le_mul_of_nonneg_left h.hS hk.le]

/-- The operator `w ↦ ⟪G, w⟫ G`. -/
noncomputable def pj (G : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (innerSL ℝ G).smulRight G

/-- **A bounded concave function** `M ↦ M / (1 + k M)`. -/
lemma cap {k : ℝ} (hk : 0 ≤ k) (hC : 1 ≤ C) (he : 0 ≤ e) (he1 : e ≤ 1) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h : Act C e c l m M a b s G Q H) {r : ℝ} (hr : r = (1 + k * M)⁻¹) :
    Act (3 * C ^ 2) (18 * C ^ 3 * e) c l m (M * r) (r ^ 2 * a) (r ^ 2 * b - 2 * k * r ^ 3 * a ^ 2) (r ^ 2 * s)
      (r ^ 2 • G) (r ^ 2 • Q - (2 * k * r ^ 3 * a) • G) (r ^ 2 • H - (2 * k * r ^ 3) • pj G) := by
  have hM := h.pos
  have hs := h.s0
  have hkM : 0 ≤ k * M := by positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r * (1 + k * M) = 1 := by rw [hr]; field_simp
  have hkr : k * r * M ≤ 1 := by nlinarith
  have hrr : r ≤ 1 := by nlinarith
  have hkr0 : 0 ≤ k * r := by positivity
  have r2 : 0 < r ^ 2 := by positivity
  have hC2 : C ≤ C ^ 2 := by nlinarith
  have hCC : 1 ≤ C ^ 2 := by nlinarith
  have hCC3 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have ha2 : a ^ 2 ≤ C ^ 2 * s * (e * M) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg a) h.ha 2
    rw [sq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left h.sM (show 0 ≤ C ^ 2 * s by positivity)
    nlinarith
  have hka : k * r * a ^ 2 ≤ C ^ 2 * s * e := by
    have h1 := mul_le_mul_of_nonneg_left ha2 hkr0
    have h2 := mul_le_mul_of_nonneg_left hkr (show 0 ≤ C ^ 2 * s * e by positivity)
    nlinarith
  have hMr : r ^ 2 * M ≤ M * r := by nlinarith [mul_pos hM hr0]
  have npj : ‖pj G‖ ≤ ‖G‖ ^ 2 := by
    rw [pj, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]; exact (sq _).ge
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left h.sM r2.le
    have h2 := mul_le_mul_of_nonneg_left hMr he
    have h3 : e * (M * r) ≤ 18 * C ^ 3 * (e * (M * r)) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  · rw [abs_mul, abs_of_pos r2]
    have h1 := mul_le_mul_of_nonneg_left h.ha r2.le
    have h2 := mul_le_mul_of_nonneg_left hC2 (show 0 ≤ r ^ 2 * s by positivity)
    have h3 : 0 ≤ C ^ 2 * (r ^ 2 * s) := by positivity
    linarith
  · have h1 := mul_le_mul_of_nonneg_left h.hb r2.le
    have h2 := mul_le_mul_of_nonneg_left hC2 (show 0 ≤ r ^ 2 * s by positivity)
    have h3 := mul_le_mul_of_nonneg_left hka r2.le
    have h4 := mul_le_mul_of_nonneg_left he1 (show 0 ≤ r ^ 2 * (C ^ 2 * s) by positivity)
    have h5 : |r ^ 2 * b - 2 * k * r ^ 3 * a ^ 2| ≤ r ^ 2 * |b| + 2 * (r ^ 2 * (k * r * a ^ 2)) := by
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos r2, abs_of_nonneg (by positivity : 0 ≤ 2 * k * r ^ 3 * a ^ 2)]; ring
    linarith
  · have h1 : ‖r ^ 2 • H - (2 * k * r ^ 3) • pj G‖ ≤ r ^ 2 * ‖H‖ + 2 * k * r ^ 3 * ‖G‖ ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [nsL r2.le, nsL (by positivity : 0 ≤ 2 * k * r ^ 3)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left npj (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 hm
    have h3 := mul_le_mul_of_nonneg_left h.hH r2.le
    have h4 := mul_le_mul_of_nonneg_left h.hG (show 0 ≤ 2 * r ^ 2 * (k * r) by positivity)
    have h5 := mul_le_mul_of_nonneg_left hkr (show 0 ≤ 2 * r ^ 2 * (C * s) by positivity)
    have h6 := mul_le_mul_of_nonneg_left hC2 (show 0 ≤ r ^ 2 * s by positivity)
    linarith
  · rw [nsm r2.le]
    have h1 := mul_le_mul_of_nonneg_left h.hG (show 0 ≤ r ^ 2 * r ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hMr (show 0 ≤ r ^ 2 * (C * s) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hC2 (show 0 ≤ r ^ 2 * s * (M * r) by positivity)
    have h4 : 0 ≤ C ^ 2 * (r ^ 2 * s * (M * r)) := by positivity
    linarith
  · have h1 : ‖r ^ 2 • Q - (2 * k * r ^ 3 * a) • G‖ ≤ r ^ 2 * ‖Q‖ + r ^ 2 * (2 * (k * r) * |a| * ‖G‖) := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [nsm r2.le, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k * r ^ 3)]; ring
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (r ^ 2 * ‖Q‖ + r ^ 2 * (2 * (k * r) * |a| * ‖G‖)) ^ 2 ≤
        r ^ 2 * r ^ 2 * (2 * ‖Q‖ ^ 2 + 8 * ((k * r) ^ 2 * a ^ 2 * ‖G‖ ^ 2)) := by
      rw [← sq_abs a]
      nlinarith [mul_nonneg (mul_pos r2 r2).le (sq_nonneg (‖Q‖ - 2 * (k * r) * |a| * ‖G‖))]
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hm
    have h5 : (k * r) ^ 2 * a ^ 2 * (m * ‖G‖ ^ 2) ≤ C ^ 3 * s * e * M := by
      have k1 : (k * r) ^ 2 * a ^ 2 * (m * ‖G‖ ^ 2) ≤ (k * r) * (C ^ 2 * s * e) * (C * s * M) := by
        rw [show (k * r) ^ 2 * a ^ 2 = (k * r) * (k * r * a ^ 2) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hka hkr0) h.hG (by positivity) (by positivity)
      have k2 : k * r * s ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h.sM hkr0
        have := mul_le_mul he1 hkr (by positivity) (by norm_num)
        nlinarith
      have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ C ^ 3 * s * e * M by positivity)
      linarith
    have h6 : m * ‖Q‖ ^ 2 ≤ C ^ 3 * (e * s * M) := h.hQ.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    have h7 : r ^ 2 * r ^ 2 * (10 * (C ^ 3 * s * e * M)) ≤ 18 * C ^ 3 * e * (r ^ 2 * s) * (M * r) := by
      have k1 := mul_le_mul_of_nonneg_left hMr (show 0 ≤ 10 * C ^ 3 * e * (r ^ 2 * s) by positivity)
      have k2 : 0 ≤ C ^ 3 * e * (r ^ 2 * s) * (M * r) := by positivity
      linarith
    refine h4.trans (le_trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (show 2 * (m * ‖Q‖ ^ 2) + 8 * ((k * r) ^ 2 * a ^ 2 * (m * ‖G‖ ^ 2)) ≤ 10 * (C ^ 3 * s * e * M) by linarith)
      (mul_pos r2 r2).le)) h7)
    ring
  · have t1 : tr (r ^ 2 • H - (2 * k * r ^ 3) • pj G) = r ^ 2 * tr H - 2 * k * r ^ 3 * ‖G‖ ^ 2 := by
      rw [sub_eq_add_neg, ← neg_smul (2 * k * r ^ 3) (pj G), tr_add, tr_smul, tr_smul, pj, tr_smulRight,
        real_inner_self_eq_norm_sq]; ring
    rw [t1, nsm r2.le]
    have h1 := mul_le_mul_of_nonneg_left h.hS r2.le
    have e1 : (r ^ 2 * ‖G‖) ^ 2 / (M * r) = r ^ 2 * (r * (‖G‖ ^ 2 / M)) := by field_simp
    rw [e1]
    have h2 : r * (‖G‖ ^ 2 / M) ≤ ‖G‖ ^ 2 / M := mul_le_of_le_one_left (by positivity) hrr
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * l * r ^ 2 by positivity)
    have h4 : 0 ≤ 2 * k * r ^ 3 * a ^ 2 := by positivity
    have h5 : 0 ≤ l * (2 * k * r ^ 3 * ‖G‖ ^ 2) := by positivity
    linarith

end Act

/-- The first order terms give the sign. The variables are divided by `M`. -/
lemma fin_alg {A B z θ u h w lv c K δ : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1) (hθ : 0 ≤ θ)
    (he : 1000 * (K ^ 2 * θ) ≤ c) (hδ : 1000 * δ ≤ c) (hA : |A| ≤ K * θ) (hB : |B| ≤ K * θ) (hz0 : 0 ≤ z) (hz : z ≤ K * θ)
    (hu : |u| ≤ δ * θ) (hh : |h| ≤ K * θ) (hw : |w| ≤ (K * θ) ^ 2) (hlv : lv ≤ 2)
    (hS : A + B + h + 4 * z ≤ -(c * θ)) {R : ℝ} (hR : R = (1 - A) ^ 2 - z) :
    1 / 2 < R ∧ 1 / 2 ≤ 1 - A ∧ 1 - A ≤ 2 ∧ z ≤ 1 / 100 ∧
    ((A - B) * R + 2 * (1 - A) ^ 2 * (B - A ^ 2) + lv * z * (1 - A) + 4 * (1 - A) * u + h * R + 2 * w - 2 * z ^ 2)
      * (R ^ 2)⁻¹ ≤ -(c / 2 * θ) := by
  obtain ⟨t, ht⟩ : ∃ t, t = K * θ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h1 : 1000 * t ≤ c := by rw [ht]; nlinarith [mul_nonneg (sub_nonneg.2 hK) ht0]
  have h2 : 1000 * t ^ 2 ≤ c * θ := by
    have := mul_le_mul_of_nonneg_right he hθ
    rw [ht, mul_pow]; linarith
  rw [← ht] at hA hB hz hh hw
  have ht1 : t ≤ 1 / 1000 := by linarith
  have hA' := abs_le.1 hA
  have hu' := (le_abs_self u).trans hu
  have hw' := (le_abs_self w).trans hw
  have hδθ : 1000 * (δ * θ) ≤ c * θ := by nlinarith
  have hcθ : 0 ≤ c * θ := by positivity
  have mb : ∀ {x y p q : ℝ}, |x| ≤ p → |y| ≤ q → 0 ≤ p → x * y ≤ p * q := fun hx hy hp =>
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul hx hy (abs_nonneg _) hp))
  have hρ : |R - 1| ≤ 4 * t := by rw [hR, abs_le]; constructor <;> nlinarith
  have hρ' := abs_le.1 hρ
  have hAB : |A - B| ≤ 2 * t := (abs_sub _ _).trans (by linarith)
  have hP : |(1 - A) ^ 2 - 1| ≤ 3 * t := by rw [abs_le]; constructor <;> nlinarith
  have b1 := mb hAB hρ (by positivity)
  have b2 := mb hP hB (by positivity)
  have b3 := mb hh hρ ht0
  have b4 : lv * z * (1 - A) ≤ 2 * z + 2 * t ^ 2 := by
    have k1 : lv * z * (1 - A) ≤ 2 * z * (1 - A) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlv hz0) (by linarith)
    have k2 := mb (show |z| ≤ t by rwa [abs_of_nonneg hz0]) (show |-A| ≤ t by rwa [abs_neg]) ht0
    linarith
  have b5 : 4 * (1 - A) * u ≤ 8 * (δ * θ) := by
    have := mb (show |4 * (1 - A)| ≤ 8 by rw [abs_le]; constructor <;> linarith) hu (by norm_num); linarith
  have hX : (A - B) * R + 2 * (1 - A) ^ 2 * (B - A ^ 2) + lv * z * (1 - A) + 4 * (1 - A) * u + h * R + 2 * w - 2 * z ^ 2
      ≤ -(3 / 4 * (c * θ)) := by
    have e : (A - B) * R + 2 * (1 - A) ^ 2 * (B - A ^ 2) + lv * z * (1 - A) + 4 * (1 - A) * u + h * R + 2 * w - 2 * z ^ 2 =
      (A + B + h) + (A - B) * (R - 1) + 2 * (((1 - A) ^ 2 - 1) * B) - 2 * ((1 - A) * A) ^ 2 + lv * z * (1 - A) +
        4 * (1 - A) * u + h * (R - 1) + 2 * w - 2 * z ^ 2 := by ring
    rw [e]
    have c1 := sq_nonneg ((1 - A) * A)
    have c2 := sq_nonneg z
    linarith only [c1, c2, b1, b2, b3, b4, b5, hw', hδθ, h2, hS, hz0, hcθ]
  have r1 : 1 / 2 < R := by linarith only [hρ'.1, ht1]
  have r2 : R ≤ 11 / 10 := by linarith only [hρ'.2, ht1]
  refine ⟨r1, by linarith only [hA'.2, ht1], by linarith only [hA'.1, ht1], by linarith only [hz, ht1], ?_⟩
  have hR2 : R ^ 2 ≤ 3 / 2 := by nlinarith only [r1, r2]
  have hR0 : 0 < R ^ 2 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hR0]
  linarith only [hX, mul_le_mul_of_nonneg_left hR2 (show 0 ≤ c * θ / 2 by positivity)]

/-- The formula for the divergence, once all the derivatives are known. -/
lemma act_div_aux {M v b g g' q w n κ R : ℝ} (hM : M ≠ 0) (hg0 : g ≠ 0) (hR0 : R ≠ 0) :
    (g * v * (1 - v * M⁻¹) + -(M * (g * (b * M⁻¹ - (v * M⁻¹) ^ 2)))) * R⁻¹ +
        M * (1 - v * M⁻¹) * (-(-(g * (b * M⁻¹ - (v * M⁻¹) ^ 2)) * (1 - v * M⁻¹) +
          -((1 - v * M⁻¹) * (g * (b * M⁻¹ - (v * M⁻¹) ^ 2))) -
          ((-g' / g ^ 2 * g⁻¹ + g⁻¹ * (-g' / g ^ 2)) * κ ^ 2 + g⁻¹ * g⁻¹ * (2 * (g * q)))) / R ^ 2) +
      (M * R⁻¹ * g⁻¹ * (n - κ ^ 2) + (g⁻¹ * (R⁻¹ * (M * κ ^ 2)) + g⁻¹ * (M * (-1 / R ^ 2 *
        (-((1 - v * M⁻¹) * q) + -((1 - v * M⁻¹) * q) - g⁻¹ * g⁻¹ * (2 * (w - κ ^ 2 * κ ^ 2))))))) =
    g * M * (((v * M⁻¹ - b * M⁻¹) * R + 2 * (1 - v * M⁻¹) ^ 2 * (b * M⁻¹ - (v * M⁻¹) ^ 2) +
      -(2 * g') * g⁻¹ ^ 2 * (g⁻¹ ^ 2 * κ ^ 2) * (1 - v * M⁻¹) + 4 * (1 - v * M⁻¹) * (g⁻¹ ^ 2 * q) + g⁻¹ ^ 2 * n * R +
      2 * (g⁻¹ ^ 2 * (g⁻¹ ^ 2 * w)) - 2 * (g⁻¹ ^ 2 * κ ^ 2) ^ 2) * (R ^ 2)⁻¹) := by
  obtain ⟨A, rfl⟩ : ∃ A, v = M * A := ⟨v * M⁻¹, by field_simp⟩
  obtain ⟨B, rfl⟩ : ∃ B, b = M * B := ⟨b * M⁻¹, by field_simp⟩
  simp only [show M * A * M⁻¹ = A by field_simp, show M * B * M⁻¹ = B by field_simp]
  field_simp
  ring

/-- The constants are small enough for the sign of the divergence. -/
structure Sm (d : ℕ) (C e c : ℝ) : Prop where
  C1 : 1 ≤ C
  e0 : 0 ≤ e
  c0 : 0 < c
  c1 : c ≤ 1
  sm : 1000 * (3 * √(C * e) + (3 * (d + 1) * C) ^ 2 * e) ≤ c

section Point

variable {C e c g m M a b s : ℝ} {G Q : EuclideanSpace ℝ (Fin d)}
  {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- The numbers of `fin_alg` at a point where `Act` holds. -/
structure Nums (d : ℕ) (C e c g M a b s : ℝ) (G Q : EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : Prop where
  th0 : 0 ≤ s / M
  A : |a * M⁻¹| ≤ 3 * (d + 1) * C * (s / M)
  B : |b * M⁻¹| ≤ 3 * (d + 1) * C * (s / M)
  z : g⁻¹ ^ 2 * ‖M⁻¹ • G‖ ^ 2 ≤ 3 * (d + 1) * C * (s / M)
  q : g⁻¹ ^ 2 * ‖M⁻¹ • Q‖ ^ 2 ≤ 3 * e * (s / M)
  hes : g⁻¹ ^ 2 * ‖M⁻¹ • H‖ ≤ 3 * C * (s / M)
  u : |g⁻¹ ^ 2 * ⟪M⁻¹ • G, M⁻¹ • Q - (a * M⁻¹) • M⁻¹ • G⟫| ≤ (3 * √(C * e) + (3 * (d + 1) * C) ^ 2 * e) * (s / M)
  h : |g⁻¹ ^ 2 * tr (M⁻¹ • H)| ≤ 3 * (d + 1) * C * (s / M)
  w : |g⁻¹ ^ 2 * (g⁻¹ ^ 2 * ⟪(M⁻¹ • H) (M⁻¹ • G), M⁻¹ • G⟫)| ≤ (3 * (d + 1) * C * (s / M)) ^ 2
  S : a * M⁻¹ + b * M⁻¹ + g⁻¹ ^ 2 * tr (M⁻¹ • H) + 4 * (g⁻¹ ^ 2 * ‖M⁻¹ • G‖ ^ 2) ≤ -(c * (s / M))

lemma Act.nums (h : Act C e c (g⁻¹ ^ 2) m M a b s G Q H) (hs : Sm d C e c) (hm : g⁻¹ ^ 2 ≤ 3 * m) :
    Nums d C e c g M a b s G Q H := by
  have hM := h.pos
  have hC := hs.C1
  have he := hs.e0
  have hMi : 0 < M⁻¹ := inv_pos.2 hM
  have hMM : M * M⁻¹ = 1 := mul_inv_cancel₀ hM.ne'
  obtain ⟨l, hl⟩ : ∃ l, l = g⁻¹ ^ 2 := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have hθ0 : 0 ≤ s / M := div_nonneg h.s0 hM.le
  have hθ : s = M * (s / M) := by field_simp
  have hθe : s / M ≤ e := by rw [div_le_iff₀ hM]; exact h.sM
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hK : C ≤ 3 * (d + 1) * C := by nlinarith
  have hK3 : 3 * C ≤ 3 * (d + 1) * C := by nlinarith
  have hA : |a * M⁻¹| ≤ C * (s / M) := by
    rw [abs_mul, abs_of_pos hMi, div_eq_mul_inv, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h.ha hMi.le
  have hB : |b * M⁻¹| ≤ C * (s / M) := by
    rw [abs_mul, abs_of_pos hMi, div_eq_mul_inv, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h.hb hMi.le
  have hz : l * ‖M⁻¹ • G‖ ^ 2 ≤ 3 * C * (s / M) := by
    rw [Act.nsm hMi.le]
    have h1 := mul_le_mul_of_nonneg_right (hl ▸ hm) (sq_nonneg ‖G‖)
    have h2 := mul_le_mul_of_nonneg_right (h1.trans (by linarith [h.hG] : _ ≤ 3 * (C * s * M))) (sq_nonneg M⁻¹)
    have e1 : 3 * (C * s * M) * M⁻¹ ^ 2 = 3 * C * (s / M) := by field_simp
    linarith
  have hq : l * ‖M⁻¹ • Q‖ ^ 2 ≤ 3 * e * (s / M) := by
    rw [Act.nsm hMi.le]
    have h1 := mul_le_mul_of_nonneg_right (hl ▸ hm) (sq_nonneg ‖Q‖)
    have h2 := mul_le_mul_of_nonneg_right (h1.trans (by linarith [h.hQ] : _ ≤ 3 * (e * s * M))) (sq_nonneg M⁻¹)
    have e1 : 3 * (e * s * M) * M⁻¹ ^ 2 = 3 * e * (s / M) := by field_simp
    linarith
  have hH : l * ‖M⁻¹ • H‖ ≤ 3 * C * (s / M) := by
    rw [Act.nsL hMi.le]
    have h1 := mul_le_mul_of_nonneg_right (hl ▸ hm) (norm_nonneg H)
    have h2 := mul_le_mul_of_nonneg_right (h1.trans (by linarith [h.hH] : _ ≤ 3 * (C * s))) hMi.le
    rw [div_eq_mul_inv]; linarith
  have hKθ := mul_le_mul_of_nonneg_right hK hθ0
  have hK3θ := mul_le_mul_of_nonneg_right hK3 hθ0
  rw [← hl] at h
  constructor <;> try rw [← hl]
  · exact hθ0
  · exact hA.trans hKθ
  · exact hB.trans hKθ
  · exact hz.trans hK3θ
  · exact hq
  · exact hH
  · rw [inner_sub_right, real_inner_smul_right _ _ (a * M⁻¹), real_inner_self_eq_norm_sq, mul_sub]
    have h1 : |l * ⟪M⁻¹ • G, M⁻¹ • Q⟫| ≤ 3 * √(C * e) * (s / M) := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have k1 := abs_real_inner_le_norm (M⁻¹ • G) (M⁻¹ • Q)
      have k2 := pow_le_pow_left₀ (abs_nonneg _) k1 2
      rw [sq_abs, mul_pow] at k2
      have k3 := mul_le_mul hz hq (by positivity) (by positivity)
      have k4 : (3 * √(C * e) * (s / M)) ^ 2 = 3 * C * (s / M) * (3 * e * (s / M)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [k4]
      have k5 := mul_le_mul_of_nonneg_left k2 (sq_nonneg l)
      linarith
    have h2 : |l * (a * M⁻¹ * ‖M⁻¹ • G‖ ^ 2)| ≤ (3 * (d + 1) * C) ^ 2 * e * (s / M) := by
      rw [show l * (a * M⁻¹ * ‖M⁻¹ • G‖ ^ 2) = a * M⁻¹ * (l * ‖M⁻¹ • G‖ ^ 2) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ l * ‖M⁻¹ • G‖ ^ 2 by positivity)]
      refine (mul_le_mul (hA.trans hKθ) (hz.trans hK3θ) (by positivity) (by positivity)).trans ?_
      have k1 := mul_le_mul_of_nonneg_left hθe (show 0 ≤ (3 * (d + 1) * C) ^ 2 * (s / M) by positivity)
      linarith
    refine (abs_sub _ _).trans ?_
    linarith
  · rw [abs_mul, abs_of_nonneg hl0]
    have h1 := mul_le_mul_of_nonneg_left (abs_tr_le (M⁻¹ • H)) hl0
    have h2 := mul_le_mul_of_nonneg_left hH hd
    have h3 : 0 ≤ C * (s / M) := by positivity
    linarith
  · have k1 := (abs_real_inner_le_norm ((M⁻¹ • H) (M⁻¹ • G)) (M⁻¹ • G)).trans
      (mul_le_mul_of_nonneg_right ((M⁻¹ • H).le_opNorm _) (norm_nonneg _))
    rw [abs_mul, abs_mul, abs_of_nonneg hl0]
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 hl0) hl0
    have k3 := mul_le_mul (hH.trans hK3θ) (hz.trans hK3θ) (by positivity) (by positivity)
    rw [sq]; linarith
  · rw [tr_smul, Act.nsm hMi.le]
    have k1 := mul_le_mul_of_nonneg_right h.hS hMi.le
    have e1 : (M⁻¹ * ‖G‖) ^ 2 = ‖G‖ ^ 2 / M * M⁻¹ := by field_simp
    rw [e1, div_eq_mul_inv s]; linarith

end Point

section Div

variable {C e c m b s : ℝ} {g : ℝ → ℝ} {M V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {G : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {Q : EuclideanSpace ℝ (Fin d)}
  {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

lemma tr_sub' (A B : 𝔼 →L[ℝ] 𝔼) : tr (A - B) = tr A - tr B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B, tr_add, tr_smul]; ring

lemma adj_sm (k w : 𝔼) : ((innerSL ℝ k).smulRight k).adjoint w = ⟪k, w⟫ • k := by
  refine ext_inner_right ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [real_inner_smul_right, real_inner_smul_left, real_inner_comm]; ring

lemma dv_log {γ : ℝ} {z : ℝ × 𝔼} (dM : HasFDerivAt M (dv (γ * V z) (G z)) z) (dV₀ : HasFDerivAt V (dv (γ * b) Q) z)
    (h0 : M z ≠ 0) : HasFDerivAt (fun w => V w * (M w)⁻¹) (dv (γ * (b * (M z)⁻¹ - (V z * (M z)⁻¹) ^ 2))
      ((M z)⁻¹ • Q - (V z * (M z)⁻¹) • (M z)⁻¹ • G z)) z := by
  refine (Jet.dv_mul dV₀ (dv_inv dM h0)).congr_fderiv (congrArg₂ dv ?_ ?_)
  · field_simp; ring
  · rw [smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 2; field_simp

lemma dV_log {γ : ℝ} {z : ℝ × 𝔼} (dM : HasFDerivAt M (dv (γ * V z) (G z)) z) (dG : HasFDerivAt G (dV (γ • Q) H) z)
    (h0 : M z ≠ 0) : HasFDerivAt (fun w => (M w)⁻¹ • G w) (dV (γ • ((M z)⁻¹ • Q - (V z * (M z)⁻¹) • (M z)⁻¹ • G z))
      ((M z)⁻¹ • H - (innerSL ℝ ((M z)⁻¹ • G z)).smulRight ((M z)⁻¹ • G z))) z := by
  refine (dV_smul (dv_inv dM h0) dG).congr_fderiv (congrArg₂ dV ?_ ?_)
  · module_nf
  · ext w
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- **The divergence**, for a denominator that satisfies `Act`. -/
lemma act_div {z : ℝ × EuclideanSpace ℝ (Fin d)} (hs : Sm d C e c) (hg0 : 0 < g z.1) {g' : ℝ}
    (hg' : HasDerivAt g g' z.1) (hgg : -(g z.1 ^ 2) ≤ g')
    (h : Act C e c ((g z.1)⁻¹ ^ 2) m (M z) (V z) b s (G z) Q H) (hm : (g z.1)⁻¹ ^ 2 ≤ 3 * m)
    (dM : HasFDerivAt M (dv (g z.1 * V z) (G z)) z) (dV₀ : HasFDerivAt V (dv (g z.1 * b) Q) z)
    (dG : HasFDerivAt G (dV (g z.1 • Q) H) z) :
    ∃ (α : ℝ) (G₀ a₁ : EuclideanSpace ℝ (Fin d)) (L₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
    HasFDerivAt (fun z => M z * (1 - V z * (M z)⁻¹) /
      ((1 - V z * (M z)⁻¹) ^ 2 - (‖(M z)⁻¹ • G z‖ / g z.1) ^ 2)) (dv α G₀) z ∧
    HasFDerivAt (fun z => (M z /
      ((1 - V z * (M z)⁻¹) ^ 2 - (‖(M z)⁻¹ • G z‖ / g z.1) ^ 2) / g z.1) • (M z)⁻¹ • G z) (dV a₁ L₁) z ∧
    α + tr L₁ ≤ -(c / 2 * (g z.1 * s)) := by
  have hM := h.pos
  have N := h.nums hs hm
  obtain ⟨t, x⟩ := z
  change 0 < g t at hg0
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have dA := dv_log dM dV₀ hM.ne'
  have dk := dV_log dM dG hM.ne'
  have dP : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin d) => 1 - V w * (M w)⁻¹) _ (t, x) :=
    dv_sub (dv_time (h := fun _ => 1) x (hasDerivAt_const t 1)) dA
  have dl : HasFDerivAt (fun w : ℝ × EuclideanSpace ℝ (Fin d) => (g w.1)⁻¹) _ (t, x) :=
    dv_time x (hg'.fun_inv hg0.ne')
  have dR := dv_sub (Jet.dv_mul dP dP) (Jet.dv_mul (Jet.dv_mul dl dl) (dv_norm_sq dk))
  obtain ⟨R, hR⟩ : ∃ R, R = (1 - V (t, x) * (M (t, x))⁻¹) ^ 2 - (g t)⁻¹ ^ 2 * ‖(M (t, x))⁻¹ • G (t, x)‖ ^ 2 := ⟨_, rfl⟩
  have eR : (1 - V (t, x) * (M (t, x))⁻¹) * (1 - V (t, x) * (M (t, x))⁻¹) - (g t)⁻¹ * (g t)⁻¹ * ‖(M (t, x))⁻¹ • G (t, x)‖ ^ 2 = R := by
    rw [hR]; ring
  have hlv : 2 * -g' * (g t)⁻¹ ^ 2 ≤ 2 := by
    have : -g' * (g t)⁻¹ ^ 2 ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      change -(g t ^ 2) ≤ g' at hgg; linarith
    linarith
  have hK : 1 ≤ 3 * (d + 1) * C := by nlinarith [hs.C1]
  have hsm := hs.sm
  have hsq : 0 ≤ √(C * e) := Real.sqrt_nonneg _
  have hθe : s / M (t, x) ≤ e := by rw [div_le_iff₀ hM]; exact h.sM
  have F := fin_alg hK hs.c0 hs.c1 N.th0 (by
    have := mul_le_mul_of_nonneg_left hθe (sq_nonneg (3 * (d + 1) * C)); linarith) hsm N.A N.B (by positivity) N.z N.u N.h N.w hlv
    N.S hR
  have hR0 : 0 < R := by linarith [F.1]
  have dRi := dv_inv dR (by
    change (1 - V (t, x) * (M (t, x))⁻¹) * (1 - V (t, x) * (M (t, x))⁻¹) - (g t)⁻¹ * (g t)⁻¹ * ‖(M (t, x))⁻¹ • G (t, x)‖ ^ 2 ≠ 0
    rw [eR]; exact hR0.ne')
  have dF := Jet.dv_mul (Jet.dv_mul dM dP) dRi
  have dV' := dV_smul (Jet.dv_mul (Jet.dv_mul dM dRi) dl) dk
  have e1 : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => M z * (1 - V z * (M z)⁻¹) /
      ((1 - V z * (M z)⁻¹) ^ 2 - (‖(M z)⁻¹ • G z‖ / g z.1) ^ 2)) = fun z => M z * (1 - V z * (M z)⁻¹) *
      ((1 - V z * (M z)⁻¹) * (1 - V z * (M z)⁻¹) - (g z.1)⁻¹ * (g z.1)⁻¹ * ‖(M z)⁻¹ • G z‖ ^ 2)⁻¹ := by
    funext z; rw [div_eq_mul_inv]; congr 2; rw [div_eq_mul_inv]; ring
  have e2 : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (M z /
      ((1 - V z * (M z)⁻¹) ^ 2 - (‖(M z)⁻¹ • G z‖ / g z.1) ^ 2) / g z.1) • (M z)⁻¹ • G z) =
      fun z => (M z * ((1 - V z * (M z)⁻¹) * (1 - V z * (M z)⁻¹) -
        (g z.1)⁻¹ * (g z.1)⁻¹ * ‖(M z)⁻¹ • G z‖ ^ 2)⁻¹ * (g z.1)⁻¹) • (M z)⁻¹ • G z := by
    funext z; congr 1; rw [div_eq_mul_inv, div_eq_mul_inv]; congr 3; rw [div_eq_mul_inv]; ring
  rw [e1, e2]
  refine ⟨_, _, _, _, dF, dV', ?_⟩
  have key := mul_le_mul_of_nonneg_left F.2.2.2.2 (mul_pos hg0 hM).le
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · rw [tr_add, tr_smul, tr_smulRight, tr_sub', tr_smulRight]
    obtain ⟨k, hk⟩ : ∃ k, k = (M (t, x))⁻¹ • G (t, x) := ⟨_, rfl⟩
    obtain ⟨k', hk'⟩ : ∃ k', k' = (M (t, x))⁻¹ • Q - (V (t, x) * (M (t, x))⁻¹) • k := ⟨_, rfl⟩
    obtain ⟨H', hH'⟩ : ∃ H', H' = (M (t, x))⁻¹ • H := ⟨_, rfl⟩
    have eG : G (t, x) = M (t, x) • k := by rw [hk, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
    simp only [← hk, ← hk', ← hH'] at eR ⊢
    rw [eG]
    simp only [eR, smul_zero, add_zero, zero_add, inner_zero_right, mul_zero, inner_add_left, real_inner_smul_left,
      inner_sub_left, zero_sub, inner_neg_left, smul_neg, smul_add, sub_zero, inner_zero_left, map_sub, map_smul,
      ContinuousLinearMap.sub_apply, adj_sm, ContinuousLinearMap.adjoint_inner_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, mul_neg, real_inner_comm k k']
    rw [real_inner_comm (H' k) k]
    exact act_div_aux hM.ne' hg0.ne' hR0.ne'
  · field_simp

end Div

end UniverseBirth
