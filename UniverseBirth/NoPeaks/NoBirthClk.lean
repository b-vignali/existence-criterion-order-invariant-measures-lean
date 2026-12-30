/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthLip
public import UniverseBirth.NoPeaks.NoBirthMix

/-!
# The functions of the time in the barrier

One function `om` of the level, a smooth sum of weights, gives the tail of the profile, the width `Z` and the
slope `p` of the factor `Θ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Finset

namespace UniverseBirth.Sel

variable {d : ℕ} {ξ : ℝ}

noncomputable def kk (u : ℝ) : ℝ := (Real.cosh (u / 4))⁻¹
noncomputable def kk1 (u : ℝ) : ℝ := -(Real.sinh (u / 4) / 4) * (kk u) ^ 2
noncomputable def kk2 (u : ℝ) : ℝ := (Real.sinh (u / 4) ^ 2 - 1) / 16 * (kk u) ^ 3

lemma kk_pos (u : ℝ) : 0 < kk u := inv_pos.2 (Real.cosh_pos _)

lemma d_kk (u : ℝ) : HasDerivAt kk (kk1 u) u := by
  have h := ((hasDerivAt_id u).div_const 4).cosh.inv (Real.cosh_pos _).ne'
  refine h.congr_deriv ?_
  simp only [kk1, kk, id]; ring

lemma d_kk1 (u : ℝ) : HasDerivAt kk1 (kk2 u) u := by
  have h := (((((hasDerivAt_id u).div_const 4).sinh).div_const 4).neg).mul ((d_kk u).pow 2)
  refine h.congr_deriv ?_
  have h1 : Real.cosh (u / 4) * kk u = 1 := mul_inv_cancel₀ (Real.cosh_pos _).ne'
  have h2 := Real.cosh_sq (u / 4)
  simp only [kk2, kk1, id, Pi.pow_apply, Nat.cast_ofNat]
  have h3 : Real.cosh (u / 4) * kk u ^ 2 = kk u := by rw [sq, ← mul_assoc, h1, one_mul]
  have h4 : kk u = Real.cosh (u / 4) ^ 2 * kk u ^ 3 := by
    linear_combination (-(kk u) - Real.cosh (u / 4) * kk u ^ 2) * h1
  have h5 : kk u = (Real.sinh (u / 4) ^ 2 + 1) * kk u ^ 3 := by rw [← h2]; exact h4
  norm_num
  linear_combination (-1 / 16) * h3 - (1 / 16) * h5

lemma kk1_le (u : ℝ) : |kk1 u| ≤ kk u / 4 := by
  have h0 := kk_pos u
  have h1 : Real.cosh (u / 4) * kk u = 1 := mul_inv_cancel₀ (Real.cosh_pos _).ne'
  have h2 : |Real.sinh (u / 4)| ≤ Real.cosh (u / 4) := by
    rw [← Real.cosh_abs, ← abs_of_pos (Real.cosh_pos |u / 4|), ← sq_le_sq, Real.cosh_abs, Real.cosh_sq]; linarith
  rw [kk1, abs_mul, abs_neg, abs_div, abs_of_pos (pow_pos h0 2), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have := mul_le_mul_of_nonneg_right h2 (pow_pos h0 2).le
  have h3 : Real.cosh (u / 4) * kk u ^ 2 = kk u := by rw [sq, ← mul_assoc, h1, one_mul]
  linarith

lemma kk2_le (u : ℝ) : |kk2 u| ≤ kk u / 4 := by
  have h0 := kk_pos u
  have h1 : Real.cosh (u / 4) * kk u = 1 := mul_inv_cancel₀ (Real.cosh_pos _).ne'
  have h2 := Real.cosh_sq (u / 4)
  have h4 : Real.cosh (u / 4) ^ 2 * kk u ^ 3 = kk u := by
    linear_combination (kk u + Real.cosh (u / 4) * kk u ^ 2) * h1
  have h5 : |Real.sinh (u / 4) ^ 2 - 1| ≤ Real.cosh (u / 4) ^ 2 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (Real.sinh (u / 4))]
  rw [kk2, abs_mul, abs_div, abs_of_pos (pow_pos h0 3), abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have := mul_le_mul_of_nonneg_right h5 (pow_pos h0 3).le
  linarith

lemma kk_exp (u : ℝ) : kk u ≤ 2 * Real.exp (-(|u| / 4)) ∧ Real.exp (-(|u| / 4)) ≤ kk u := by
  have h1 : kk u = (Real.cosh (|u| / 4))⁻¹ := by
    rw [kk, ← Real.cosh_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h2 := Real.exp_pos (|u| / 4)
  have h3 := Real.exp_pos (-(|u| / 4))
  have h4 : Real.exp (-(|u| / 4)) * Real.exp (|u| / 4) = 1 := by rw [← Real.exp_add]; simp
  rw [h1, Real.cosh_eq]
  constructor
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
  · rw [le_inv_comm₀ h3 (by positivity), ← Real.exp_neg, neg_neg]
    have : Real.exp (-(|u| / 4)) ≤ Real.exp (|u| / 4) := Real.exp_le_exp.2 (by have := abs_nonneg u; linarith)
    linarith

/-- The ratio of two values at a small distance. -/
lemma kk_ratio (u h : ℝ) : kk u ≤ Real.exp (|h| / 4) * kk (u + h) := by
  have h1 : Real.cosh ((u + h) / 4) ≤ Real.exp (|h| / 4) * Real.cosh (u / 4) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have a : Real.exp ((u + h) / 4) ≤ Real.exp (|h| / 4) * Real.exp (u / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [le_abs_self h])
    have b : Real.exp (-((u + h) / 4)) ≤ Real.exp (|h| / 4) * Real.exp (-(u / 4)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [neg_abs_le h])
    linarith
  rw [kk, kk, ← div_eq_mul_inv, le_div_iff₀ (Real.cosh_pos _), inv_mul_le_iff₀ (Real.cosh_pos _)]
  linarith

/-- The angle: a bounded primitive of `kk`. -/
noncomputable def an (u : ℝ) : ℝ := 8 * Real.arctan (Real.exp (u / 4)) - 4 * Real.pi

lemma d_an (u : ℝ) : HasDerivAt an (kk u) u := by
  have h := ((((hasDerivAt_id u).div_const 4).exp).arctan.const_mul 8).sub_const (4 * Real.pi)
  refine h.congr_deriv ?_
  have h2 := Real.exp_pos (u / 4)
  rw [kk, Real.cosh_eq, Real.exp_neg]
  simp only [id]
  field_simp; ring

lemma an_bd (u : ℝ) : -(16 : ℝ) ≤ an u ∧ an u ≤ 0 := by
  have h1 := Real.arctan_lt_pi_div_two (Real.exp (u / 4))
  have h2 := Real.arctan_pos.2 (Real.exp_pos (u / 4))
  have := Real.pi_lt_four
  constructor <;> unfold an <;> linarith

section Om

variable (e : ℕ → ℝ) (n : ℕ) (N : ℝ)

noncomputable def om (v : ℝ) : ℝ := ∑ ν ∈ range n, e ν * kk (v - (N - ν))
noncomputable def om1 (v : ℝ) : ℝ := ∑ ν ∈ range n, e ν * kk1 (v - (N - ν))
noncomputable def om2 (v : ℝ) : ℝ := ∑ ν ∈ range n, e ν * kk2 (v - (N - ν))
noncomputable def An (v : ℝ) : ℝ := ∑ ν ∈ range n, e ν * an (v - (N - ν))

variable {e n N}

lemma d_om (v : ℝ) : HasDerivAt (om e n N) (om1 e n N v) v :=
  HasDerivAt.fun_sum fun ν _ => ((d_kk _).comp_sub_const v (N - ν)).const_mul (e ν)

lemma d_om1 (v : ℝ) : HasDerivAt (om1 e n N) (om2 e n N v) v :=
  HasDerivAt.fun_sum fun ν _ => ((d_kk1 _).comp_sub_const v (N - ν)).const_mul (e ν)

lemma d_An (v : ℝ) : HasDerivAt (An e n N) (om e n N v) v :=
  HasDerivAt.fun_sum fun ν _ => ((d_an _).comp_sub_const v (N - ν)).const_mul (e ν)

variable (he : ∀ ν < n, 0 < e ν)
include he

lemma om_nonneg (v : ℝ) : 0 ≤ om e n N v :=
  sum_nonneg fun ν hν => mul_nonneg (he ν (Finset.mem_range.1 hν)).le (kk_pos _).le

lemma om_ge {ν : ℕ} (hν : ν < n) (v : ℝ) : e ν * kk (v - (N - ν)) ≤ om e n N v :=
  single_le_sum (f := fun ν : ℕ => e ν * kk (v - (N - ν))) (fun ν hν => mul_nonneg (he ν (Finset.mem_range.1 hν)).le (kk_pos _).le)
    (Finset.mem_range.2 hν)

lemma om1_le (v : ℝ) : |om1 e n N v| ≤ om e n N v / 4 := by
  rw [om, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν hν => ?_)
  have := he ν (Finset.mem_range.1 hν)
  rw [abs_mul, abs_of_pos this, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (kk1_le _) this.le

lemma om2_le (v : ℝ) : |om2 e n N v| ≤ om e n N v / 4 := by
  rw [om, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν hν => ?_)
  have := he ν (Finset.mem_range.1 hν)
  rw [abs_mul, abs_of_pos this, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (kk2_le _) this.le

lemma om_ratio (v h : ℝ) : om e n N v ≤ Real.exp (|h| / 4) * om e n N (v + h) := by
  rw [om, om, mul_sum]
  refine sum_le_sum fun ν hν => ?_
  have := mul_le_mul_of_nonneg_left (kk_ratio (v - (N - ν)) h) (he ν (Finset.mem_range.1 hν)).le
  rw [show v - (N - ν) + h = v + h - (N - ν) by ring] at this
  linarith

lemma An_bd (v : ℝ) : -(16 * ∑ ν ∈ range n, e ν) ≤ An e n N v ∧ An e n N v ≤ 0 := by
  constructor
  · rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun ν hν => ?_
    have := mul_le_mul_of_nonneg_left (an_bd (v - (N - ν))).1 (he ν (Finset.mem_range.1 hν)).le
    linarith
  · exact sum_nonpos fun ν hν => mul_nonpos_of_nonneg_of_nonpos (he ν (Finset.mem_range.1 hν)).le (an_bd _).2

end Om

/-- The sum of the values of `kk` at the points of a progression. -/
lemma sum_kk (n : ℕ) (v : ℝ) : ∑ ν ∈ range n, kk (v + ν) ≤ 40 := by
  have h1 : ∀ u : ℝ, kk u ≤ Real.exp (1 / 4) * (an (u + 1) - an u) := fun u => by
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope an kk (show u < u + 1 by linarith)
      (fun x _ => (d_an x).continuousAt.continuousWithinAt) (fun x _ => d_an x)
    rw [show u + 1 - u = 1 by ring, div_one] at h
    rw [← h]
    have h2 := kk_ratio u (c - u)
    rw [show u + (c - u) = c by ring] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (kk_pos c).le)
    rw [abs_of_nonneg (by linarith [hc.1])]; linarith [hc.2]
  calc _ ≤ ∑ ν ∈ range n, Real.exp (1 / 4) * (an (v + (ν + 1 : ℕ)) - an (v + ν)) := sum_le_sum fun ν _ => by
        have := h1 (v + ν)
        push_cast; rwa [← add_assoc]
    _ = Real.exp (1 / 4) * (an (v + n) - an (v + (0 : ℕ))) := by
        rw [← mul_sum, sum_range_sub (fun ν : ℕ => an (v + ν))]
    _ ≤ Real.exp (1 / 4) * 16 := by
        gcongr; linarith [(an_bd (v + n)).2, (an_bd (v + (0 : ℕ))).1]
    _ ≤ 40 := by
        have : Real.exp (1 / 4) ≤ 2 := by
          have h3 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          by_contra h; push Not at h
          have := pow_lt_pow_left₀ h (by norm_num) (show 4 ≠ 0 by norm_num)
          linarith [Real.exp_one_lt_d9]
        linarith

lemma alg1 {R q l x o o1 : ℝ} (hR : |R| ≤ 1 / 4) (hq : 0 < q) (hl : 5 ≤ l) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 16) (ho : 0 < o) (h1 : |o1| ≤ o / 4) :
    |-R * q + l * (x * q) + o1| ≤ l * q + o := by
  obtain ⟨a1, a2⟩ := abs_le.1 hR
  obtain ⟨b1, b2⟩ := abs_le.1 h1
  have c1 := mul_le_mul_of_nonneg_right a1 hq.le
  have c2 := mul_le_mul_of_nonneg_right a2 hq.le
  have c3 : l * (x * q) ≤ l * (1 / 16 * q) := by gcongr
  have c4 : 0 ≤ l * (x * q) := by positivity
  have c5 := mul_le_mul_of_nonneg_right hl hq.le
  rw [abs_le]; constructor <;> linarith

lemma alg2 {R S q l a b o o2 : ℝ} (hR : |R| ≤ 1 / 4) (hS : |S| ≤ 1 / 4) (hq : 0 < q) (hl : 5 ≤ l) (ha0 : 0 ≤ a) (ha : a * q ≤ 1 / 16)
    (hb0 : 0 ≤ b) (hb : b ≤ 3 * a) (ho : 0 < o) (h1 : |o2| ≤ o / 4) :
    |-(S - R ^ 2) * q + 2 * (-R * (a * q ^ 2)) + l * ((b - a) * q ^ 2 + 2 * a ^ 2 * q ^ 3) + o2| ≤ l * q + o := by
  obtain ⟨a1, a2⟩ := abs_le.1 hR
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  obtain ⟨b1, b2⟩ := abs_le.1 h1
  set x := a * q with hx
  have hx0 : 0 ≤ x := by positivity
  have hR2 : R ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg R]
  have c1 := mul_le_mul_of_nonneg_right s1 hq.le
  have c2 := mul_le_mul_of_nonneg_right s2 hq.le
  have c3 := mul_le_mul_of_nonneg_right hR2 hq.le
  have c4 := mul_nonneg (sq_nonneg R) hq.le
  have hxq : x * q ≤ 1 / 16 * q := by gcongr
  have hxq0 : 0 ≤ x * q := by positivity
  have c5 := mul_le_mul_of_nonneg_right a1 hxq0
  have c6 := mul_le_mul_of_nonneg_right a2 hxq0
  have c7 : (b - a) * q ^ 2 ≤ 2 * (x * q) := by rw [hx]; nlinarith [sq_nonneg q]
  have c8 : -(x * q) ≤ (b - a) * q ^ 2 := by rw [hx]; nlinarith [mul_nonneg hb0 (sq_nonneg q)]
  have c9 : 2 * a ^ 2 * q ^ 3 = 2 * (x * (x * q)) := by rw [hx]; ring
  have d1 : x * (x * q) ≤ 1 / 16 * (x * q) := by gcongr
  have d2 : 0 ≤ x * (x * q) := by positivity
  have d3 : (b - a) * q ^ 2 + 2 * a ^ 2 * q ^ 3 ≤ 3 / 16 * q := by rw [c9]; linarith
  have d4 : -(1 / 16 * q) ≤ (b - a) * q ^ 2 + 2 * a ^ 2 * q ^ 3 := by rw [c9]; linarith
  have e1 := mul_le_mul_of_nonneg_left d3 (by linarith : 0 ≤ l)
  have e2 := mul_le_mul_of_nonneg_left d4 (by linarith : 0 ≤ l)
  have e3 := mul_le_mul_of_nonneg_right hl hq.le
  have e4 : 2 * (-R * (a * q ^ 2)) = -2 * (R * (x * q)) := by rw [hx]; ring
  rw [e4, abs_le]; constructor <;> linarith

section Clk

variable (U : Mon d ξ) (K C₁ l₀ : ℝ) (e : ℕ → ℝ) (n : ℕ) (N : ℝ)

/-- The clock of the heat equation. -/
noncomputable def TT (t : ℝ) : ℝ := K - U.si t
noncomputable def lm (t : ℝ) : ℝ := l₀ - Real.log (om e n N (U.v t))
noncomputable def ZZ (t : ℝ) : ℝ := lm U l₀ e n N t * (TT U K t)⁻¹ + om e n N (U.v t)
noncomputable def pp (t : ℝ) : ℝ := C₁ * om e n N (U.v t)
noncomputable def Th (t : ℝ) : ℝ := Real.exp (-(C₁ * An e n N (U.v t)))

variable {U K C₁ l₀ e n N}

lemma d_TT (t : ℝ) : HasDerivAt (TT U K) (-(U.g t * U.La t)) t := (U.deriv_si t).const_sub K

noncomputable def clk {I : Set ℝ} (hC : 0 < C₁) (hl : 5 ≤ l₀) (he : ∀ ν < n, 0 < e ν) (hn : 0 < n)
    (hI : ∀ t ∈ I, U.η₁ ≤ t ∧ 0 < TT U K t ∧ 16 * U.La t ≤ TT U K t ∧ om e n N (U.v t) ≤ 1) :
    Heat.Clk U I (ZZ U K l₀ e n N) (pp U C₁ e n N) (Th U C₁ e n N) := by
  have ho : ∀ v, 0 < om e n N v := fun v =>
    lt_of_lt_of_le (mul_pos (he 0 hn) (kk_pos _)) (om_ge he hn v)
  have dv : ∀ t, HasDerivAt U.v (U.g t) t := U.deriv_v
  have dO : ∀ t, HasDerivAt (fun t => om e n N (U.v t)) (U.g t * om1 e n N (U.v t)) t := fun t =>
    ((d_om _).comp t (dv t)).congr_deriv (mul_comm _ _)
  have dO1 : ∀ t, HasDerivAt (fun t => om1 e n N (U.v t)) (U.g t * om2 e n N (U.v t)) t := fun t =>
    ((d_om1 _).comp t (dv t)).congr_deriv (mul_comm _ _)
  have dq : ∀ t ∈ I, HasDerivAt (fun t => (TT U K t)⁻¹) (U.g t * (U.La t * (TT U K t)⁻¹ ^ 2)) t := fun t ht => by
    refine ((d_TT t).inv (hI t ht).2.1.ne').congr_deriv ?_
    field_simp
  have dl : ∀ t, HasDerivAt (lm U l₀ e n N) (U.g t * -(om1 e n N (U.v t) * (om e n N (U.v t))⁻¹)) t := fun t => by
    refine (((dO t).log (ho _).ne').const_sub l₀).congr_deriv ?_
    field_simp
  have dm1 : ∀ t, HasDerivAt (fun t => -(om1 e n N (U.v t) * (om e n N (U.v t))⁻¹))
      (U.g t * -(om2 e n N (U.v t) * (om e n N (U.v t))⁻¹ - (om1 e n N (U.v t) * (om e n N (U.v t))⁻¹) ^ 2)) t := fun t => by
    have h0 := (ho (U.v t)).ne'
    refine (((dO1 t).fun_mul ((dO t).inv h0)).fun_neg).congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp; ring
  have r1 : ∀ t, |om1 e n N (U.v t) * (om e n N (U.v t))⁻¹| ≤ 1 / 4 := fun t => by
    rw [← div_eq_mul_inv, abs_div, abs_of_pos (ho _), div_le_iff₀ (ho _)]
    linarith [om1_le he (N := N) (U.v t)]
  have r2 : ∀ t, |om2 e n N (U.v t) * (om e n N (U.v t))⁻¹| ≤ 1 / 4 := fun t => by
    rw [← div_eq_mul_inv, abs_div, abs_of_pos (ho _), div_le_iff₀ (ho _)]
    linarith [om2_le he (N := N) (U.v t)]
  have hl5 : ∀ t ∈ I, 5 ≤ lm U l₀ e n N t := fun t ht => by
    have := Real.log_nonpos (ho (U.v t)).le (hI t ht).2.2.2
    unfold lm; linarith
  have hq : ∀ t ∈ I, 0 < (TT U K t)⁻¹ := fun t ht => inv_pos.2 (hI t ht).2.1
  have hr : ∀ t ∈ I, 0 ≤ U.La t * (TT U K t)⁻¹ ∧ U.La t * (TT U K t)⁻¹ ≤ 1 / 16 := fun t ht => by
    refine ⟨mul_nonneg (U.La_pos (hI t ht).1).le (hq t ht).le, ?_⟩
    rw [← div_eq_mul_inv, div_le_iff₀ (hI t ht).2.1]; linarith [(hI t ht).2.2.1]
  refine {
    Z1 := fun t => -(om1 e n N (U.v t) * (om e n N (U.v t))⁻¹) * (TT U K t)⁻¹ + lm U l₀ e n N t * (U.La t * (TT U K t)⁻¹ ^ 2) + om1 e n N (U.v t)
    Z2 := fun t => -(om2 e n N (U.v t) * (om e n N (U.v t))⁻¹ - (om1 e n N (U.v t) * (om e n N (U.v t))⁻¹) ^ 2) * (TT U K t)⁻¹ +
      2 * (-(om1 e n N (U.v t) * (om e n N (U.v t))⁻¹) * (U.La t * (TT U K t)⁻¹ ^ 2)) +
      lm U l₀ e n N t * ((U.el t - U.La t) * (TT U K t)⁻¹ ^ 2 + 2 * U.La t ^ 2 * (TT U K t)⁻¹ ^ 3) + om2 e n N (U.v t)
    p1 := fun t => C₁ * om1 e n N (U.v t)
    p2 := fun t => C₁ * om2 e n N (U.v t)
    dZ := fun t ht => ?_
    dZ1 := fun t ht => ?_
    dp := fun t _ => ((dO t).const_mul C₁).congr_deriv (by ring)
    dp1 := fun t _ => ((dO1 t).const_mul C₁).congr_deriv (by ring)
    dΘ := fun t _ => ?_
    Z0 := fun t ht => ?_
    p0 := fun t _ => mul_pos hC (ho _)
    Θ0 := fun t _ => Real.exp_pos _
    bZ1 := fun t ht => ?_
    bZ2 := fun t ht => ?_
    bp1 := fun t ht => ?_
    bp2 := fun t ht => ?_ }
  · refine (((dl t).fun_mul (dq t ht)).fun_add (dO t)).congr_deriv ?_
    ring
  · have h1 := (dm1 t).fun_mul (dq t ht)
    have h2 := (dl t).fun_mul ((U.deriv_La t).fun_mul ((dq t ht).fun_pow 2))
    refine ((h1.fun_add h2).fun_add (dO1 t)).congr_deriv ?_
    push_cast; ring
  · refine ((((d_An _).comp t (dv t)).const_mul C₁).fun_neg.exp).congr_deriv ?_
    simp only [pp, Th, Function.comp]; ring
  · have := mul_pos (lt_of_lt_of_le (by norm_num) (hl5 t ht)) (hq t ht)
    have := ho (U.v t)
    unfold ZZ; linarith
  · have := alg1 (r1 t) (hq t ht) (hl5 t ht) (hr t ht).1 (hr t ht).2 (ho (U.v t)) (om1_le he (N := N) (U.v t))
    rw [show U.La t * (TT U K t)⁻¹ * (TT U K t)⁻¹ = U.La t * (TT U K t)⁻¹ ^ 2 by ring] at this
    exact this
  · exact alg2 (r1 t) (r2 t) (hq t ht) (hl5 t ht) (U.La_pos (hI t ht).1).le (hr t ht).2 (U.el_pos t).le (U.el_le_La (hI t ht).1)
      (ho (U.v t)) (om2_le he (N := N) (U.v t))
  all_goals
    have h1 : 0 ≤ U.La t * ZZ U K l₀ e n N t := by
      have := mul_pos (lt_of_lt_of_le (by norm_num) (hl5 t ht)) (hq t ht)
      have := ho (U.v t)
      exact mul_nonneg (U.La_pos (hI t ht).1).le (by unfold ZZ; linarith)
    have h2 := mul_pos hC (ho (U.v t))
    rw [abs_mul, abs_of_pos hC]
    unfold pp
  · have := mul_le_mul_of_nonneg_left (om1_le he (N := N) (U.v t)) hC.le
    linarith
  · have := mul_le_mul_of_nonneg_left (om2_le he (N := N) (U.v t)) hC.le
    linarith

end Clk

end UniverseBirth.Sel
