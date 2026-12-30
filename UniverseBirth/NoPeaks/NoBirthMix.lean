/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthJet

/-!
# A solution of the heat equation with a heavy tail

A sum of Gaussian functions, with the weight `w ν` at the width `s ν` and a geometric tail for each `ν`. At the
time `T`, close to `s ν₀`, the relative derivatives cost `√((1 + log (1 / w ν₀)) / T)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped RealInnerProductSpace

namespace UniverseBirth.Jt

open JMix Mix

variable {d : ℕ}

lemma norm_iteratedFDeriv_gauss6 {T : ℝ} (hT : 0 < T) (x : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : i ≤ 6) :
    ‖iteratedFDeriv ℝ i (gauss T) x‖ ≤ 720 * √((1 + ‖x‖ ^ 2 / T) / T) ^ i * gauss T x := by
  set q := √((1 + ‖x‖ ^ 2 / T) / T)
  have hq2 : q ^ 2 = (1 + ‖x‖ ^ 2 / T) / T := Real.sq_sqrt (by positivity)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y => (-(1 / (4 * T))) • ‖y‖ ^ 2
  have hf : ContDiff ℝ 6 f := (contDiff_norm_sq ℝ).const_smul _
  have hg : (gauss T : EuclideanSpace ℝ (Fin d) → ℝ) = T ^ (-(d : ℝ) / 2) • (Real.exp ∘ f) := by
    funext y
    simp only [gauss, f, Pi.smul_apply, Function.comp, smul_eq_mul]
    congr 2; ring
  have hnf : ∀ j, ‖iteratedFDeriv ℝ j f x‖
      = 1 / (4 * T) * ‖iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2) x‖ := fun j => by
    rw [iteratedFDeriv_const_smul_apply' (contDiff_norm_sq ℝ).contDiffAt, norm_smul, norm_neg,
      Real.norm_of_nonneg (by positivity)]
  obtain ⟨h1, h2, h3⟩ := norm_iteratedFDeriv_sq x
  have hD : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j f x‖ ≤ q ^ j := by
    intro j hj _
    rw [hnf]
    rcases (by omega : j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | hj
    · rw [pow_one]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (Real.le_sqrt_of_sq_le ?_)
      have : (1 / (4 * T) * (2 * ‖x‖)) ^ 2 = ‖x‖ ^ 2 / T / T / 4 := by field_simp; ring
      rw [this, add_div]
      have : 0 ≤ ‖x‖ ^ 2 / T / T := by positivity
      have : 0 < 1 / T := by positivity
      linarith
    · refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      rw [hq2, add_div]
      have : 0 ≤ ‖x‖ ^ 2 / T / T := by positivity
      have : 0 < 1 / T := by positivity
      have : 1 / (4 * T) * 2 = 1 / T / 2 := by field_simp; ring
      linarith
    · rw [h3 j hj, mul_zero]; positivity
  have key := norm_iteratedFDeriv_comp_le (n := i) (N := 6) Real.contDiff_exp hf
    (by exact_mod_cast hi) x (C := Real.exp (f x)) (D := q) (fun j _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_of_nonneg (Real.exp_pos _).le]) hD
  have hp := Real.rpow_pos_of_pos hT (-(d : ℝ) / 2)
  rw [hg, iteratedFDeriv_const_smul_apply ((Real.contDiff_exp.comp hf).of_le
    (by exact_mod_cast hi)).contDiffAt, norm_smul, Real.norm_of_nonneg hp.le]
  have hfac : ((i.factorial : ℕ) : ℝ) ≤ 720 := by
    exact_mod_cast (Nat.factorial_le hi)
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
  calc _ ≤ T ^ (-(d : ℝ) / 2) * (720 * Real.exp (f x) * q ^ i) := by
        refine mul_le_mul_of_nonneg_left (key.trans ?_) hp.le
        gcongr
    _ = _ := by ring

lemma cube_le_exp {r : ℝ} (hr : 0 ≤ r) : (1 + r) ^ 3 ≤ 48 ^ 3 * Real.exp (r / 16) := by
  have h := Real.add_one_le_exp (r / 48)
  have e : Real.exp (r / 16) = Real.exp (r / 48) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 3

lemma width6 {T Z r l : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hl : 1 ≤ l) (hZ : l / T ≤ Z) {i : ℕ} (hi : i ≤ 6) :
    √((1 + r) / T) ^ i ≤ (1 + r) ^ 3 * √Z ^ i ∧ (1 + r ≤ 16 * l → √((1 + r) / T) ^ i ≤ 4096 * √Z ^ i) := by
  have hZ1 : 1 / T ≤ Z := (by gcongr : 1 / T ≤ l / T).trans hZ
  have h1 : (1 : ℝ) ≤ √(1 + r) := Real.one_le_sqrt.2 (by linarith)
  constructor
  · have h2 : √((1 + r) / T) ≤ √(1 + r) * √Z := by
      rw [← Real.sqrt_mul (by linarith), ← mul_one_div]
      exact Real.sqrt_le_sqrt (by gcongr)
    calc _ ≤ (√(1 + r) * √Z) ^ i := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 i
      _ = √(1 + r) ^ i * √Z ^ i := mul_pow _ _ _
      _ ≤ √(1 + r) ^ 6 * √Z ^ i := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hi) (by positivity)
      _ = (√(1 + r) ^ 2) ^ 3 * √Z ^ i := by ring
      _ = _ := by rw [Real.sq_sqrt (by linarith)]
  · intro h
    have h2 : √((1 + r) / T) ≤ 4 * √Z := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt ((by positivity : 0 ≤ 1 / T).trans hZ1)]
      calc _ ≤ 16 * l / T := by gcongr
        _ = 16 * (l / T) := by ring
        _ ≤ _ := by linarith
    calc _ ≤ (4 * √Z) ^ i := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 i
      _ = 4 ^ i * √Z ^ i := mul_pow _ _ _
      _ ≤ 4 ^ 6 * √Z ^ i := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
      _ = _ := by norm_num

/-- Far away, a Gaussian function against a wider one, or against its maximum. -/
lemma far6 {T T' ρ l : ℝ} (hT : 0 < T) (h4 : 4 * T ≤ T') (hρ : T' ≤ ρ * T) (x : EuclideanSpace ℝ (Fin d))
    (hl : 16 * l ≤ ‖x‖ ^ 2 / T) :
    (1 + ‖x‖ ^ 2 / T) ^ 3 * gauss T x ≤ 48 ^ 3 * ρ ^ ((d : ℝ) / 2) * Real.exp (-l) * gauss T' x := by
  set r := ‖x‖ ^ 2 / T
  have hr : 0 ≤ r := by positivity
  have hT' : 0 < T' := by linarith
  have hρ0 : 0 < ρ := by
    by_contra h; push Not at h; nlinarith
  have h1 : T ^ (-(d : ℝ) / 2) ≤ ρ ^ ((d : ℝ) / 2) * T' ^ (-(d : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hT.le, Real.rpow_neg hT'.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hT' _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos hT _), mul_comm,
      ← Real.mul_rpow hρ0.le hT.le]
    exact Real.rpow_le_rpow hT'.le hρ (by positivity)
  have e1 : ‖x‖ ^ 2 / (4 * T) = r / 4 := by simp only [r]; field_simp
  have e2 : ‖x‖ ^ 2 / (4 * T') ≤ r / 16 := by
    simp only [r]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have h2 : (1 + r) ^ 3 * Real.exp (-(‖x‖ ^ 2 / (4 * T)))
      ≤ 48 ^ 3 * Real.exp (-l) * Real.exp (-(‖x‖ ^ 2 / (4 * T'))) := by
    calc _ ≤ 48 ^ 3 * Real.exp (r / 16) * Real.exp (-(‖x‖ ^ 2 / (4 * T))) :=
          mul_le_mul_of_nonneg_right (cube_le_exp hr) (Real.exp_pos _).le
      _ = 48 ^ 3 * Real.exp (r / 16 + -(r / 4)) := by rw [mul_assoc, ← Real.exp_add, e1]
      _ ≤ 48 ^ 3 * Real.exp (-l + -(‖x‖ ^ 2 / (4 * T'))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
      _ = _ := by rw [Real.exp_add]; ring
  unfold gauss
  calc _ = T ^ (-(d : ℝ) / 2) * ((1 + r) ^ 3 * Real.exp (-(‖x‖ ^ 2 / (4 * T)))) := by ring
    _ ≤ (ρ ^ ((d : ℝ) / 2) * T' ^ (-(d : ℝ) / 2)) *
        (48 ^ 3 * Real.exp (-l) * Real.exp (-(‖x‖ ^ 2 / (4 * T')))) :=
      mul_le_mul h1 h2 (by positivity) (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hT' _).le)
    _ = _ := by ring

lemma top6 {T : ℝ} (hT : 0 < T) (x : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖x‖ ^ 2 / T) ^ 3 * gauss T x ≤ 48 ^ 3 * T ^ (-(d : ℝ) / 2) := by
  set r := ‖x‖ ^ 2 / T
  have hr : 0 ≤ r := by positivity
  have e1 : ‖x‖ ^ 2 / (4 * T) = r / 4 := by simp only [r]; field_simp
  unfold gauss
  rw [e1]
  have h1 : (1 + r) ^ 3 * Real.exp (-(r / 4)) ≤ 48 ^ 3 := by
    calc _ ≤ 48 ^ 3 * Real.exp (r / 16) * Real.exp (-(r / 4)) := mul_le_mul_of_nonneg_right (cube_le_exp hr) (Real.exp_pos _).le
      _ = 48 ^ 3 * Real.exp (r / 16 + -(r / 4)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ 48 ^ 3 * 1 := by gcongr; exact Real.exp_le_one_iff.2 (by linarith)
      _ = _ := mul_one _
  have := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hT (-(d : ℝ) / 2)).le
  linarith

/-- The sum for one center. -/
noncomputable def G1 (w s : ℕ → ℝ) (n I : ℕ) (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ ν ∈ range n, w ν * mix (s ν) I T x

/-- What the last two terms of each tail can cost. -/
noncomputable def fl (d : ℕ) (w s : ℕ → ℝ) (n I : ℕ) : ℝ :=
  ∑ ν ∈ range n, w ν * ∑ i ∈ range I, if I ≤ i + 2 then (1 / 4) ^ i * (4 ^ i * s ν) ^ (-(d : ℝ) / 2) else 0

theorem G1_bd (d : ℕ) {W : ℝ} (hW : 0 ≤ W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {w s : ℕ → ℝ} {n I ν₀ : ℕ} {T Z l : ℝ}, 0 < T → (∀ ν < n, 0 < w ν ∧ 0 < s ν) →
    ∑ ν ∈ range n, w ν ≤ W → ν₀ < n → 3 ≤ I → T ≤ s ν₀ → s ν₀ ≤ 2 * T → 3 ≤ l → Real.exp (-l) ≤ w ν₀ / 16 → (1 + l) / T ≤ Z →
    ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ i ≤ 6,
      ‖iteratedFDeriv ℝ i (G1 w s n I T) x‖ ≤ C * √Z ^ i * (G1 w s n I T x + fl d w s n I) := by
  set R : ℝ := 48 ^ 3 * 33 ^ ((d : ℝ) / 2) with hR
  have hR0 : 48 ^ 3 ≤ R := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) (by positivity))
  refine ⟨720 * (4096 + R * 1 + R * (2 * W) + 48 ^ 3), by positivity, ?_⟩
  intro w s n I ν₀ T Z l hT hw hws hν hI hs1 hs2 hl hlw hZ x i hi
  have hZ' : 0 ≤ √Z ^ i := by positivity
  set t : ℕ × ℕ → ℝ := fun j => T + 4 ^ j.2 * s j.1 with ht
  set c : ℕ × ℕ → ℝ := fun j => w j.1 * (1 / 4) ^ j.2 with hc
  set J := range n ×ˢ range I with hJ
  have hJm : ∀ j ∈ J, j.1 < n ∧ j.2 < I := fun j hj => by simpa [hJ] using hj
  have hc0 : ∀ j ∈ J, 0 < c j := fun j hj => mul_pos (hw _ (hJm j hj).1).1 (by positivity)
  have hs0 : ∀ j ∈ J, 0 < 4 ^ j.2 * s j.1 := fun j hj => mul_pos (by positivity) (hw _ (hJm j hj).1).2
  have ht0 : ∀ j ∈ J, 0 < t j := fun j hj => add_pos hT (hs0 j hj)
  have eG : G1 w s n I T = fun y : EuclideanSpace ℝ (Fin d) => ∑ j ∈ J, c j • gauss (t j) y := by
    funext y
    simp only [G1, mix, hJ, sum_product, mul_sum, hc, ht, smul_eq_mul, mul_assoc]
  have hg0 : ∀ j ∈ J, 0 < c j * gauss (t j) x := fun j hj => mul_pos (hc0 j hj) (gauss_pos (ht0 j hj) x)
  have hGe : G1 w s n I T x = ∑ j ∈ J, c j * gauss (t j) x := by rw [eG]; rfl
  let r : ℕ × ℕ → ℝ := fun j => ‖x‖ ^ 2 / t j
  have hr0 : ∀ j ∈ J, 0 ≤ r j := fun j hj => div_nonneg (sq_nonneg _) (ht0 j hj).le
  have hZt : ∀ j ∈ J, (1 + l) / t j ≤ Z := fun j hj =>
    (div_le_div_of_nonneg_left (by linarith) hT (by have := hs0 j hj; simp only [ht]; linarith)).trans hZ
  -- the four kinds of terms
  let a₁ : ℕ × ℕ → ℝ := fun j => 4096 * (c j * gauss (t j) x)
  let a₂ : ℕ × ℕ → ℝ := fun j => if j.2 + 2 < I then R * (c (j.1, j.2 + 2) * gauss (t (j.1, j.2 + 2)) x) else 0
  let a₃ : ℕ × ℕ → ℝ := fun j => R * (c j * (c (ν₀, 2) * gauss (t (ν₀, 2)) x))
  let a₄ : ℕ × ℕ → ℝ := fun j => if I ≤ j.2 + 2 then 48 ^ 3 * (c j * (4 ^ j.2 * s j.1) ^ (-(d : ℝ) / 2)) else 0
  have hk : (ν₀, 2) ∈ J := by simp [hJ, hν]; omega
  have p1 : ∀ j ∈ J, 0 ≤ a₁ j := fun j hj => mul_nonneg (by norm_num) (hg0 j hj).le
  have p2 : ∀ j ∈ J, 0 ≤ a₂ j := fun j hj => by
    simp only [a₂]; split_ifs with h
    · exact mul_nonneg (by positivity) (hg0 (j.1, j.2 + 2) (by have := hJm j hj; simp [hJ]; omega)).le
    · exact le_rfl
  have p3 : ∀ j ∈ J, 0 ≤ a₃ j := fun j hj => mul_nonneg (by positivity) (mul_nonneg (hc0 j hj).le (hg0 _ hk).le)
  have p4 : ∀ j ∈ J, 0 ≤ a₄ j := fun j hj => by
    simp only [a₄]; split_ifs with h
    · exact mul_nonneg (by norm_num) (mul_nonneg (hc0 j hj).le (Real.rpow_nonneg (hs0 j hj).le _))
    · exact le_rfl
  have key : ∀ j ∈ J, c j * (√((1 + r j) / t j) ^ i * gauss (t j) x) ≤ √Z ^ i * (a₁ j + a₂ j + a₃ j + a₄ j) := by
    intro j hj
    have hcj := hc0 j hj
    have hgj := gauss_pos (ht0 j hj) x
    obtain ⟨w1, w2⟩ := width6 (ht0 j hj) (hr0 j hj) (by linarith : 1 ≤ 1 + l) (hZt j hj) hi
    have fin : ∀ a : ℝ, c j * ((1 + r j) ^ 3 * gauss (t j) x) ≤ a → c j * (√((1 + r j) / t j) ^ i * gauss (t j) x) ≤ √Z ^ i * a := fun a ha => by
      calc _ ≤ c j * ((1 + r j) ^ 3 * √Z ^ i * gauss (t j) x) := by gcongr
        _ = √Z ^ i * (c j * ((1 + r j) ^ 3 * gauss (t j) x)) := by ring
        _ ≤ _ := by gcongr
    rcases le_or_gt (1 + r j) (16 * (1 + l)) with h | h
    · calc _ ≤ c j * (4096 * √Z ^ i * gauss (t j) x) := by gcongr; exact w2 h
        _ = √Z ^ i * a₁ j := by simp only [a₁]; ring
        _ ≤ _ := by gcongr; linarith [p2 j hj, p3 j hj, p4 j hj]
    · have hfar : 16 * l ≤ ‖x‖ ^ 2 / t j := by change 16 * l ≤ r j; linarith
      refine fin _ ?_
      rcases le_or_gt I (j.2 + 2) with h2 | h2
      · have : c j * ((1 + r j) ^ 3 * gauss (t j) x) ≤ a₄ j := by
          simp only [a₄, if_pos h2]
          have h3 := top6 (ht0 j hj) x
          have h4 : t j ^ (-(d : ℝ) / 2) ≤ (4 ^ j.2 * s j.1) ^ (-(d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (hs0 j hj) (by simp only [ht]; linarith) (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                                                                                     linarith)
          calc _ ≤ c j * (48 ^ 3 * (4 ^ j.2 * s j.1) ^ (-(d : ℝ) / 2)) := by
                exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))) hcj.le
            _ = _ := by ring
        linarith [p1 j hj, p2 j hj, p3 j hj]
      · rcases le_or_gt (4 ^ j.2 * s j.1) T with h3 | h3
        · have hb := far6 (T' := t (ν₀, 2)) (ρ := 33) (ht0 j hj) (by simp only [ht]; norm_num; linarith)
            (by simp only [ht]; norm_num; linarith [hs0 j hj]) x hfar
          have : c j * ((1 + r j) ^ 3 * gauss (t j) x) ≤ a₃ j := by
            have h5 : Real.exp (-l) ≤ c (ν₀, 2) := hlw.trans (by simp only [hc]; norm_num; linarith)
            have h6 := gauss_pos (ht0 _ hk) x
            calc _ ≤ c j * (R * Real.exp (-l) * gauss (t (ν₀, 2)) x) := by gcongr
              _ ≤ c j * (R * c (ν₀, 2) * gauss (t (ν₀, 2)) x) := by gcongr
              _ = _ := by simp only [a₃]; ring
          linarith [p1 j hj, p2 j hj, p4 j hj]
        · have e4 : t (j.1, j.2 + 2) = T + 16 * (4 ^ j.2 * s j.1) := by simp only [ht]; ring
          have hb := far6 (T' := t (j.1, j.2 + 2)) (ρ := 33) (ht0 j hj) (by rw [e4]; simp only [ht]; linarith)
            (by rw [e4]; simp only [ht]; linarith [hs0 j hj]) x hfar
          have hm : (j.1, j.2 + 2) ∈ J := by have := hJm j hj; simp [hJ]; omega
          have : c j * ((1 + r j) ^ 3 * gauss (t j) x) ≤ a₂ j := by
            have h5 : c j * Real.exp (-l) ≤ c (j.1, j.2 + 2) := by
              have : Real.exp (-l) ≤ 1 / 16 := by
                have h7 : Real.exp (-l) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
                have h8 : (16 : ℝ) ≤ Real.exp 3 := by
                  have := Real.exp_one_gt_d9
                  calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
                    _ ≤ Real.exp 1 ^ 3 := by gcongr; linarith
                    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
                refine h7.trans ?_
                rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; exact h8
              have e5 : c (j.1, j.2 + 2) = c j * (1 / 16) := by simp only [hc]; ring
              rw [e5]; gcongr
            have h6 := gauss_pos (ht0 _ hm) x
            simp only [a₂, if_pos h2]
            calc _ ≤ c j * (R * Real.exp (-l) * gauss (t (j.1, j.2 + 2)) x) := by gcongr
              _ = R * (c j * Real.exp (-l) * gauss (t (j.1, j.2 + 2)) x) := by ring
              _ ≤ _ := by gcongr
          linarith [p1 j hj, p3 j hj, p4 j hj]
  -- the sums
  have s1 : ∑ j ∈ J, a₁ j = 4096 * G1 w s n I T x := by rw [hGe, mul_sum]
  have hG0 : 0 ≤ G1 w s n I T x := by rw [hGe]; exact sum_nonneg fun j hj => (hg0 j hj).le
  have s2 : ∑ j ∈ J, a₂ j ≤ R * G1 w s n I T x := by
    rw [hGe, mul_sum, ← sum_filter]
    have hinj : Set.InjOn (fun j : ℕ × ℕ => (j.1, j.2 + 2)) (J.filter fun j => j.2 + 2 < I : Finset (ℕ × ℕ)) := by
      rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h; simp at h ⊢; exact h
    rw [← sum_image (f := fun j => R * (c j * gauss (t j) x)) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ => mul_nonneg (by positivity) (hg0 j hj).le
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
    have := hJm k (Finset.mem_filter.1 hk).1
    have := (Finset.mem_filter.1 hk).2
    simp [hJ]; omega
  have s3 : ∑ j ∈ J, a₃ j ≤ R * (2 * W) * G1 w s n I T x := by
    have h1 : ∑ j ∈ J, c j ≤ 2 * W := by
      simp only [hJ, hc, sum_product, ← mul_sum]
      have h2 : ∑ i ∈ range I, (1 / 4 : ℝ) ^ i ≤ 2 := by
        rw [geom_sum_eq (by norm_num) I]
        have : (0 : ℝ) < (1 / 4) ^ I := by positivity
        rw [div_le_iff_of_neg (by norm_num)]; linarith
      rw [← sum_mul]
      have h3 : 0 ≤ ∑ ν ∈ range n, w ν := sum_nonneg fun ν hν => (hw ν (Finset.mem_range.1 hν)).1.le
      calc _ ≤ (∑ ν ∈ range n, w ν) * 2 := by gcongr
        _ ≤ _ := by linarith
    have h2 : c (ν₀, 2) * gauss (t (ν₀, 2)) x ≤ G1 w s n I T x := by
      rw [hGe]; exact single_le_sum (f := fun j => c j * gauss (t j) x) (fun j hj => (hg0 j hj).le) hk
    simp only [a₃]
    rw [← mul_sum, ← sum_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hg0 _ hk).le (by positivity)) (by positivity : 0 ≤ R)).trans (le_of_eq (by ring))
  have s4 : ∑ j ∈ J, a₄ j = 48 ^ 3 * fl d w s n I := by
    simp only [a₄, hJ, sum_product, fl, mul_sum, hc]
    refine sum_congr rfl fun ν _ => sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hfl : 0 ≤ fl d w s n I := by
    have := sum_nonneg p4; rw [s4] at this; linarith
  have hd : iteratedFDeriv ℝ i (G1 w s n I T) x = ∑ j ∈ J, c j • iteratedFDeriv ℝ i (gauss (t j)) x := by
    rw [eG, iteratedFDeriv_fun_sum_apply fun j _ => ((contDiff_gauss _).const_smul _).contDiffAt]
    exact sum_congr rfl fun j _ => iteratedFDeriv_const_smul_apply' (contDiff_gauss _).contDiffAt
  rw [hd]
  calc _ ≤ ∑ j ∈ J, ‖c j • iteratedFDeriv ℝ i (gauss (t j)) x‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, 720 * (√Z ^ i * (a₁ j + a₂ j + a₃ j + a₄ j)) := sum_le_sum fun j hj => by
        rw [norm_smul, Real.norm_of_nonneg (hc0 j hj).le]
        calc _ ≤ c j * (720 * √((1 + ‖x‖ ^ 2 / t j) / t j) ^ i * gauss (t j) x) :=
              mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_gauss6 (ht0 j hj) x hi) (hc0 j hj).le
          _ = 720 * (c j * (√((1 + r j) / t j) ^ i * gauss (t j) x)) := by simp only [r]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (key j hj) (by norm_num)
    _ = 720 * (√Z ^ i * (∑ j ∈ J, a₁ j + ∑ j ∈ J, a₂ j + ∑ j ∈ J, a₃ j + ∑ j ∈ J, a₄ j)) := by
        rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    _ ≤ 720 * (√Z ^ i * ((4096 + R * 1 + R * (2 * W) + 48 ^ 3) * (G1 w s n I T x + fl d w s n I))) := by
        gcongr
        rw [s1, s4]
        have : 0 ≤ (4096 + R * 1 + R * (2 * W)) * fl d w s n I := by positivity
        have : 0 ≤ (48 : ℝ) ^ 3 * G1 w s n I T x := by positivity
        linarith
    _ = _ := by ring

end UniverseBirth.Jt
