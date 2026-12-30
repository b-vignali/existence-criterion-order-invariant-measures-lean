/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.RadialSupersolution

/-!
# The profile in space of the explicit barrier

`q x = (1 + |x|²)^{-(d+1)} + e^{√(1 + |x|²) - r}`. The first two derivatives are at most a multiple of `q`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ}

/-- A positive function whose first two derivatives are at most `K` times itself. -/
structure Prof (K : ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : Prop where
  pos : ∀ x, 0 < q x
  dq : ∀ x, HasFDerivAt q (innerSL ℝ (G x)) x
  dG : ∀ x, HasFDerivAt G (L x) x
  hG : ∀ x, ‖G x‖ ≤ K * q x
  hL : ∀ x, ‖L x‖ ≤ K * q x

namespace Prof

variable {K : ℝ} {q q' : EuclideanSpace ℝ (Fin d) → ℝ} {G G' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {L L' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

lemma add (h : Prof K q G L) (h' : Prof K q' G' L') :
    Prof K (fun x => q x + q' x) (fun x => G x + G' x) (fun x => L x + L' x) where
  pos x := add_pos (h.pos x) (h'.pos x)
  dq x := ((h.dq x).add (h'.dq x)).congr_fderiv (by ext w; simp [inner_add_left])
  dG x := (h.dG x).add (h'.dG x)
  hG x := (norm_add_le _ _).trans (by linarith [h.hG x, h'.hG x])
  hL x := (norm_add_le _ _).trans (by linarith [h.hL x, h'.hL x])

/-- The gradient of the logarithm. -/
noncomputable def kk (q : EuclideanSpace ℝ (Fin d) → ℝ) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (q x)⁻¹ • G x

/-- The Hessian of the logarithm. -/
noncomputable def HH (q : EuclideanSpace ℝ (Fin d) → ℝ) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (q x)⁻¹ • L x - proj (kk q G x)

variable (h : Prof K q G L)
include h

lemma smul_kk (x) : q x • kk q G x = G x := by
  rw [kk, smul_smul, mul_inv_cancel₀ (h.pos x).ne', one_smul]

lemma kk_le (x) : ‖kk q G x‖ ≤ K := by
  have := h.pos x
  rw [kk, norm_smul, Real.norm_of_nonneg (inv_pos.2 this).le, inv_mul_le_iff₀ this, mul_comm]
  exact h.hG x

lemma HH_le (x) : ‖HH q G L x‖ ≤ K + K ^ 2 := by
  have := h.pos x
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_proj_le _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (h.kk_le x) 2)))
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 this).le, inv_mul_le_iff₀ this, mul_comm]
  exact h.hL x

lemma dkk (x) : HasFDerivAt (kk q G) (HH q G L x) x := by
  have hq := (h.pos x).ne'
  have h1 := ((hasDerivAt_inv hq).comp_hasFDerivAt x (h.dq x)).smul (h.dG x)
  refine h1.congr_fderiv ?_
  ext w i
  simp only [HH, kk, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, proj_apply, innerSL_apply_apply, real_inner_smul_left, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

lemma kk_lip (x y) : ‖kk q G x - kk q G y‖ ≤ (K + K ^ 2) * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := univ)
    (fun x _ => (h.dkk x).hasFDerivWithinAt) (fun x _ => h.HH_le x) convex_univ (mem_univ y) (mem_univ x)

omit h

/-- A radial profile. -/
lemma of_rad {φ φ₁ φ₂ : ℝ → ℝ} (hK : 0 ≤ K) (hφ : ∀ u, 0 ≤ u → HasDerivAt φ (φ₁ u) u)
    (hφ₁ : ∀ u, 0 ≤ u → HasDerivAt φ₁ (φ₂ u) u) (h1 : ∀ u, 0 ≤ u → 4 * φ₁ u ^ 2 * u ≤ K ^ 2)
    (h2 : ∀ u, 0 ≤ u → 2 * |φ₁ u| + (4 * φ₁ u ^ 2 + 4 * |φ₂ u|) * u ≤ K) :
    Prof K (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (φ (‖x‖ ^ 2)))
      (fun x => (2 * φ₁ (‖x‖ ^ 2) * Real.exp (φ (‖x‖ ^ 2))) • x)
      (fun x => (2 * φ₁ (‖x‖ ^ 2) * Real.exp (φ (‖x‖ ^ 2))) • ContinuousLinearMap.id ℝ _ +
        ((4 * φ₁ (‖x‖ ^ 2) ^ 2 + 4 * φ₂ (‖x‖ ^ 2)) * Real.exp (φ (‖x‖ ^ 2))) • proj x) := by
  have hs : ∀ x : EuclideanSpace ℝ (Fin d), HasFDerivAt (fun x => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := fun x => by
    refine (hasFDerivAt_id x).norm_sq.congr_fderiv ?_
    ext w; simp
  have hq : ∀ x : EuclideanSpace ℝ (Fin d), HasFDerivAt (fun x => Real.exp (φ (‖x‖ ^ 2)))
      (innerSL ℝ ((2 * φ₁ (‖x‖ ^ 2) * Real.exp (φ (‖x‖ ^ 2))) • x)) x := fun x => by
    refine (((hφ _ (sq_nonneg _)).comp_hasFDerivAt x (hs x)).exp).congr_fderiv ?_
    ext w; simp [real_inner_smul_left]; ring
  refine ⟨fun x => Real.exp_pos _, hq, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have a1 := (((hφ₁ _ (sq_nonneg _)).comp_hasFDerivAt x (hs x)).const_mul 2).mul (hq x)
    refine (a1.smul (hasFDerivAt_id x)).congr_fderiv ?_
    ext w i
    simp [real_inner_smul_left]; ring
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine le_of_sq_le_sq ?_ hK
    refine le_trans (le_of_eq ?_) (h1 _ (sq_nonneg ‖x‖))
    rw [mul_pow, sq_abs]; ring
  · have e := Real.exp_pos (φ (‖x‖ ^ 2))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos e]
    have b1 : |4 * φ₁ (‖x‖ ^ 2) ^ 2 + 4 * φ₂ (‖x‖ ^ 2)| ≤ 4 * φ₁ (‖x‖ ^ 2) ^ 2 + 4 * |φ₂ (‖x‖ ^ 2)| := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have b2 := norm_proj_le x
    have b3 : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc _ ≤ 2 * |φ₁ (‖x‖ ^ 2)| * Real.exp (φ (‖x‖ ^ 2)) * 1 +
          (4 * φ₁ (‖x‖ ^ 2) ^ 2 + 4 * |φ₂ (‖x‖ ^ 2)|) * Real.exp (φ (‖x‖ ^ 2)) * ‖x‖ ^ 2 := by gcongr
      _ = (2 * |φ₁ (‖x‖ ^ 2)| + (4 * φ₁ (‖x‖ ^ 2) ^ 2 + 4 * |φ₂ (‖x‖ ^ 2)|) * ‖x‖ ^ 2) *
          Real.exp (φ (‖x‖ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h2 _ (sq_nonneg _)) e.le

end Prof

/-- The profile. -/
noncomputable def qq (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-((d + 1) * Real.log (1 + ‖x‖ ^ 2))) + Real.exp (√(1 + ‖x‖ ^ 2) - r)

/-- **The profile and its derivatives**, with a constant that does not depend on the radius. -/
lemma exists_prof (d : ℕ) : ∃ K : ℝ, 3 ≤ K ∧ ∀ r : ℝ, ∃ G L, Prof (d := d) K (qq r) G L := by
  refine ⟨((d : ℝ) + 1) ^ 2 + 3 * (d + 1), by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)], fun r => ?_⟩
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨K, hK⟩ : ∃ K, K = ((d : ℝ) + 1) ^ 2 + 3 * (d + 1) := ⟨_, rfl⟩
  have hK1 : 4 ≤ K := by rw [hK]; nlinarith
  have hKd : (d : ℝ) + 1 ≤ K := by rw [hK]; nlinarith
  rw [← hK]
  have p := fun u (hu : 0 ≤ u) => Stat.prof_poly (a := (d : ℝ) + 1) (l := 1) (by positivity) u hu
  have w := fun u (hu : 0 ≤ u) => Stat.prof_wall (l := 1) zero_le_one u hu
  have P1 := Prof.of_rad (d := d) (K := K) (by linarith) (fun u hu => (p u hu).1) (fun u hu => (p u hu).2.1)
    (fun u hu => (p u hu).2.2.1.trans (by nlinarith)) (fun u hu => (p u hu).2.2.2.trans (by rw [hK]; linarith))
  have P2 := Prof.of_rad (d := d) (K := K) (by linarith) (fun u hu => (w u hu).1.sub_const r) (fun u hu => (w u hu).2.1)
    (fun u hu => (w u hu).2.2.1.trans (by nlinarith)) (fun u hu => (w u hu).2.2.2.trans (by linarith))
  have e : (qq r : EuclideanSpace ℝ (Fin d) → ℝ) = fun x =>
      Real.exp (-(((d : ℝ) + 1) * Real.log (1 + 1 ^ 2 * ‖x‖ ^ 2))) + Real.exp (1 * √(1 + ‖x‖ ^ 2) - r) := by
    funext x; rw [qq, one_pow, one_mul, one_mul]
  exact ⟨_, _, e ▸ P1.add P2⟩

end UniverseBirth
