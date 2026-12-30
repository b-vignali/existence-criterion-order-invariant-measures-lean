/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthClock

/-!
# The terms of the barrier without a list

`IsTm U C e c Ω M s`: the function `M` has the derivatives needed for `Act`, and satisfies it, on `Ω`. This is kept
by sums, multiples and caps. The two terms are a kernel with a slow decay, and a wall.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The derivatives of `M`: `V` and `b` are derivatives in the past volume, `γ` is the speed of the past volume. -/
structure J2 (γ : ℝ) (M V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (b : ℝ)
    (G : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (Q : EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (z : ℝ × EuclideanSpace ℝ (Fin d)) : Prop where
  dM : HasFDerivAt M (dv (γ * V z) (G z)) z
  dV : HasFDerivAt V (dv (γ * b) Q) z
  dG : HasFDerivAt G (UniverseBirth.dV (γ • Q) H) z

lemma dV_add₂ {f g : ℝ × 𝔼 → 𝔼} {a b : 𝔼} {L L' : 𝔼 →L[ℝ] 𝔼} {z : ℝ × 𝔼} (hf : HasFDerivAt f (dV a L) z)
    (hg : HasFDerivAt g (dV b L') z) : HasFDerivAt (fun w => f w + g w) (dV (a + b) (L + L')) z :=
  (hf.add hg).congr_fderiv (by ext w <;> simp)

lemma dv_const (k : ℝ) (z : ℝ × 𝔼) : HasFDerivAt (fun _ : ℝ × 𝔼 => k) (dv 0 (0 : 𝔼)) z :=
  (hasFDerivAt_const k z).congr_fderiv (by ext w <;> simp)

lemma dV_const (k : 𝔼) (z : ℝ × 𝔼) : HasFDerivAt (fun _ : ℝ × 𝔼 => k) (dV (0 : 𝔼) 0) z :=
  (hasFDerivAt_const k z).congr_fderiv (by ext w <;> simp)

lemma dv_chain {f : ℝ × 𝔼 → ℝ} {φ : ℝ → ℝ} {φ' a : ℝ} {G : 𝔼} {z : ℝ × 𝔼} (hf : HasFDerivAt f (dv a G) z)
    (hφ : HasDerivAt φ φ' (f z)) : HasFDerivAt (fun w => φ (f w)) (dv (φ' * a) (φ' • G)) z :=
  (hφ.comp_hasFDerivAt z hf).congr_fderiv (by ext w <;> simp [real_inner_smul_left])

namespace J2

variable {γ b b' : ℝ} {M V M' V' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {G G' : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {Q Q' : EuclideanSpace ℝ (Fin d)}
  {H H' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {z : ℝ × EuclideanSpace ℝ (Fin d)}

lemma const (k : ℝ) : J2 (d := d) γ (fun _ => k) (fun _ => 0) 0 (fun _ => 0) 0 0 z := by
  constructor
  · simpa using dv_const k z
  · simpa using dv_const 0 z
  · simpa using dV_const 0 z

lemma add (h : J2 γ M V b G Q H z) (h' : J2 γ M' V' b' G' Q' H' z) :
    J2 γ (fun w => M w + M' w) (fun w => V w + V' w) (b + b') (fun w => G w + G' w) (Q + Q') (H + H') z := by
  constructor
  · rw [mul_add]; exact dv_add h.dM h'.dM
  · rw [mul_add]; exact dv_add h.dV h'.dV
  · rw [smul_add]; exact dV_add₂ h.dG h'.dG

lemma smul (k : ℝ) (h : J2 γ M V b G Q H z) :
    J2 γ (fun w => k * M w) (fun w => k * V w) (k * b) (fun w => k • G w) (k • Q) (k • H) z := by
  have hk := dv_const k z
  constructor
  · refine (Jet.dv_mul hk h.dM).congr_fderiv (congrArg₂ dv (by ring) (by simp))
  · refine (Jet.dv_mul hk h.dV).congr_fderiv (congrArg₂ dv (by ring) (by simp))
  · refine (dV_smul hk h.dG).congr_fderiv (congrArg₂ UniverseBirth.dV (by rw [zero_smul, zero_add, smul_comm]) ?_)
    ext w; simp

lemma exp {n nv : ℝ × 𝔼 → ℝ} {nvv : ℝ} {p : ℝ × 𝔼 → 𝔼} {r : 𝔼} {D : 𝔼 →L[ℝ] 𝔼} (h : J2 γ n nv nvv p r D z) :
    J2 γ (fun w => Real.exp (n w)) (fun w => Real.exp (n w) * nv w) (Real.exp (n z) * (nvv + nv z ^ 2))
      (fun w => Real.exp (n w) • p w) (Real.exp (n z) • (nv z • p z + r)) (Real.exp (n z) • (D + Act.pj (p z))) z := by
  have h1 := dv_chain h.dM (Real.hasDerivAt_exp (n z))
  constructor
  · exact h1.congr_fderiv (congrArg₂ dv (by ring) rfl)
  · refine (Jet.dv_mul h1 h.dV).congr_fderiv (congrArg₂ dv (by ring) (by module))
  · refine (dV_smul h1 h.dG).congr_fderiv (congrArg₂ UniverseBirth.dV (by module) ?_)
    ext w
    simp only [Act.pj, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_smul_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma cap {k : ℝ} (h : J2 γ M V b G Q H z) (h0 : 1 + k * M z ≠ 0) {ρ : ℝ × 𝔼 → ℝ} (hρ : ρ = fun w => (1 + k * M w)⁻¹) :
    J2 γ (fun w => M w * ρ w) (fun w => ρ w ^ 2 * V w) (ρ z ^ 2 * b - 2 * k * ρ z ^ 3 * V z ^ 2)
      (fun w => ρ w ^ 2 • G w) (ρ z ^ 2 • Q - (2 * k * ρ z ^ 3 * V z) • G z)
      (ρ z ^ 2 • H - (2 * k * ρ z ^ 3) • Act.pj (G z)) z := by
  have e : ρ z * (1 + k * M z) = 1 := by rw [hρ]; exact inv_mul_cancel₀ h0
  have h1 : HasFDerivAt ρ (dv (γ * (-(k * ρ z ^ 2) * V z)) ((-(k * ρ z ^ 2)) • G z)) z := by
    have h2 := dv_inv (dv_add (dv_const 1 z) (Jet.dv_mul (dv_const k z) h.dM)) h0
    rw [hρ]
    refine h2.congr_fderiv (congrArg₂ dv ?_ ?_)
    · simp only [inv_pow]; field_simp; ring
    · simp only [inv_pow, smul_zero, zero_add, smul_smul]; congr 1; field_simp
  have h2 := Jet.dv_mul h1 h1
  simp only [← sq] at h2
  constructor
  · refine (Jet.dv_mul h.dM h1).congr_fderiv (congrArg₂ dv ?_ ?_)
    · linear_combination (-(γ * V z * ρ z)) * e
    · rw [smul_smul, ← add_smul]; congr 1; linear_combination (-(ρ z)) * e
  · refine (Jet.dv_mul h2 h.dV).congr_fderiv (congrArg₂ dv (by ring) (by module))
  · refine (dV_smul h2 h.dG).congr_fderiv (congrArg₂ UniverseBirth.dV (by module) ?_)
    ext w
    simp only [Act.pj, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left, inner_add_left, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

end J2

/-- The conditions for the exponential of a function. -/
lemma Act.exp {n nv nvv θ e C c l m : ℝ} {p r : EuclideanSpace ℝ (Fin d)}
    {D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hC : 1 ≤ C) (hθ : 0 ≤ θ) (hθe : θ ≤ e) (he1 : e ≤ 1)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (h1 : |nv| ≤ C * θ) (h2 : |nvv| ≤ C * θ) (h3 : m * ‖D‖ ≤ C * θ) (h4 : m * ‖p‖ ^ 2 ≤ C * θ)
    (h5 : m * ‖r‖ ^ 2 ≤ e * θ) (h6 : nv + nvv + l * tr D + 5 * (l * ‖p‖ ^ 2) ≤ -(c * θ)) (hs : 2 * (C ^ 2 * e) ≤ c) :
    Act (2 * C ^ 2) (4 * C ^ 3 * e) (c / 2) l m (Real.exp n) (Real.exp n * nv) (Real.exp n * (nvv + nv ^ 2))
      (Real.exp n * θ) (Real.exp n • p) (Real.exp n • (nv • p + r)) (Real.exp n • (D + pj p)) := by
  have he0 : 0 ≤ e := hθ.trans hθe
  have hC2 : C ≤ C ^ 2 := by nlinarith
  have hCC : 1 ≤ C ^ 2 := by nlinarith
  have hC3 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have hCθ : C * θ ≤ C ^ 2 * θ := mul_le_mul_of_nonneg_right hC2 hθ
  have hCθ0 : 0 ≤ C ^ 2 * θ := by positivity
  have hsq : nv ^ 2 ≤ C ^ 2 * e * θ := by
    have k1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at k1
    have k2 := mul_le_mul_of_nonneg_left hθe hCθ0
    linarith
  have hsq1 : nv ^ 2 ≤ C ^ 2 * θ := hsq.trans (by have := mul_le_mul_of_nonneg_left he1 hCθ0; linarith)
  have npj : ‖pj p‖ ≤ ‖p‖ ^ 2 := by
    rw [pj, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]; exact (sq _).ge
  have key : Act (2 * C ^ 2) (4 * C ^ 3 * e) (c / 2) l m 1 nv (nvv + nv ^ 2) θ p (nv • p + r) (D + pj p) := by
    refine ⟨one_pos, hθ, ?_, by linarith, ?_, ?_, by linarith, ?_, ?_⟩
    · have : e ≤ C ^ 3 * e := le_mul_of_one_le_left he0 (by linarith)
      linarith
    · have := abs_add_le nvv (nv ^ 2)
      rw [abs_of_nonneg (sq_nonneg nv)] at this; linarith
    · have := mul_le_mul_of_nonneg_left ((norm_add_le D (pj p)).trans (add_le_add le_rfl npj)) hm
      linarith
    · have k1 : ‖nv • p + r‖ ^ 2 ≤ 2 * (nv ^ 2 * ‖p‖ ^ 2) + 2 * ‖r‖ ^ 2 := by
        have k2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (nv • p) r) 2
        rw [norm_smul, Real.norm_eq_abs] at k2
        have k3 := sq_nonneg (|nv| * ‖p‖ - ‖r‖)
        rw [← sq_abs nv]; linarith
      have k2 := mul_le_mul_of_nonneg_left k1 hm
      have k3 := mul_le_mul hsq1 h4 (by positivity) hCθ0
      have k4 := mul_le_mul_of_nonneg_left hθe (show 0 ≤ C ^ 3 * θ by positivity)
      have k5 : e * θ ≤ C ^ 3 * (e * θ) := le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    · have t1 : tr (D + pj p) = tr D + ‖p‖ ^ 2 := by
        rw [tr_add, pj, tr_smulRight, real_inner_self_eq_norm_sq]
      rw [t1]
      have := mul_le_mul_of_nonneg_right hs hθ
      linarith
  have := key.smul (Real.exp_pos n)
  rwa [mul_one] at this

/-- The function `M` is a term of the barrier, with the activity `s`. -/
def IsTm (U : Mon d ξ) (C e c : ℝ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) (M s : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (V b : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (G Q : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
  ∀ z ∈ Ω, J2 (U.g z.1) M V (b z) G (Q z) (H z) z ∧ Act C e c (U.el z.1) (U.La z.1) (M z) (V z) (b z) (s z) (G z) (Q z) (H z)

namespace IsTm

variable {U : Mon d ξ} {C e c : ℝ} {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {M s M' s' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}

lemma of_pt (V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (G : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ∀ z ∈ Ω, ∃ b Q H, J2 (U.g z.1) M V b G Q H z ∧ Act C e c (U.el z.1) (U.La z.1) (M z) (V z) b (s z) (G z) Q H) :
    IsTm U C e c Ω M s := by
  classical
  choose b Q H h using h
  refine ⟨V, fun p => if hp : p ∈ Ω then b p hp else 0, G, fun p => if hp : p ∈ Ω then Q p hp else 0,
    fun p => if hp : p ∈ Ω then H p hp else 0, fun p hp => ?_⟩
  simp only [dite_eq_left hp]
  exact h p hp

lemma const {k : ℝ} (hk : 0 < k) (he : 0 ≤ e) : IsTm U C e c Ω (fun _ => k) (fun _ => 0) :=
  ⟨_, _, _, _, _, fun _ _ => ⟨J2.const k, Act.const hk he⟩⟩

lemma mono {C' e' c' : ℝ} (hC : C ≤ C') (he : e ≤ e') (hc : c' ≤ c) (h : IsTm U C e c Ω M s) : IsTm U C' e' c' Ω M s := by
  obtain ⟨V, b, G, Q, H, h⟩ := h
  exact ⟨V, b, G, Q, H, fun z hz => ⟨(h z hz).1, (h z hz).2.mono hC he hc⟩⟩

lemma add (hC : 0 ≤ C) (he : 0 ≤ e) (hΩ : ∀ z ∈ Ω, U.η₁ ≤ z.1) (h : IsTm U C e c Ω M s) (h' : IsTm U C e c Ω M' s') :
    IsTm U C e c Ω (fun z => M z + M' z) (fun z => s z + s' z) := by
  obtain ⟨V, b, G, Q, H, h⟩ := h
  obtain ⟨V', b', G', Q', H', h'⟩ := h'
  exact ⟨_, _, _, _, _, fun z hz => ⟨(h z hz).1.add (h' z hz).1,
    (h z hz).2.add hC he (U.el_pos _).le (Mon.La_pos (hΩ z hz)).le (h' z hz).2⟩⟩

lemma smul {k : ℝ} (hk : 0 < k) (h : IsTm U C e c Ω M s) : IsTm U C e c Ω (fun z => k * M z) (fun z => k * s z) := by
  obtain ⟨V, b, G, Q, H, h⟩ := h
  exact ⟨_, _, _, _, _, fun z hz => ⟨(h z hz).1.smul k, (h z hz).2.smul hk⟩⟩

lemma cap {k : ℝ} (hk : 0 ≤ k) (hC : 1 ≤ C) (he : 0 ≤ e) (he1 : e ≤ 1) (hΩ : ∀ z ∈ Ω, U.η₁ ≤ z.1) (h : IsTm U C e c Ω M s) :
    IsTm U (3 * C ^ 2) (18 * C ^ 3 * e) c Ω (fun z => M z * (1 + k * M z)⁻¹) (fun z => ((1 + k * M z)⁻¹) ^ 2 * s z) := by
  obtain ⟨V, b, G, Q, H, h⟩ := h
  refine ⟨_, _, _, _, _, fun z hz => ⟨(h z hz).1.cap ?_ (ρ := fun w => (1 + k * M w)⁻¹) rfl,
    (h z hz).2.cap hk hC he he1 (U.el_pos _).le (Mon.La_pos (hΩ z hz)).le rfl⟩⟩
  have := (h z hz).2.pos
  positivity

lemma sum {ι : Type*} (I : Finset ι) {N t : ι → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hC : 0 ≤ C) (he : 0 ≤ e)
    (hΩ : ∀ z ∈ Ω, U.η₁ ≤ z.1) (h : IsTm U C e c Ω M s) (hN : ∀ i ∈ I, IsTm U C e c Ω (N i) (t i)) :
    IsTm U C e c Ω (fun z => M z + ∑ i ∈ I, N i z) (fun z => s z + ∑ i ∈ I, t i z) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using h
  | insert a I ha ih =>
    have h1 := (hN a (Finset.mem_insert_self a I)).add hC he hΩ (ih fun i hi => hN i (Finset.mem_insert_of_mem hi))
    have e1 : ∀ (a b c : ℝ), a + (b + c) = b + (a + c) := fun a b c => by ring
    simp only [Finset.sum_insert ha]
    simpa only [e1] using h1

end IsTm

end UniverseBirth
