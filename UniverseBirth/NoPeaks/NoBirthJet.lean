/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthHeat
public import UniverseBirth.Threshold.NoBirth.GaussianSumCalculus

/-!
# Relative derivatives of a positive solution of the heat equation

`Q n k C f`: the function `f` of `(t, x)` has `n` derivatives, and each derivative in space costs `√Z`, each
derivative in time costs `Z`. This class is closed under products. If the space derivatives of a positive
solution `h` satisfy `‖D^i h‖ ≤ C √Z^i h`, then `|∇h|² / h²` belongs to the class.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace UniverseBirth.Jt

open JMix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear form on `(t, x)` from its two parts. -/
noncomputable def mk {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V) (φ : E →L[ℝ] V) : ℝ × E →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight a + φ.comp (ContinuousLinearMap.snd ℝ ℝ E)

/-- `n` derivatives, with the weights. -/
def Q (t₀ : ℝ) (A : Set (ℝ × E)) (Z : ℝ × E → ℝ) : ℕ → (V : Type) → [NormedAddCommGroup V] → [NormedSpace ℝ V] →
    ℕ → ℝ → (ℝ × E → V) → Prop
  | 0, _, _, _, k, C, f => ∀ p ∈ A, ‖f p‖ ≤ C * √(Z p) ^ k
  | n + 1, V, _, _, k, C, f => (∀ p ∈ A, ‖f p‖ ≤ C * √(Z p) ^ k) ∧ ∃ (ft : ℝ × E → V) (fx : ℝ × E → E →L[ℝ] V),
      (∀ p, 0 < p.1 + t₀ → HasFDerivAt f (mk (ft p) (fx p)) p) ∧ Q t₀ A Z n V (k + 2) C ft ∧
        Q t₀ A Z n (E →L[ℝ] V) (k + 1) C fx

variable {t₀ : ℝ} {A : Set (ℝ × E)} {Z : ℝ × E → ℝ}

lemma Q.bd : ∀ {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {C : ℝ} {f : ℝ × E → V},
    Q t₀ A Z n V k C f → ∀ p ∈ A, ‖f p‖ ≤ C * √(Z p) ^ k
  | 0, _, _, _, _, _, _, h => h
  | _ + 1, _, _, _, _, _, _, h => h.1

lemma Q.mono : ∀ {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {C C' : ℝ} {f : ℝ × E → V},
    Q t₀ A Z n V k C f → C ≤ C' → Q t₀ A Z n V k C' f
  | 0, _, _, _, _, _, _, _, h, hC => fun p hp => (h p hp).trans (by gcongr)
  | n + 1, _, _, _, _, _, _, _, h, hC => ⟨fun p hp => (h.1 p hp).trans (by gcongr), by
      obtain ⟨ft, fx, h1, h2, h3⟩ := h.2
      exact ⟨ft, fx, h1, h2.mono hC, h3.mono hC⟩⟩

lemma Q.down : ∀ {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {C : ℝ} {f : ℝ × E → V},
    Q t₀ A Z (n + 1) V k C f → Q t₀ A Z n V k C f
  | 0, _, _, _, _, _, _, h => h.1
  | n + 1, _, _, _, _, _, _, h => ⟨h.1, by
      obtain ⟨ft, fx, h1, h2, h3⟩ := h.2
      exact ⟨ft, fx, h1, h2.down, h3.down⟩⟩

lemma mk_add {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V) (φ ψ : E →L[ℝ] V) :
    mk a φ + mk b ψ = mk (a + b) (φ + ψ) := by
  ext <;> simp [mk]

lemma Q.add : ∀ {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {C C' : ℝ} {f g : ℝ × E → V},
    Q t₀ A Z n V k C f → Q t₀ A Z n V k C' g → Q t₀ A Z n V k (C + C') (fun p => f p + g p)
  | 0, _, _, _, _, _, _, _, _, hf, hg => fun p hp => by
      rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (hf p hp) (hg p hp))
  | n + 1, _, _, _, _, _, _, _, _, hf, hg => ⟨fun p hp => by
      rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (hf.1 p hp) (hg.1 p hp)), by
      obtain ⟨ft, fx, h1, h2, h3⟩ := hf.2
      obtain ⟨gt, gx, k1, k2, k3⟩ := hg.2
      exact ⟨_, _, fun p hp => ((h1 p hp).add (k1 p hp)).congr_fderiv (mk_add _ _ _ _), h2.add k2, h3.add k3⟩⟩

lemma Q.lin : ∀ {n : ℕ} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {k : ℕ} {C β : ℝ} {f : ℝ × E → V} (L : V →L[ℝ] W), ‖L‖ ≤ β → 0 ≤ C →
    Q t₀ A Z n V k C f → Q t₀ A Z n W k (β * C) (fun p => L (f p))
  | 0, _, _, _, _, _, _, _, _, _, _, L, hL, hC, hf => fun p hp => by
      rw [mul_assoc]; exact (L.le_opNorm _).trans (mul_le_mul hL (hf p hp) (norm_nonneg _) ((norm_nonneg _).trans hL))
  | n + 1, V, W, _, _, _, _, k, C, β, f, L, hL, hC, hf => by
      obtain ⟨h0, ft, fx, h1, h2, h3⟩ := hf
      refine ⟨fun p hp => ?_, fun p => L (ft p), fun p => ContinuousLinearMap.compL ℝ E V W L (fx p), fun p hp => ?_,
        h2.lin L hL hC, h3.lin _ ?_ hC⟩
      · rw [mul_assoc]; exact (L.le_opNorm _).trans (mul_le_mul hL (h0 p hp) (norm_nonneg _) ((norm_nonneg _).trans hL))
      · refine (L.hasFDerivAt.comp p (h1 p hp)).congr_fderiv ?_
        ext <;> simp [mk]
      · exact ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hL) fun φ =>
          (L.opNorm_comp_le φ).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

set_option maxSynthPendingDepth 3

section Bil

variable {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def cR (B : V →L[ℝ] W →L[ℝ] X) : V →L[ℝ] (E →L[ℝ] W) →L[ℝ] (E →L[ℝ] X) :=
  (ContinuousLinearMap.compL ℝ E W X).comp B

noncomputable def cL (B : V →L[ℝ] W →L[ℝ] X) : W →L[ℝ] (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] X) := cR B.flip

lemma cR_le (B : V →L[ℝ] W →L[ℝ] X) : ‖(cR B : V →L[ℝ] (E →L[ℝ] W) →L[ℝ] (E →L[ℝ] X))‖ ≤ ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun w =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg w)) fun φ =>
      (ContinuousLinearMap.opNorm_comp_le (B w) φ).trans (mul_le_mul_of_nonneg_right (B.le_opNorm w) (norm_nonneg φ))

lemma cL_le (B : V →L[ℝ] W →L[ℝ] X) : ‖(cL B : W →L[ℝ] (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] X))‖ ≤ ‖B‖ :=
  (cR_le B.flip).trans B.opNorm_flip.le

end Bil

/-- **Products.** -/
lemma Q.bil : ∀ {n : ℕ} {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {k l : ℕ} {C C' β : ℝ} {f : ℝ × E → V} {g : ℝ × E → W}
    (B : V →L[ℝ] W →L[ℝ] X), ‖B‖ ≤ β → 0 ≤ C → 0 ≤ C' →
    Q t₀ A Z n V k C f → Q t₀ A Z n W l C' g → Q t₀ A Z n X (k + l) (2 ^ n * (β * (C * C'))) (fun p => B (f p) (g p))
  | 0, V, W, X, _, _, _, _, _, _, k, l, C, C', β, f, g, B, hB, hC, hC', hf, hg => fun p hp => by
      have hβ : 0 ≤ β := (norm_nonneg B).trans hB
      calc _ ≤ ‖B‖ * ‖f p‖ * ‖g p‖ := B.le_opNorm₂ _ _
        _ ≤ β * (C * √(Z p) ^ k) * (C' * √(Z p) ^ l) := by
          gcongr
          · exact hf p hp
          · exact hg p hp
        _ = _ := by rw [pow_add]; ring
  | n + 1, V, W, X, _, _, _, _, _, _, k, l, C, C', β, f, g, B, hB, hC, hC', hf, hg => by
      have hβ : 0 ≤ β := (norm_nonneg B).trans hB
      have hf' := hf.down
      have hg' := hg.down
      obtain ⟨h0, ft, fx, h1, h2, h3⟩ := hf
      obtain ⟨k0, gt, gx, k1, k2, k3⟩ := hg
      have a1 := (h2.bil B hB hC hC' hg').add (C' := 2 ^ n * (β * (C * C'))) (by
        have := Q.bil B hB hC hC' hf' k2
        rwa [show k + (l + 2) = k + 2 + l by ring] at this)
      have a2 := (hg'.bil (cL B) ((cL_le B).trans hB) hC' hC h3).add (C' := 2 ^ n * (β * (C * C'))) (by
        have := Q.bil (cR B) ((cR_le B).trans hB) hC hC' hf' k3
        rwa [show k + (l + 1) = l + (k + 1) by ring] at this)
      refine ⟨fun p hp => ?_, fun p => B (ft p) (g p) + B (f p) (gt p), fun p => cL B (g p) (fx p) + cR B (f p) (gx p),
        fun p hp => ?_, ?_, ?_⟩
      · calc _ ≤ ‖B‖ * ‖f p‖ * ‖g p‖ := B.le_opNorm₂ _ _
          _ ≤ β * (C * √(Z p) ^ k) * (C' * √(Z p) ^ l) := by
            gcongr
            · exact h0 p hp
            · exact k0 p hp
          _ = 1 * (β * (C * C')) * √(Z p) ^ (k + l) := by rw [pow_add]; ring
          _ ≤ _ := by gcongr; exact one_le_pow₀ (by norm_num)
      · refine (B.hasFDerivAt_of_bilinear (h1 p hp) (k1 p hp)).congr_fderiv ?_
        ext <;> simp [mk, cL, cR, add_comm]
      · convert a1 using 1 <;> ring
      · convert a2 using 1 <;> ring

/-- A function and its derivatives in time, with the bounds of the space derivatives. -/
structure Fam (t₀ : ℝ) (A : Set (ℝ × E)) (Z : ℝ × E → ℝ) (h : ℝ × E → ℝ) (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) (C : ℝ) (F : ℕ → ℝ × E → V) : Prop where
  sm : ∀ j, JMix.Sm t₀ (F j)
  dt : ∀ j s y, 0 < s + t₀ → HasDerivAt (fun s => F j (s, y)) (F (j + 1) (s, y)) s
  bd : ∀ i j, i + 2 * j ≤ 2 * n → ∀ p ∈ A, ‖iteratedFDeriv ℝ i (fun y => F j (p.1, y)) p.2‖ ≤ C * √(Z p) ^ (k + i + 2 * j) * h p

section Fam

variable {h : ℝ × E → ℝ} {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {C : ℝ} {F : ℕ → ℝ × E → V}

lemma Fam.time (hF : Fam t₀ A Z h (n + 1) V k C F) : Fam t₀ A Z h n V (k + 2) C (fun j => F (j + 1)) where
  sm j := hF.sm _
  dt j := hF.dt _
  bd i j hij p hp := by
    have := hF.bd i (j + 1) (by omega) p hp
    rwa [show k + i + 2 * (j + 1) = k + 2 + i + 2 * j by ring] at this

lemma Fam.space (hF : Fam t₀ A Z h (n + 1) V k C F) : Fam t₀ A Z h n (E →L[ℝ] V) (k + 1) C (fun j => dx (F j)) where
  sm j := (hF.sm _).dx
  dt j s y hs := hasDerivAt_dx (hF.sm j) (hF.dt j) hs y
  bd i j hij p hp := by
    have := hF.bd (i + 1) j (by omega) p hp
    rw [show k + (i + 1) + 2 * j = k + 1 + i + 2 * j by ring, ← norm_iteratedFDeriv_fderiv] at this
    exact this

lemma Fam.down (hF : Fam t₀ A Z h (n + 1) V k C F) : Fam t₀ A Z h n V k C F where
  sm := hF.sm
  dt := hF.dt
  bd i j hij := hF.bd i j (by omega)

lemma Fam.d (hF : Fam t₀ A Z h n V k C F) (j : ℕ) {p : ℝ × E} (hp : 0 < p.1 + t₀) :
    HasFDerivAt (F j) (Jt.mk (F (j + 1) p) (dx (F j) p)) p :=
  hasFDerivAt_of_partial (t := p.1) (x := p.2) ((hF.sm j).differentiableAt hp) (hF.dt j _ _ hp)

end Fam

/-- **Quotients by a positive solution.** -/
theorem quot (n : ℕ) : ∀ C : ℝ, 0 ≤ C → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {t₀ : ℝ} {A : Set (ℝ × E)} {Z : ℝ × E → ℝ} {H : ℕ → ℝ × E → ℝ},
    (∀ p ∈ A, 0 < p.1 + t₀) → (∀ p, 0 < p.1 + t₀ → 0 < H 0 p) → Fam t₀ A Z (H 0) n ℝ 0 C H →
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {F : ℕ → ℝ × E → V}, Fam t₀ A Z (H 0) n V k C F →
      Q t₀ A Z n V k C' (fun p => (H 0 p)⁻¹ • F 0 p) := by
  induction n with
  | zero =>
    refine fun C hC => ⟨C, hC, fun {t₀ A Z H} hA hH _ {V _ _ k F} hF p hp => ?_⟩
    have h1 := hF.bd 0 0 le_rfl p hp
    have h2 := hH p (hA p hp)
    rw [norm_iteratedFDeriv_zero] at h1
    change ‖F 0 p‖ ≤ C * √(Z p) ^ k * H 0 p at h1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h2.le, inv_mul_le_iff₀ h2]
    linarith
  | succ n ih =>
    intro C hC
    obtain ⟨C1, hC1, h1⟩ := ih C hC
    refine ⟨C + (C1 + 2 ^ n * (1 * (C1 * C1))), by positivity, fun {t₀ A Z H} hA hH hHF {V _ _ k F} hF => ⟨fun p hp => ?_,
      fun p => (H 0 p)⁻¹ • F 1 p + (-(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)) ((H 0 p)⁻¹ • H 1 p) ((H 0 p)⁻¹ • F 0 p),
      fun p => (H 0 p)⁻¹ • dx (F 0) p + (-(ContinuousLinearMap.smulRightL ℝ E V)) ((H 0 p)⁻¹ • dx (H 0) p) ((H 0 p)⁻¹ • F 0 p),
      fun p hp => ?_, ?_, ?_⟩⟩
    · have h1 := hF.bd 0 0 (by omega) p hp
      have h2 := hH p (hA p hp)
      rw [norm_iteratedFDeriv_zero] at h1
      change ‖F 0 p‖ ≤ C * √(Z p) ^ k * H 0 p at h1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h2.le, inv_mul_le_iff₀ h2]
      have : 0 ≤ (C1 + 2 ^ n * (1 * (C1 * C1))) * √(Z p) ^ k * H 0 p := by positivity
      linarith
    · have h2 := (hH p hp).ne'
      have h3 := ((hasDerivAt_inv h2).comp_hasFDerivAt p (hHF.d 0 hp)).fun_smul (hF.d 0 hp)
      refine h3.congr_fderiv ?_
      ext v
      · simp [mk, smul_smul]
        congr 1; field_simp
      · simp [mk, smul_smul]
        congr 1; field_simp
    · have a := h1 hA hH hHF.down hF.time
      have b := h1 hA hH hHF.down hHF.time
      have c := h1 hA hH hHF.down hF.down
      have e := b.bil (β := 1) (-(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)) (by
        rw [norm_neg]; exact ContinuousLinearMap.opNorm_lsmul_le) hC1 hC1 c
      rw [show 0 + 2 + k = k + 2 by ring] at e
      exact (a.add e).mono (by linarith)
    · have a := h1 hA hH hHF.down hF.space
      have b := h1 hA hH hHF.down hHF.space
      have c := h1 hA hH hHF.down hF.down
      have e := b.bil (β := 1) (-(ContinuousLinearMap.smulRightL ℝ E V)) (by
        rw [norm_neg]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        simp) hC1 hC1 c
      rw [show 0 + 1 + k = k + 1 by ring] at e
      exact (a.add e).mono (by linarith)

lemma Q.zero : ∀ {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {C : ℝ}, 0 ≤ C →
    Q t₀ A Z n V k C (fun _ => 0)
  | 0, _, _, _, _, _, hC => fun p _ => by rw [norm_zero]; positivity
  | n + 1, _, _, _, _, _, hC => ⟨fun p _ => by rw [norm_zero]; positivity, fun _ => 0, fun _ => 0, fun p _ =>
      (hasFDerivAt_const _ p).congr_fderiv (by ext <;> simp [mk]), Q.zero hC, Q.zero hC⟩

lemma Q.one {n : ℕ} : Q t₀ A Z n ℝ 0 1 (fun _ => 1) := by
  cases n with
  | zero => exact fun p _ => by simp
  | succ n => exact ⟨fun p _ => by simp, fun _ => 0, fun _ => 0, fun p _ =>
      (hasFDerivAt_const _ p).congr_fderiv (by ext <;> simp [mk]), Q.zero zero_le_one, Q.zero zero_le_one⟩

/-- The derivatives of `h f`. -/
lemma Q.hmul {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    {h ψ : ℝ × E → ℝ} {φ : ℝ × E → E →L[ℝ] ℝ} {f : ℝ × E → V} (hψ : Q t₀ A Z n ℝ 2 D ψ) (hφ : Q t₀ A Z n (E →L[ℝ] ℝ) 1 D φ)
    (hh : ∀ p, 0 < p.1 + t₀ → HasFDerivAt h (mk (h p * ψ p) (h p • φ p)) p) (hf : Q t₀ A Z (n + 1) V k C f) :
    ∃ (f1 : ℝ × E → V) (f2 : ℝ × E → E →L[ℝ] V),
      (∀ p, 0 < p.1 + t₀ → HasFDerivAt (fun p => h p • f p) (mk (h p • f1 p) (h p • f2 p)) p) ∧
      Q t₀ A Z n V (k + 2) (C + 2 ^ n * (1 * (D * C))) f1 ∧ Q t₀ A Z n (E →L[ℝ] V) (k + 1) (C + 2 ^ n * (1 * (D * C))) f2 := by
  have hf' := hf.down
  obtain ⟨-, ft, fx, h1, h2, h3⟩ := hf
  have a := hψ.bil (β := 1) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V) ContinuousLinearMap.opNorm_lsmul_le hD hC hf'
  have b := hφ.bil (β := 1) (ContinuousLinearMap.smulRightL ℝ E V) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by simp) hD hC hf'
  rw [show 2 + k = k + 2 by ring] at a
  rw [show 1 + k = k + 1 by ring] at b
  refine ⟨_, _, fun p hp => ?_, h2.add a, h3.add b⟩
  refine ((hh p hp).fun_smul (h1 p hp)).congr_fderiv ?_
  ext v
  · simp [mk, smul_smul]
  · simp [mk, smul_smul]

/-- **Two derivatives of `h f`.** -/
theorem Q.two {k : ℕ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {t₀ : ℝ} {A : Set (ℝ × E)} {Z : ℝ × E → ℝ}
    {h ψ : ℝ × E → ℝ} {φ : ℝ × E → E →L[ℝ] ℝ} {f : ℝ × E → ℝ}, Q t₀ A Z 1 ℝ 2 D ψ → Q t₀ A Z 1 (E →L[ℝ] ℝ) 1 D φ →
    (∀ p, 0 < p.1 + t₀ → HasFDerivAt h (mk (h p * ψ p) (h p • φ p)) p) → Q t₀ A Z 2 ℝ k C f →
    ∃ (a aa : ℝ × E → ℝ) (b ab : ℝ × E → E →L[ℝ] ℝ) (bb : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ), (∀ p, 0 < p.1 + t₀ →
      HasFDerivAt (fun p => h p * f p) (mk (h p * a p) (h p • b p)) p ∧
      HasFDerivAt (fun p => h p * a p) (mk (h p * aa p) (h p • ab p)) p ∧
      HasFDerivAt (fun p => h p • b p) (mk (h p • ab p) (h p • bb p)) p) ∧
      ∀ p ∈ A, 0 < p.1 + t₀ → |a p| ≤ C' * √(Z p) ^ (k + 2) ∧ ‖b p‖ ≤ C' * √(Z p) ^ (k + 1) ∧ |aa p| ≤ C' * √(Z p) ^ (k + 4) ∧
        ‖ab p‖ ≤ C' * √(Z p) ^ (k + 3) ∧ ‖bb p‖ ≤ C' * √(Z p) ^ (k + 2) := by
  set C1 := C + 2 ^ 1 * (1 * (D * C)) with hC1
  have hC1' : 0 ≤ C1 := by positivity
  set C2 := C1 + 2 ^ 0 * (1 * (D * C1)) with hC2
  have h12 : C1 ≤ C2 := by have : 0 ≤ 2 ^ 0 * (1 * (D * C1)) := by positivity
                           linarith
  refine ⟨C2, hC1'.trans h12, fun {t₀ A Z h ψ φ f} hψ hφ hh hf => ?_⟩
  obtain ⟨a, b, h1, h2, h3⟩ := Q.hmul hC hD hψ hφ hh hf
  obtain ⟨aa, ab, i1, i2, i3⟩ := Q.hmul hC1' hD hψ.down hφ.down hh h2
  obtain ⟨ba, bb, j1, j2, j3⟩ := Q.hmul hC1' hD hψ.down hφ.down hh h3
  have hs : ∀ p, 0 < p.1 + t₀ → h p • ba p = h p • ab p := by
    intro p hp
    have ho : ∀ᶠ q : ℝ × E in 𝓝 p, 0 < q.1 + t₀ :=
      (continuous_fst.add continuous_const).continuousAt.eventually (lt_mem_nhds hp)
    let M : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (ℝ × E →L[ℝ] ℝ) := 0
    have hd : HasFDerivAt (fun q => mk (h q • a q) (h q • b q)) ((((ContinuousLinearMap.smulRightL ℝ (ℝ × E) ℝ)
        (ContinuousLinearMap.fst ℝ ℝ E)).comp (mk (h p • aa p) (h p • ab p))) +
        ((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip (ContinuousLinearMap.snd ℝ ℝ E)).comp (mk (h p • ba p) (h p • bb p))) p :=
      (((ContinuousLinearMap.smulRightL ℝ (ℝ × E) ℝ) (ContinuousLinearMap.fst ℝ ℝ E)).hasFDerivAt.comp p (i1 p hp)).add
        (((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip (ContinuousLinearMap.snd ℝ ℝ E)).hasFDerivAt.comp p (j1 p hp))
    ext v
    have := second_derivative_symmetric_of_eventually (ho.mono fun q hq => h1 q hq) hd (1, 0) (0, v)
    simpa [mk] using this
  refine ⟨a, aa, b, ab, bb, fun p hp => ⟨h1 p hp, i1 p hp, (j1 p hp).congr_fderiv (by rw [hs p hp])⟩, fun p hp _ => ?_⟩
  have hw : ∀ j, 0 ≤ √(Z p) ^ j := fun j => by positivity
  exact ⟨(h2.bd p hp).trans (mul_le_mul_of_nonneg_right h12 (hw _)), (h3.bd p hp).trans (mul_le_mul_of_nonneg_right h12 (hw _)),
    i2.bd p hp, i3.bd p hp, j3.bd p hp⟩

section Read

variable {d : ℕ} {ξ : ℝ}

lemma mk_uniq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : V} {φ ψ : E →L[ℝ] V} (h : mk a φ = mk b ψ) : a = b ∧ φ = ψ := by
  constructor
  · simpa [mk] using congrArg (fun L => L ((1 : ℝ), (0 : E))) h
  · ext v; simpa [mk] using congrArg (fun L => L ((0 : ℝ), v)) h

lemma lap_iter {t₀ : ℝ} {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hs : JMix.Sm t₀ h)
    (hh : ∀ s y, 0 < s + t₀ → HasDerivAt (fun s => h (s, y)) (lap h (s, y)) s) (j : ℕ) :
    JMix.Sm t₀ (lap^[j] h) ∧ (∀ s y, 0 < s + t₀ → HasDerivAt (fun s => lap^[j] h (s, y)) (lap^[j + 1] h (s, y)) s) ∧
    ∀ i s y, 0 < s + t₀ → ‖iteratedFDeriv ℝ i (fun y => lap^[j] h (s, y)) y‖ ≤ (d : ℝ) ^ j * ‖iteratedFDeriv ℝ (i + 2 * j) (fun y => h (s, y)) y‖ := by
  induction j with
  | zero => exact ⟨hs, hh, fun i s y _ => by simp⟩
  | succ j ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    simp only [Function.iterate_succ_apply'] at i2 ⊢
    refine ⟨i1.lap, fun s y h0 => hasDerivAt_lap i1 i2 h0 y, fun i s y h0 => ?_⟩
    refine (norm_iteratedFDeriv_lap i1 h0 y i).trans ?_
    have := mul_le_mul_of_nonneg_left (i3 (i + 2) s y h0) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    rw [show i + 2 + 2 * j = i + 2 * (j + 1) by ring] at this
    refine this.trans (le_of_eq (by ring))

lemma comp_clock {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ → ℝ} {τ' a : ℝ} {b : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hτ : HasDerivAt τ τ' z.1) (hF : HasFDerivAt F (mk a b) (τ z.1, z.2)) :
    HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => F (τ z.1, z.2)) (dv (τ' * a) (R b)) z := by
  have h1 := (hτ.comp_hasFDerivAt z hasFDerivAt_fst).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  refine (hF.comp z h1).congr_fderiv ?_
  ext v
  · simp [mk]
  · simp [mk, inner_R]

lemma comp_clockV {F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {τ : ℝ → ℝ} {τ' : ℝ}
    {a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {b : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hτ : HasDerivAt τ τ' z.1) (hF : HasFDerivAt F (mk a b) (τ z.1, z.2)) :
    HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => R (F (τ z.1, z.2))) (dV (τ' • R a) (R.comp b)) z := by
  have h1 := (hτ.comp_hasFDerivAt z hasFDerivAt_fst).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  refine (R.hasFDerivAt.comp z (hF.comp z h1)).congr_fderiv ?_
  ext v
  · simp [mk]
  · simp [mk]

lemma norm_R_eq (φ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ‖R φ‖ = ‖φ‖ :=
  le_antisymm (norm_R_le φ) (φ.opNorm_le_bound (norm_nonneg _) fun v => by
    rw [← inner_R]; exact abs_real_inner_le_norm _ _)

open Heat in
/-- **The profile of a positive solution of the heat equation.** -/
theorem prof (d : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∃ C' : ℝ, 1 ≤ C' ∧ ∀ {ξ : ℝ} {U : Mon d ξ} {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {t₀ : ℝ}
    {τ Z : ℝ → ℝ} {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}, JMix.Sm t₀ h →
    (∀ s y, 0 < s + t₀ → HasDerivAt (fun s => h (s, y)) (lap h (s, y)) s) → (∀ p, 0 < p.1 + t₀ → 0 < h p) →
    (∀ z ∈ Ω, HasDerivAt τ (-(U.g z.1 * U.La z.1)) z.1 ∧ 0 < τ z.1 + t₀ ∧ 0 < Z z.1) → InjOn τ (Prod.fst '' Ω) →
    (∀ z ∈ Ω, ∀ i ≤ 6, ‖iteratedFDeriv ℝ i (fun y => h (τ z.1, y)) z.2‖ ≤ C * √(Z z.1) ^ i * h (τ z.1, z.2)) →
    ∃ P : Heat.Prof U Ω C' Z (fun z => h (τ z.1, z.2)), P.S = (fun z => h (τ z.1, z.2) * ‖(h (τ z.1, z.2))⁻¹ • dx h (τ z.1, z.2)‖ ^ 2) := by
  obtain ⟨D, hD, hq⟩ := quot (E := EuclideanSpace ℝ (Fin d)) 2 ((1 + d : ℝ) ^ 3 * C) (by positivity)
  obtain ⟨C1, hC1, h1⟩ := Q.two (E := EuclideanSpace ℝ (Fin d)) (k := 0) zero_le_one hD
  obtain ⟨C2, hC2, h2⟩ := Q.two (E := EuclideanSpace ℝ (Fin d)) (k := 2) (C := 2 ^ 2 * (1 * ((1 * D) * (1 * D)))) (by positivity) hD
  refine ⟨1 + C1 + C2 + 2 ^ 2 * (1 * ((1 * D) * (1 * D))), by
    have : 0 ≤ 2 ^ 2 * (1 * ((1 * D) * (1 * D))) := by positivity
    linarith, fun {ξ U Ω t₀ τ Z h} hs hh hpos hτ hinj hb => ?_⟩
  let c : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) := fun z => (τ z.1, z.2)
  let Z' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => Z (Function.invFunOn τ (Prod.fst '' Ω) p.1)
  let A : Set (ℝ × EuclideanSpace ℝ (Fin d)) := c '' Ω
  let H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun j => lap^[j] h
  have hZ : ∀ z ∈ Ω, Z' (c z) = Z z.1 := fun z hz => congrArg Z (hinj.leftInvOn_invFunOn (mem_image_of_mem _ hz))
  have hA : ∀ p ∈ A, 0 < p.1 + t₀ := by rintro _ ⟨z, hz, rfl⟩; exact (hτ z hz).2.1
  have hF : Fam t₀ A Z' (H 0) 3 ℝ 0 ((1 + d : ℝ) ^ 3 * C) H := by
    refine ⟨fun j => (lap_iter hs hh j).1, fun j => (lap_iter hs hh j).2.1, ?_⟩
    rintro i j hij _ ⟨z, hz, rfl⟩
    have h0 := (hτ z hz).2.1
    refine ((lap_iter hs hh j).2.2 i (τ z.1) z.2 h0).trans ?_
    have h1 := hb z hz (i + 2 * j) (by omega)
    have h2 : (d : ℝ) ^ j ≤ (1 + d : ℝ) ^ 3 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) j).trans (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (by omega))
    refine (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [hZ z hz]
    change _ = _ * h (τ z.1, z.2)
    rw [show 0 + i + 2 * j = i + 2 * j by ring]; ring
  have hF2 := hF.down
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => (H 0 p)⁻¹ • H 1 p
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun p => (H 0 p)⁻¹ • dx (H 0) p
  have hψ : Q t₀ A Z' 2 ℝ 2 D ψ := hq hA hpos hF2 hF.time
  have hφ : Q t₀ A Z' 2 (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 1 D φ := hq hA hpos hF2 hF.space
  have hd : ∀ p, 0 < p.1 + t₀ → HasFDerivAt h (mk (h p * ψ p) (h p • φ p)) p := fun p hp => by
    have h0 : h p ≠ 0 := (hpos p hp).ne'
    refine (hF.d 0 hp).congr_fderiv ?_
    congr 1
    · change _ = h p * ((h p)⁻¹ • H 1 p)
      rw [smul_eq_mul, mul_inv_cancel_left₀ h0]
    · change _ = h p • (h p)⁻¹ • dx h p
      rw [smul_smul, mul_inv_cancel₀ h0, one_smul]; rfl
  have hR : ‖(R : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
    rw [one_mul]; exact norm_R_le φ
  let s : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => innerSL ℝ (R (φ p)) (R (φ p))
  have hs2 : Q t₀ A Z' 2 ℝ 2 (2 ^ 2 * (1 * ((1 * D) * (1 * D)))) s :=
    (hφ.lin R hR hD).bil (innerSL ℝ) (norm_innerSL_le ℝ) (by positivity) (by positivity) (hφ.lin R hR hD)
  obtain ⟨a, aa, b, ab, bb, i1, i2⟩ := h1 hψ.down hφ.down hd Q.one
  obtain ⟨a', aa', b', ab', bb', j1, j2⟩ := h2 hψ.down hφ.down hd hs2
  have e1 : ∀ p, 0 < p.1 + t₀ → h p * a p = lap h p ∧ h p • b p = dx h p := fun p hp => by
    have := (i1 p hp).1
    simp only [mul_one] at this
    exact mk_uniq (this.unique (hF.d 0 hp))
  have e2 : ∀ p, 0 < p.1 + t₀ → h p • bb p = dx (dx h) p := fun p hp => by
    have ho : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin d) in 𝓝 p, 0 < q.1 + t₀ :=
      (continuous_fst.add continuous_const).continuousAt.eventually (lt_mem_nhds hp)
    have h3 : (fun p => h p • b p) =ᶠ[𝓝 p] dx h := ho.mono fun q hq => (e1 q hq).2
    exact (mk_uniq (((i1 p hp).2.2.congr_of_eventuallyEq h3.symm).unique (hF.space.d 0 hp))).2
  have hp : ∀ z ∈ Ω, 0 < (c z).1 + t₀ := fun z hz => (hτ z hz).2.1
  have hR0 : ∀ z ∈ Ω, 0 < h (c z) := fun z hz => hpos _ (hp z hz)
  have B : ∀ (K : ℝ), 0 ≤ K → K ≤ 1 + C1 + C2 + 2 ^ 2 * (1 * ((1 * D) * (1 * D))) → ∀ z ∈ Ω, ∀ (w W : ℝ), |w| ≤ K * W → 0 ≤ W →
      h (c z) * |w| ≤ (1 + C1 + C2 + 2 ^ 2 * (1 * ((1 * D) * (1 * D)))) * (W * h (c z)) := fun K hK hK' z hz w W hw hW => by
    have := mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right hK' hW)) (hR0 z hz).le
    linarith
  have hT : 0 ≤ 2 ^ 2 * (1 * ((1 * D) * (1 * D))) := by positivity
  have b1 := B C1 hC1 (by linarith)
  have b2 := B C2 hC2 (by linarith)
  have b3 := B _ hT (by linarith)
  have w1 : ∀ z ∈ Ω, √(Z' (c z)) ^ 1 = √(Z z.1) := fun z hz => by rw [hZ z hz, pow_one]
  have w2 : ∀ z ∈ Ω, √(Z' (c z)) ^ 2 = Z z.1 := fun z hz => by rw [hZ z hz, Real.sq_sqrt (hτ z hz).2.2.le]
  have w3 : ∀ z ∈ Ω, √(Z' (c z)) ^ 3 = Z z.1 * √(Z z.1) := fun z hz => by rw [pow_succ, w2 z hz, hZ z hz]
  have w4 : ∀ z ∈ Ω, √(Z' (c z)) ^ 4 = Z z.1 ^ 2 := fun z hz => by rw [show 4 = 2 * 2 by rfl, pow_mul, w2 z hz]
  have w5 : ∀ z ∈ Ω, √(Z' (c z)) ^ 5 = Z z.1 ^ 2 * √(Z z.1) := fun z hz => by rw [pow_succ, w4 z hz, hZ z hz]
  have w6 : ∀ z ∈ Ω, √(Z' (c z)) ^ 6 = Z z.1 ^ 3 := fun z hz => by rw [show 6 = 2 * 3 by rfl, pow_mul, w2 z hz]
  have hZ0 : ∀ z ∈ Ω, 0 ≤ Z z.1 := fun z hz => (hτ z hz).2.2.le
  have n1 : ∀ z ∈ Ω, ∀ x : ℝ, |h (c z) * x| = h (c z) * |x| := fun z hz x => by rw [abs_mul, abs_of_pos (hR0 z hz)]
  have n2 : ∀ z ∈ Ω, ∀ x : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, ‖R (h (c z) • x)‖ = h (c z) * |‖x‖| := fun z hz x => by
    rw [norm_R_eq, norm_smul, Real.norm_of_nonneg (hR0 z hz).le, abs_norm]
  have n3 : ∀ z ∈ Ω, ∀ x : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, ‖R.comp (h (c z) • x)‖ ≤ h (c z) * |‖x‖| := fun z hz x => by
    refine (R.opNorm_comp_le _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (hR0 z hz).le, abs_norm]
    exact mul_le_of_le_one_left (mul_nonneg (hR0 z hz).le (norm_nonneg _)) hR
  have v1 : ∀ (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (x : ℝ) (y : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ∀ z ∈ Ω, HasFDerivAt F (mk x y) (c z) →
      HasFDerivAt (fun z => F (c z)) (dv (-(U.g z.1 * U.La z.1 * x)) (R y)) z := fun F x y z hz hF => by
    rw [← neg_mul]; exact comp_clock (hτ z hz).1 hF
  refine ⟨{
    h1 := fun z => h (c z) * a (c z)
    h2 := fun z => h (c z) * aa (c z)
    S := fun z => h (c z) * s (c z)
    S1 := fun z => h (c z) * a' (c z)
    S2 := fun z => h (c z) * aa' (c z)
    Gh := fun z => R (h (c z) • b (c z))
    Gh1 := fun z => R (h (c z) • ab (c z))
    GS := fun z => R (h (c z) • b' (c z))
    GS1 := fun z => R (h (c z) • ab' (c z))
    Hh := fun z => R.comp (h (c z) • bb (c z))
    HS := fun z => R.comp (h (c z) • bb' (c z))
    dh := fun z hz => ?_
    dh1 := fun z hz => v1 _ _ _ z hz (i1 _ (hp z hz)).2.1
    dGh := fun z hz => comp_clockV (hτ z hz).1 (i1 _ (hp z hz)).2.2
    dS := fun z hz => v1 _ _ _ z hz (j1 _ (hp z hz)).1
    dS1 := fun z hz => v1 _ _ _ z hz (j1 _ (hp z hz)).2.1
    dGS := fun z hz => comp_clockV (hτ z hz).1 (j1 _ (hp z hz)).2.2
    pos := hR0
    heat := fun z hz => ?_
    sq := fun z hz => ?_
    bh1 := fun z hz => ?_
    bh2 := fun z hz => ?_
    bS := fun z hz => ?_
    bS1 := fun z hz => ?_
    bS2 := fun z hz => ?_
    bGh := fun z hz => ?_
    bGh1 := fun z hz => ?_
    bGS := fun z hz => ?_
    bGS1 := fun z hz => ?_
    bHh := fun z hz => ?_
    bHS := fun z hz => ?_ }, ?_⟩
  · have := v1 _ _ _ z hz (i1 _ (hp z hz)).1
    simp only [mul_one] at this
    exact this
  · rw [(e1 _ (hp z hz)).1, e2 _ (hp z hz)]
    exact Finset.sum_congr rfl fun i _ => R_apply _ i
  · have h3 : b (c z) = φ (c z) := smul_right_injective _ (hR0 z hz).ne' (by
      change h (c z) • b (c z) = h (c z) • φ (c z)
      rw [(e1 _ (hp z hz)).2]
      exact (mk_uniq ((hF.d 0 (hp z hz)).unique (hd _ (hp z hz)))).2)
    rw [n2 z hz, h3, abs_norm]
    change h (c z) * ⟪R (φ (c z)), R (φ (c z))⟫ * h (c z) = _
    rw [real_inner_self_eq_norm_sq, norm_R_eq]; ring
  · rw [n1 z hz]; exact b1 z hz _ _ (by rw [← w2 z hz]; exact (i2 _ (mem_image_of_mem c hz) (hp z hz)).1) (hZ0 z hz)
  · rw [n1 z hz]; exact b1 z hz _ _ (by rw [← w4 z hz]; exact (i2 _ (mem_image_of_mem c hz) (hp z hz)).2.2.1) (pow_nonneg (hZ0 z hz) _)
  · rw [n1 z hz]; exact b3 z hz _ _ (by rw [← w2 z hz]; exact hs2.bd _ (mem_image_of_mem c hz)) (hZ0 z hz)
  · rw [n1 z hz]; exact b2 z hz _ _ (by rw [← w4 z hz]; exact (j2 _ (mem_image_of_mem c hz) (hp z hz)).1) (pow_nonneg (hZ0 z hz) _)
  · rw [n1 z hz]; exact b2 z hz _ _ (by rw [← w6 z hz]; exact (j2 _ (mem_image_of_mem c hz) (hp z hz)).2.2.1) (pow_nonneg (hZ0 z hz) _)
  · rw [n2 z hz]; exact b1 z hz _ _ (by rw [← w1 z hz, abs_norm]; exact (i2 _ (mem_image_of_mem c hz) (hp z hz)).2.1) (Real.sqrt_nonneg _)
  · rw [n2 z hz]; exact b1 z hz _ _ (by rw [← w3 z hz, abs_norm]; exact (i2 _ (mem_image_of_mem c hz) (hp z hz)).2.2.2.1) (mul_nonneg (hZ0 z hz) (Real.sqrt_nonneg _))
  · rw [n2 z hz]; exact b2 z hz _ _ (by rw [← w3 z hz, abs_norm]; exact (j2 _ (mem_image_of_mem c hz) (hp z hz)).2.1) (mul_nonneg (hZ0 z hz) (Real.sqrt_nonneg _))
  · rw [n2 z hz]; exact b2 z hz _ _ (by rw [← w5 z hz, abs_norm]; exact (j2 _ (mem_image_of_mem c hz) (hp z hz)).2.2.2.1) (mul_nonneg (pow_nonneg (hZ0 z hz) _) (Real.sqrt_nonneg _))
  · refine (n3 z hz _).trans (b1 z hz _ _ (by rw [← w2 z hz, abs_norm]; exact (i2 _ (mem_image_of_mem c hz) (hp z hz)).2.2.2.2) (hZ0 z hz))
  · refine (n3 z hz _).trans (b2 z hz _ _ (by rw [← w4 z hz, abs_norm]; exact (j2 _ (mem_image_of_mem c hz) (hp z hz)).2.2.2.2) (pow_nonneg (hZ0 z hz) _))
  · funext z
    change h (c z) * ⟪R (φ (c z)), R (φ (c z))⟫ = _
    rw [real_inner_self_eq_norm_sq, norm_R_eq]; rfl

end Read

end UniverseBirth.Jt
