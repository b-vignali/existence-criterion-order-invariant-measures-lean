/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthMix
public import UniverseBirth.NoPeaks.NoBirthJet

/-!
# The solution of the heat equation behind the barrier

A constant, translates of the heavy tailed sums of Gaussian functions, and exponential walls.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Laplacian
open scoped RealInnerProductSpace

namespace UniverseBirth.Hx

open JMix Jt

variable {d : ℕ}

/-- A smooth solution of the heat equation for positive times. -/
def Hs (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  JMix.Sm 0 F ∧ ∀ s y, 0 < s + 0 → HasDerivAt (fun s => F (s, y)) (lap F (s, y)) s

variable {F G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}

lemma sec (hF : JMix.Sm 0 F) {s : ℝ} (hs : 0 < s + 0) (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ n (fun y => F (s, y)) y :=
  ContDiffAt.comp y (g := F) (f := fun y => (s, y)) (hF (s, y) hs n) (contDiffAt_const.prodMk contDiffAt_id)

lemma Hs.add (hF : Hs F) (hG : Hs G) : Hs fun p => F p + G p := by
  refine ⟨fun p hp n => (hF.1 p hp n).add (hG.1 p hp n), fun s y hs => ?_⟩
  have e : lap (fun p => F p + G p) (s, y) = lap F (s, y) + lap G (s, y) := by
    simp only [lap_eq]
    exact ContDiffAt.laplacian_add (sec hF.1 hs 2 y) (sec hG.1 hs 2 y)
  rw [e]; exact (hF.2 s y hs).fun_add (hG.2 s y hs)

lemma Hs.const (c : ℝ) : Hs (d := d) fun _ => c := by
  refine ⟨fun p _ n => contDiffAt_const, fun s y _ => ?_⟩
  have e : lap (fun _ : ℝ × EuclideanSpace ℝ (Fin d) => c) (s, y) = 0 := by
    simp only [lap]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : dx (fun _ : ℝ × EuclideanSpace ℝ (Fin d) => c) = fun _ => 0 := by
      funext p; simp [dx]
    rw [h1]; simp [dx]
  rw [e]; exact hasDerivAt_const _ _

lemma Hs.smul (m : ℝ) (hF : Hs F) : Hs fun p => m * F p := by
  refine ⟨fun p hp n => contDiffAt_const.mul (hF.1 p hp n), fun s y hs => ?_⟩
  have e : lap (fun p => m * F p) (s, y) = m * lap F (s, y) := by
    simp only [lap_eq]
    exact InnerProductSpace.laplacian_smul m (sec hF.1 hs 2 y)
  rw [e]; exact (hF.2 s y hs).const_mul m

lemma Hs.shift (c : EuclideanSpace ℝ (Fin d)) (hF : Hs F) : Hs fun p => F (p.1, p.2 - c) := by
  refine ⟨fun p hp n => ContDiffAt.comp p (g := F) (f := fun p => (p.1, p.2 - c)) (hF.1 (p.1, p.2 - c) hp n)
    (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)), fun s y hs => ?_⟩
  have h1 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ × EuclideanSpace ℝ (Fin d) → V),
      dx (fun p => f (p.1, p.2 - c)) = fun p => dx f (p.1, p.2 - c) := fun f => by
    funext p
    simp only [dx]
    exact fderiv_comp_sub (f := fun y => f (p.1, y)) (x := p.2) (a := c)
  have e : lap (fun p => F (p.1, p.2 - c)) (s, y) = lap F (s, y - c) := by
    simp only [lap, h1]
  rw [e]; exact hF.2 s (y - c) hs

lemma Hs.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : ∀ i ∈ s, Hs (f i)) :
    Hs fun p => ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Hs.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Hs.mix {t₀ : ℝ} (h0 : 0 < t₀) (N : ℕ) : Hs (d := d) fun p => mix t₀ N p.1 p.2 := by
  refine ⟨fun p hp n => Mix.contDiffAt_mix_uncurry h0 N (by linarith), fun s y hs => ?_⟩
  rw [lap_eq]; exact Mix.hasDerivAt_mix h0 (by linarith) N y

lemma Hs.G1 {w s : ℕ → ℝ} {n : ℕ} (I : ℕ) (h : ∀ ν < n, 0 < s ν) : Hs (d := d) fun p => G1 w s n I p.1 p.2 :=
  Hs.sum _ fun ν hν => (Hs.mix (h ν (Finset.mem_range.1 hν)) I).smul _

/-- An exponential wall. -/
noncomputable def wl (E s₀ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  E * Real.exp (⟪u, p.2⟫ + ‖u‖ ^ 2 * (p.1 - s₀))

lemma dx_wl (E s₀ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : dx (wl E s₀ u) = fun p => wl E s₀ u p • innerSL ℝ u := by
  funext p
  refine HasFDerivAt.fderiv ?_
  have h1 : HasFDerivAt (fun y => ⟪u, y⟫ + ‖u‖ ^ 2 * (p.1 - s₀)) (innerSL ℝ u) p.2 :=
    ((innerSL ℝ u).hasFDerivAt).add_const _
  refine (h1.exp.const_mul E).congr_fderiv ?_
  ext v; simp [wl]; ring

lemma Hs.wl (E s₀ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : Hs (wl E s₀ u) := by
  have hc : ∀ n : ℕ, ContDiff ℝ n (Hx.wl E s₀ u) := fun n => by
    unfold Hx.wl
    exact contDiff_const.mul (((((innerSL ℝ u).contDiff.comp contDiff_snd)).add (contDiff_const.mul (contDiff_fst.sub contDiff_const))).exp)
  refine ⟨fun p _ n => (hc n).contDiffAt, fun s y _ => ?_⟩
  have e : lap (Hx.wl E s₀ u) (s, y) = ‖u‖ ^ 2 * Hx.wl E s₀ u (s, y) := by
    have h2 : dx (dx (Hx.wl E s₀ u)) (s, y) = (Hx.wl E s₀ u (s, y) • innerSL ℝ u).smulRight (innerSL ℝ u) := by
      rw [dx_wl]
      refine HasFDerivAt.fderiv ?_
      have h3 : HasFDerivAt (fun y => Hx.wl E s₀ u (s, y)) (dx (Hx.wl E s₀ u) (s, y)) y :=
        (((hc 1).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) y).hasFDerivAt
      rw [dx_wl] at h3
      exact h3.smul_const (innerSL ℝ u)
    simp only [lap, h2, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    have h4 : ∀ i, ⟪u, (e i : EuclideanSpace ℝ (Fin d))⟫ = u i := fun i => by
      rw [e, EuclideanSpace.inner_single_right]; simp
    simp only [h4]
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have h1 : HasDerivAt (fun s => ⟪u, y⟫ + ‖u‖ ^ 2 * (s - s₀)) (‖u‖ ^ 2) s := by
    simpa using ((hasDerivAt_id s).sub_const s₀).const_mul (‖u‖ ^ 2) |>.const_add ⟪u, y⟫
  refine (h1.exp.const_mul E).congr_deriv ?_
  simp only [Hx.wl]; ring

/-! ### Relative derivatives -/

/-- Six relative derivatives. -/
def B6 (C r : ℝ) (x : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (a : ℝ) : Prop :=
  ContDiffAt ℝ (6 : ℕ) f x ∧ ∀ i ≤ 6, ‖iteratedFDeriv ℝ i f x‖ ≤ C * r ^ i * a

variable {C r a b : ℝ} {x : EuclideanSpace ℝ (Fin d)} {f g : EuclideanSpace ℝ (Fin d) → ℝ}

lemma B6.add (hf : B6 C r x f a) (hg : B6 C r x g b) : B6 C r x (fun y => f y + g y) (a + b) := by
  refine ⟨hf.1.add hg.1, fun i hi => ?_⟩
  have h6 : ((i : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ) := by exact_mod_cast hi
  have := iteratedFDeriv_add_apply (hf.1.of_le h6) (hg.1.of_le h6)
  rw [show (fun y => f y + g y) = f + g from rfl, this, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi) (hg.2 i hi))

lemma B6.smul {m : ℝ} (hm : 0 ≤ m) (hf : B6 C r x f a) : B6 C r x (fun y => m * f y) (m * a) := by
  refine ⟨contDiffAt_const.mul hf.1, fun i hi => ?_⟩
  have h6 : ((i : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ) := by exact_mod_cast hi
  rw [show (fun y => m * f y) = m • f from rfl, iteratedFDeriv_const_smul_apply (hf.1.of_le h6), norm_smul, Real.norm_of_nonneg hm]
  exact (mul_le_mul_of_nonneg_left (hf.2 i hi) hm).trans (le_of_eq (by ring))

lemma B6.shift (c : EuclideanSpace ℝ (Fin d)) (hf : B6 C r (x - c) f a) : B6 C r x (fun y => f (y - c)) a := by
  refine ⟨ContDiffAt.comp x (g := f) (f := fun y => y - c) hf.1 (contDiffAt_id.sub contDiffAt_const), fun i hi => ?_⟩
  rw [iteratedFDeriv_comp_sub]; exact hf.2 i hi

lemma B6.mono {C' a' : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ a) (hC0 : 0 ≤ C') (hC : C ≤ C') (ha : a ≤ a') (hf : B6 C r x f a) : B6 C' r x f a' :=
  ⟨hf.1, fun i hi => (hf.2 i hi).trans (by gcongr)⟩

lemma B6.const (hC : 1 ≤ C) (hr : 0 ≤ r) {c : ℝ} (hc : 0 ≤ c) : B6 C r x (fun _ => c) c := by
  refine ⟨contDiffAt_const, fun i _ => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hc, pow_zero, mul_one]
    exact le_mul_of_one_le_left hc hC
  · rw [iteratedFDeriv_const_of_ne hi.ne']; simp; positivity

lemma B6.sum {ι : Type*} (hC : 0 ≤ C) (hr : 0 ≤ r) (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, B6 C r x (f i) (a i)) :
    B6 C r x (fun p => ∑ i ∈ s, f i p) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨contDiffAt_const, fun i _ => ?_⟩
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ)) = 0 from rfl, iteratedFDeriv_zero]; simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma B6.wl {E s₀ s : ℝ} (hE : 0 ≤ E) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ r) (hC : 720 ≤ C) :
    B6 C r x (fun y => Hx.wl E s₀ u (s, y)) (Hx.wl E s₀ u (s, x)) := by
  have hr : 0 ≤ r := (norm_nonneg u).trans hu
  have hf : ContDiff ℝ (6 : ℕ) fun y : EuclideanSpace ℝ (Fin d) => ⟪u, y⟫ + ‖u‖ ^ 2 * (s - s₀) :=
    (innerSL ℝ u).contDiff.add contDiff_const
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪u, x⟫ + ‖u‖ ^ 2 * (s - s₀) := ⟨_, rfl⟩
  have hD : ∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin d) => ⟪u, y⟫ + ‖u‖ ^ 2 * (s - s₀)) x‖ ≤ r ^ j := fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => ⟪u, y⟫ + ‖u‖ ^ 2 * (s - s₀)) = fun _ => innerSL ℝ u := by
      funext y; exact (((innerSL ℝ u).hasFDerivAt).add_const _).fderiv
    rw [← norm_iteratedFDeriv_fderiv, h1]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [norm_iteratedFDeriv_zero, innerSL_apply_norm]; simpa using hu
    · rw [iteratedFDeriv_const_of_ne hk.ne']; simp; positivity
  have h2 : B6 C r x (fun y => Real.exp (⟪u, y⟫ + ‖u‖ ^ 2 * (s - s₀))) (Real.exp q) := by
    refine ⟨(Real.contDiff_exp.comp hf).contDiffAt, fun i hi => ?_⟩
    have key := norm_iteratedFDeriv_comp_le (n := i) (N := (6 : ℕ)) Real.contDiff_exp hf
      (by exact_mod_cast hi) x (C := Real.exp q) (D := r) (fun j _ => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
          Real.norm_of_nonneg (Real.exp_pos _).le, hq]) (fun j hj _ => hD j hj)
    have hfac : ((i.factorial : ℕ) : ℝ) ≤ 720 := by
      exact_mod_cast (Nat.factorial_le hi)
    refine key.trans ?_
    calc _ ≤ C * Real.exp q * r ^ i := by gcongr; exact hfac.trans hC
      _ = _ := by ring
  have := h2.smul hE
  rw [hq] at this; exact this

end UniverseBirth.Hx
