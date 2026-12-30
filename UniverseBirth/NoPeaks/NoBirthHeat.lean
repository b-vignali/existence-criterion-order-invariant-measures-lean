/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthPoint
public import UniverseBirth.NoPeaks.NoBirthBar

/-!
# A barrier made from a solution of the heat equation
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

namespace Heat

section Div

variable {b : ℝ} {g : ℝ → ℝ} {M V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {G : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {Q : EuclideanSpace ℝ (Fin d)}
  {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

theorem act_div' {z : ℝ × EuclideanSpace ℝ (Fin d)} (hg0 : 0 < g z.1) {g' σ : ℝ}
    (hg' : HasDerivAt g g' z.1) (hM : 0 < M z)
    (F : ∀ R, R = (1 - V z * (M z)⁻¹) ^ 2 - (g z.1)⁻¹ ^ 2 * ‖(M z)⁻¹ • G z‖ ^ 2 → 0 < R ∧
      ((V z * (M z)⁻¹ - b * (M z)⁻¹) * R + 2 * (1 - V z * (M z)⁻¹) ^ 2 * (b * (M z)⁻¹ - (V z * (M z)⁻¹) ^ 2) +
        -(2 * g') * (g z.1)⁻¹ ^ 2 * ((g z.1)⁻¹ ^ 2 * ‖(M z)⁻¹ • G z‖ ^ 2) * (1 - V z * (M z)⁻¹) +
        4 * (1 - V z * (M z)⁻¹) * ((g z.1)⁻¹ ^ 2 * ⟪(M z)⁻¹ • G z, (M z)⁻¹ • Q - (V z * (M z)⁻¹) • (M z)⁻¹ • G z⟫) +
        (g z.1)⁻¹ ^ 2 * tr ((M z)⁻¹ • H) * R +
        2 * ((g z.1)⁻¹ ^ 2 * ((g z.1)⁻¹ ^ 2 * ⟪((M z)⁻¹ • H) ((M z)⁻¹ • G z), (M z)⁻¹ • G z⟫)) -
        2 * ((g z.1)⁻¹ ^ 2 * ‖(M z)⁻¹ • G z‖ ^ 2) ^ 2) * (R ^ 2)⁻¹ ≤ -σ)
    (dM : HasFDerivAt M (dv (g z.1 * V z) (G z)) z) (dV₀ : HasFDerivAt V (dv (g z.1 * b) Q) z)
    (dG : HasFDerivAt G (dV (g z.1 • Q) H) z) :
    ∃ (α : ℝ) (G₀ a₁ : EuclideanSpace ℝ (Fin d)) (L₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
    HasFDerivAt (fun z => M z * (1 - V z * (M z)⁻¹) /
      ((1 - V z * (M z)⁻¹) ^ 2 - (‖(M z)⁻¹ • G z‖ / g z.1) ^ 2)) (dv α G₀) z ∧
    HasFDerivAt (fun z => (M z /
      ((1 - V z * (M z)⁻¹) ^ 2 - (‖(M z)⁻¹ • G z‖ / g z.1) ^ 2) / g z.1) • (M z)⁻¹ • G z) (dV a₁ L₁) z ∧
    α + tr L₁ ≤ -(g z.1 * M z * σ) := by
  obtain ⟨t, x⟩ := z
  change 0 < g t at hg0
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
  have F := F R hR
  have hR0 : 0 < R := F.1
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
  have key := mul_le_mul_of_nonneg_left F.2 (mul_pos hg0 hM).le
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
  · ring


end Div

/-- A positive solution `h` of the heat equation with the clock `La`, and `S = |∇h|² / h`. -/
structure Prof (U : Mon d ξ) (Ω : Set (ℝ × 𝔼)) (C : ℝ) (Z : ℝ → ℝ) (h : ℝ × 𝔼 → ℝ) where
  (h1 h2 S S1 S2 : ℝ × 𝔼 → ℝ)
  (Gh Gh1 GS GS1 : ℝ × 𝔼 → 𝔼)
  (Hh HS : ℝ × 𝔼 → 𝔼 →L[ℝ] 𝔼)
  dh : ∀ z ∈ Ω, HasFDerivAt h (dv (-(U.g z.1 * U.La z.1 * h1 z)) (Gh z)) z
  dh1 : ∀ z ∈ Ω, HasFDerivAt h1 (dv (-(U.g z.1 * U.La z.1 * h2 z)) (Gh1 z)) z
  dGh : ∀ z ∈ Ω, HasFDerivAt Gh (dV (-(U.g z.1 * U.La z.1) • Gh1 z) (Hh z)) z
  dS : ∀ z ∈ Ω, HasFDerivAt S (dv (-(U.g z.1 * U.La z.1 * S1 z)) (GS z)) z
  dS1 : ∀ z ∈ Ω, HasFDerivAt S1 (dv (-(U.g z.1 * U.La z.1 * S2 z)) (GS1 z)) z
  dGS : ∀ z ∈ Ω, HasFDerivAt GS (dV (-(U.g z.1 * U.La z.1) • GS1 z) (HS z)) z
  pos : ∀ z ∈ Ω, 0 < h z
  heat : ∀ z ∈ Ω, tr (Hh z) = h1 z
  sq : ∀ z ∈ Ω, S z * h z = ‖Gh z‖ ^ 2
  bh1 : ∀ z ∈ Ω, |h1 z| ≤ C * (Z z.1 * h z)
  bh2 : ∀ z ∈ Ω, |h2 z| ≤ C * (Z z.1 ^ 2 * h z)
  bS : ∀ z ∈ Ω, |S z| ≤ C * (Z z.1 * h z)
  bS1 : ∀ z ∈ Ω, |S1 z| ≤ C * (Z z.1 ^ 2 * h z)
  bS2 : ∀ z ∈ Ω, |S2 z| ≤ C * (Z z.1 ^ 3 * h z)
  bGh : ∀ z ∈ Ω, ‖Gh z‖ ≤ C * (√(Z z.1) * h z)
  bGh1 : ∀ z ∈ Ω, ‖Gh1 z‖ ≤ C * (Z z.1 * √(Z z.1) * h z)
  bGS : ∀ z ∈ Ω, ‖GS z‖ ≤ C * (Z z.1 * √(Z z.1) * h z)
  bGS1 : ∀ z ∈ Ω, ‖GS1 z‖ ≤ C * (Z z.1 ^ 2 * √(Z z.1) * h z)
  bHh : ∀ z ∈ Ω, ‖Hh z‖ ≤ C * (Z z.1 * h z)
  bHS : ∀ z ∈ Ω, ‖HS z‖ ≤ C * (Z z.1 ^ 2 * h z)

/-- The functions of the time in the barrier. -/
structure Clk (U : Mon d ξ) (I : Set ℝ) (Z p Θ : ℝ → ℝ) where
  (Z1 Z2 p1 p2 : ℝ → ℝ)
  dZ : ∀ t ∈ I, HasDerivAt Z (U.g t * Z1 t) t
  dZ1 : ∀ t ∈ I, HasDerivAt Z1 (U.g t * Z2 t) t
  dp : ∀ t ∈ I, HasDerivAt p (U.g t * p1 t) t
  dp1 : ∀ t ∈ I, HasDerivAt p1 (U.g t * p2 t) t
  dΘ : ∀ t ∈ I, HasDerivAt Θ (-(U.g t * (p t * Θ t))) t
  Z0 : ∀ t ∈ I, 0 < Z t
  p0 : ∀ t ∈ I, 0 < p t
  Θ0 : ∀ t ∈ I, 0 < Θ t
  bZ1 : ∀ t ∈ I, |Z1 t| ≤ Z t
  bZ2 : ∀ t ∈ I, |Z2 t| ≤ Z t
  bp1 : ∀ t ∈ I, |p1 t| ≤ 10 * (U.La t * Z t + p t)
  bp2 : ∀ t ∈ I, |p2 t| ≤ 10 * (U.La t * Z t + p t)

section Funs

variable (U : Mon d ξ) {I : Set ℝ} {Z p Θ : ℝ → ℝ} (c : Clk U I Z p Θ) (K : ℝ)

/-- `D = y² + y p`, with `y = La Z`, and its derivatives. The number `e'` is the derivative of `el`. -/
noncomputable def Clk.y (_ : Clk U I Z p Θ) (t : ℝ) : ℝ := U.La t * Z t
noncomputable def Clk.y1 (t : ℝ) : ℝ := (U.el t - U.La t) * Z t + U.La t * c.Z1 t
noncomputable def Clk.y2 (e' t : ℝ) : ℝ := e' * Z t - (U.el t - U.La t) * Z t + 2 * (U.el t - U.La t) * c.Z1 t + U.La t * c.Z2 t
noncomputable def Clk.D (t : ℝ) : ℝ := c.y U t ^ 2 + c.y U t * p t
noncomputable def Clk.D1 (t : ℝ) : ℝ := 2 * c.y U t * c.y1 U t + c.y1 U t * p t + c.y U t * c.p1 t
noncomputable def Clk.D2 (e' t : ℝ) : ℝ := 2 * c.y1 U t ^ 2 + 2 * c.y U t * c.y2 U e' t + c.y2 U e' t * p t + 2 * c.y1 U t * c.p1 t + c.y U t * c.p2 t
noncomputable def Clk.α (t : ℝ) : ℝ := Θ t * (1 + K * c.D U t)
noncomputable def Clk.α1 (t : ℝ) : ℝ := Θ t * (K * c.D1 U t - p t * (1 + K * c.D U t))
noncomputable def Clk.α2 (e' t : ℝ) : ℝ := Θ t * (K * c.D2 U e' t - 2 * p t * (K * c.D1 U t) + (p t ^ 2 - c.p1 t) * (1 + K * c.D U t))
noncomputable def Clk.β (_ : Clk U I Z p Θ) (t : ℝ) : ℝ := -(Θ t * U.La t)
noncomputable def Clk.β1 (_ : Clk U I Z p Θ) (t : ℝ) : ℝ := Θ t * (p t * U.La t - (U.el t - U.La t))
noncomputable def Clk.β2 (e' t : ℝ) : ℝ := Θ t * (-(e' - (U.el t - U.La t)) + 2 * p t * (U.el t - U.La t) - (p t ^ 2 - c.p1 t) * U.La t)

variable {U} {t : ℝ} (ht : t ∈ I)
include ht

lemma Clk.dy : HasDerivAt (c.y U) (U.g t * c.y1 U t) t :=
  ((U.deriv_La t).mul (c.dZ t ht)).congr_deriv (by rw [y1]; ring)

lemma Clk.dy1 {e' : ℝ} (he : HasDerivAt U.el (U.g t * e') t) : HasDerivAt (c.y1 U) (U.g t * c.y2 U e' t) t :=
  (((he.sub (U.deriv_La t)).mul (c.dZ t ht)).add ((U.deriv_La t).mul (c.dZ1 t ht))).congr_deriv (by
    rw [y2]; simp only [Pi.sub_apply]; ring)

lemma Clk.dD : HasDerivAt (c.D U) (U.g t * c.D1 U t) t :=
  (((c.dy ht).pow 2).add ((c.dy ht).mul (c.dp t ht))).congr_deriv (by rw [D1]; ring)

lemma Clk.dD1 {e' : ℝ} (he : HasDerivAt U.el (U.g t * e') t) : HasDerivAt (c.D1 U) (U.g t * c.D2 U e' t) t :=
  (((((c.dy ht).const_mul 2).mul (c.dy1 ht he)).add ((c.dy1 ht he).mul (c.dp t ht))).add ((c.dy ht).mul (c.dp1 t ht))).congr_deriv (by
    rw [D2]; ring)

lemma Clk.dα : HasDerivAt (c.α U K) (U.g t * c.α1 U K t) t :=
  ((c.dΘ t ht).mul (((c.dD ht).const_mul K).const_add 1)).congr_deriv (by rw [α1]; ring)

lemma Clk.dα1 {e' : ℝ} (he : HasDerivAt U.el (U.g t * e') t) : HasDerivAt (c.α1 U K) (U.g t * c.α2 U K e' t) t :=
  ((c.dΘ t ht).mul (((c.dD1 ht he).const_mul K).sub ((c.dp t ht).mul (((c.dD ht).const_mul K).const_add 1)))).congr_deriv (by
    rw [α2]; simp only [Pi.sub_apply, Pi.mul_apply]; ring)

lemma Clk.dβ : HasDerivAt (c.β U) (U.g t * c.β1 U t) t :=
  ((c.dΘ t ht).mul (U.deriv_La t)).fun_neg.congr_deriv (by rw [β1]; ring)

lemma Clk.dβ1 {e' : ℝ} (he : HasDerivAt U.el (U.g t * e') t) : HasDerivAt (c.β1 U) (U.g t * c.β2 U e' t) t :=
  ((c.dΘ t ht).mul (((c.dp t ht).mul (U.deriv_La t)).sub (he.sub (U.deriv_La t)))).congr_deriv (by
    rw [β2]; simp only [Pi.sub_apply, Pi.mul_apply]; ring)

end Funs

section Jets

variable {U : Mon d ξ} {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {C : ℝ} {Z p Θ : ℝ → ℝ} {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (P : Prof U Ω C Z h) {I : Set ℝ}
  (c : Clk U I Z p Θ) (K : ℝ)

/-- **The denominator of the barrier**, and its derivatives. -/
noncomputable def M (z : ℝ × 𝔼) : ℝ := c.α U K z.1 * h z + c.β U z.1 * P.S z
noncomputable def V (z : ℝ × 𝔼) : ℝ := c.α1 U K z.1 * h z + c.β1 U z.1 * P.S z - U.La z.1 * (c.α U K z.1 * P.h1 z + c.β U z.1 * P.S1 z)
noncomputable def b (e' : ℝ) (z : ℝ × 𝔼) : ℝ := c.α2 U K e' z.1 * h z + c.β2 U e' z.1 * P.S z
  - 2 * U.La z.1 * (c.α1 U K z.1 * P.h1 z + c.β1 U z.1 * P.S1 z) - (U.el z.1 - U.La z.1) * (c.α U K z.1 * P.h1 z + c.β U z.1 * P.S1 z)
  + U.La z.1 ^ 2 * (c.α U K z.1 * P.h2 z + c.β U z.1 * P.S2 z)
noncomputable def G (z : ℝ × 𝔼) : 𝔼 := c.α U K z.1 • P.Gh z + c.β U z.1 • P.GS z
noncomputable def Q (z : ℝ × 𝔼) : 𝔼 := c.α1 U K z.1 • P.Gh z + c.β1 U z.1 • P.GS z - U.La z.1 • (c.α U K z.1 • P.Gh1 z + c.β U z.1 • P.GS1 z)
noncomputable def H (z : ℝ × 𝔼) : 𝔼 →L[ℝ] 𝔼 := c.α U K z.1 • P.Hh z + c.β U z.1 • P.HS z

variable {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : z ∈ Ω) (hI : z.1 ∈ I)
include hz hI

lemma dM : HasFDerivAt (M P c K) (dv (U.g z.1 * V P c K z) (G P c K z)) z := by
  refine (dv_add (Jet.dv_mul (dv_time z.2 (c.dα K hI)) (P.dh z hz)) (Jet.dv_mul (dv_time z.2 (c.dβ hI)) (P.dS z hz))).congr_fderiv
    (congrArg₂ dv ?_ ?_)
  · rw [V]; ring
  · rw [G]; module

lemma dG : HasFDerivAt (G P c K) (dV (U.g z.1 • Q P c K z) (H P c K z)) z := by
  refine ((dV_smul (dv_time z.2 (c.dα K hI)) (P.dGh z hz)).add (dV_smul (dv_time z.2 (c.dβ hI)) (P.dGS z hz))).congr_fderiv ?_
  have e0 : (innerSL ℝ (0 : 𝔼)) = 0 := map_zero _
  ext w j
  · simp [Q, H, e0, dV_apply]; ring
  · simp [Q, H, e0, dV_apply]

lemma dV0 {e' : ℝ} (he : HasDerivAt U.el (U.g z.1 * e') z.1) :
    HasFDerivAt (V P c K) (dv (U.g z.1 * b P c K e' z) (Q P c K z)) z := by
  refine (dv_sub (dv_add (Jet.dv_mul (dv_time z.2 (c.dα1 K hI he)) (P.dh z hz)) (Jet.dv_mul (dv_time z.2 (c.dβ1 hI he)) (P.dS z hz)))
    (Jet.dv_mul (dv_time z.2 (U.deriv_La z.1)) (dv_add (Jet.dv_mul (dv_time z.2 (c.dα K hI)) (P.dh1 z hz))
      (Jet.dv_mul (dv_time z.2 (c.dβ hI)) (P.dS1 z hz))))).congr_fderiv (congrArg₂ dv ?_ ?_)
  · rw [b]; ring
  · rw [Q]; module

end Jets

lemma sq_add_smul (a b : ℝ) (x y : 𝔼) : ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * (a * b) * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right]; ring

/-- The normalized form of the scalar quantities. -/
lemma norm_id {v : Fin 18 → ℝ} {L E Z p p1 p2 Z1 Z2 Θ K lv h h1 h2 S S1 S2 trS y y1 y2 D D1 D2 : ℝ}
    (hy : y = L * Z) (hL : L * Z = v 0 * v 1) (hp : p = v 0 * v 2) (hp1 : p1 = v 0 * v 3) (hp2 : p2 = v 0 * v 4) (hE : E = L * v 5)
    (hZ1 : Z1 = Z * v 6) (hZ2 : Z2 = Z * v 7) (hh1 : h1 = Z * h * v 8) (hh2 : h2 = Z ^ 2 * h * v 9) (hS : S = Z * h * v 10)
    (hS1 : S1 = Z ^ 2 * h * v 11) (hS2 : S2 = Z ^ 3 * h * v 12) (htr : trS = Z ^ 2 * h * v 13)
    (hy1 : y1 = (E - L) * Z + L * Z1) (hy2 : y2 = lv * E * Z - (E - L) * Z + 2 * (E - L) * Z1 + L * Z2)
    (hD : D = y ^ 2 + y * p) (hD1 : D1 = 2 * y * y1 + y1 * p + y * p1)
    (hD2 : D2 = 2 * y1 ^ 2 + 2 * y * y2 + y2 * p + 2 * y1 * p1 + y * p2) :
    Θ * (1 + K * D) * h + -(Θ * L) * S = Θ * h * mm (K * v 0) v ∧
    Θ * (K * D1 - p * (1 + K * D)) * h + Θ * (p * L - (E - L)) * S - L * (Θ * (1 + K * D) * h1 + -(Θ * L) * S1) =
      Θ * h * (v 0 * a1 (K * v 0) v) ∧
    Θ * (K * D2 - 2 * p * (K * D1) + (p ^ 2 - p1) * (1 + K * D)) * h +
      Θ * (-(lv * E - (E - L)) + 2 * p * (E - L) - (p ^ 2 - p1) * L) * S
      - 2 * L * (Θ * (K * D1 - p * (1 + K * D)) * h1 + Θ * (p * L - (E - L)) * S1) - (E - L) * (Θ * (1 + K * D) * h1 + -(Θ * L) * S1)
      + L ^ 2 * (Θ * (1 + K * D) * h2 + -(Θ * L) * S2) =
      Θ * h * (v 0 * b1 (K * v 0) v + lv * (v 5 * (v 0 * v 1) * (K * (v 0 * (2 * v 1 + v 2)) - v 10))) ∧
    E * (Θ * (1 + K * D) * h1 + -(Θ * L) * trS) = Θ * h * (v 0 * Heat.h1 (K * v 0) v) ∧
    1 + K * D = al (K * v 0) v ∧ K * D1 - p * (1 + K * D) = v 0 * al1 (K * v 0) v := by
  have y1' : y1 = v 0 * v 1 * j1 v := by rw [hy1, hE, hZ1, j1]; linear_combination (v 5 - 1 + v 6) * hL
  have y2' : y2 = lv * v 5 * (v 0 * v 1) + v 0 * v 1 * j2 v := by
    rw [hy2, hE, hZ1, hZ2, j2]; linear_combination (lv * v 5 - (v 5 - 1) + 2 * (v 5 - 1) * v 6 + v 7) * hL
  have hy' := hy.trans hL
  have D' : D = v 0 ^ 2 * d0 v := by rw [hD, hy', hp, d0]; ring
  have D1' : D1 = v 0 ^ 2 * d1 v := by rw [hD1, hy', y1', hp, hp1, d1]; ring
  have D2' : D2 = v 0 ^ 2 * d2 v + lv * v 5 * (v 0 * v 1) * (v 0 * (2 * v 1 + v 2)) := by
    rw [hD2, hy', y1', y2', hp, hp1, hp2, d2]; ring
  have a' : 1 + K * D = al (K * v 0) v := by rw [D', al]; ring
  have a1' : K * D1 - p * (1 + K * D) = v 0 * al1 (K * v 0) v := by rw [D', D1', al1, al, hp]; ring
  refine ⟨?_, ?_, ?_, ?_, a', a1'⟩
  · rw [D', hS, mm, m1]; linear_combination (-(Θ * h * v 10)) * hL
  · rw [a1', a', hS, hh1, hS1, hE, hp, a1]
    linear_combination (Θ * h * (-(al (K * v 0) v * v 8) + (v 0 * v 2 - (v 5 - 1)) * v 10 + (L * Z + v 0 * v 1) * v 11)) * hL
  · have a2' : K * D2 - 2 * p * (K * D1) + (p ^ 2 - p1) * (1 + K * D) = v 0 * (K * v 0 * d2 v - 2 * v 0 * v 2 * (K * v 0) * d1 v
        + (v 0 * v 2 ^ 2 - v 3) * al (K * v 0) v) + lv * v 5 * (v 0 * v 1) * (K * (v 0 * (2 * v 1 + v 2))) := by
      rw [D2', D1', a', hp, hp1]; ring
    rw [a2', a1', a', hS, hh1, hh2, hS1, hS2, hE, hp, hp1, b1]
    linear_combination (Θ * h * ((-(lv * v 5 - (v 5 - 1)) + 2 * (v 0 * v 2) * (v 5 - 1) - ((v 0 * v 2) ^ 2 - v 0 * v 3)) * v 10
      - 2 * v 0 * al1 (K * v 0) v * v 8 - (v 5 - 1) * al (K * v 0) v * v 8
      + (L * Z + v 0 * v 1) * (-2 * (v 0 * v 2 - (v 5 - 1)) * v 11 + (v 5 - 1) * v 11 + al (K * v 0) v * v 9)
      - ((L * Z) ^ 2 + L * Z * (v 0 * v 1) + (v 0 * v 1) ^ 2) * v 12)) * hL
  · rw [a', hh1, htr, hE, Heat.h1]
    linear_combination (Θ * h * v 5 * (al (K * v 0) v * v 8 - (L * Z + v 0 * v 1) * v 13)) * hL

lemma smul2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b Θ A B C w H ζ : ℝ} {x y : F} (hΘ : 0 ≤ Θ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hw : 0 ≤ w) (hH : 0 ≤ H) (hζ : 0 < ζ)
    (ha : |a| ≤ Θ * A) (hb : |b| * ζ ≤ Θ * B) (hx : ‖x‖ ≤ C * (w * H)) (hy : ‖y‖ ≤ C * (ζ * w * H)) :
    ‖a • x + b • y‖ ≤ (A + B) * C * (w * (Θ * H)) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul ha hx (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hy (abs_nonneg b)
  have h3 := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ C * (w * H))
  linarith

/-- The sizes of the coefficients. -/
lemma Clk.coef {U : Mon d ξ} {I : Set ℝ} {Z p Θ : ℝ → ℝ} (c : Clk U I Z p Θ) {t : ℝ} (hI : t ∈ I) {K ε : ℝ} (hK : 1 ≤ K)
    (hL : 0 < U.La t) (hEL : U.el t ≤ 3 * U.La t) (hε : ε = U.La t * Z t + p t) (hs1 : 100 * (K * ε) ≤ 1) :
    |K * c.D U t| ≤ 1 / 10 ∧ |c.α U K t| ≤ Θ t * 2 ∧ |c.α1 U K t| ≤ Θ t * (3 * ε) ∧ |c.β U t| * Z t ≤ Θ t * ε ∧
    |c.β1 U t| * Z t ≤ Θ t * (3 * ε) := by
  have hZ := c.Z0 _ hI
  have hp := c.p0 _ hI
  have hΘ := c.Θ0 _ hI
  have hE := U.el_pos t
  have q1 := c.bZ1 _ hI; have q3 := c.bp1 _ hI
  obtain ⟨L, hLd⟩ : ∃ L, L = U.La t := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = U.el t := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Z t := ⟨_, rfl⟩
  rw [← hLd, ← hζ] at hε q3
  rw [← hε] at q3
  rw [← hLd] at hL hEL
  rw [← hEd] at hE hEL
  rw [← hζ] at hZ q1 ⊢
  have hy0 : 0 < L * ζ := by positivity
  have hε0 : 0 < ε := by linarith
  have hK0 : 0 < K := by linarith
  have hs4 : ε ≤ 1 / 100 := by have := mul_le_mul_of_nonneg_right hK hε0.le; linarith
  obtain ⟨al', hal'⟩ : ∃ al', al' = 1 + K * c.D U t := ⟨_, rfl⟩
  have hy : c.y U t = L * ζ := by rw [Clk.y, hLd, hζ]
  have hyε : L * ζ ≤ ε := by linarith
  have hpε : p t ≤ ε := by linarith
  have hy1 : |c.y1 U t| ≤ 3 * ε := by
    have : c.y1 U t = (E - L) * ζ + L * c.Z1 t := by rw [Clk.y1, hLd, hEd, hζ]
    rw [this]
    have h1 := abs_le.1 q1
    have h2 := mul_le_mul_of_nonneg_left h1.1 hL.le
    have h3 := mul_le_mul_of_nonneg_left h1.2 hL.le
    have h4 := mul_le_mul_of_nonneg_right hEL hZ.le
    have h5 := mul_pos hE hZ
    rw [abs_le]; constructor <;> linarith
  have hKε : K * ε * ε ≤ 1 / 100 * ε := mul_le_mul_of_nonneg_right (by linarith) hε0.le
  have hD : |K * c.D U t| ≤ 1 / 10 := by
    have : c.D U t = (L * ζ) * ε := by rw [Clk.D, hy, hε]; ring
    rw [this, abs_of_pos (by positivity)]
    have h1 : K * (L * ζ * ε) ≤ K * (ε * ε) := by gcongr
    linarith
  have hD1 : |K * c.D1 U t| ≤ ε := by
    have h1 : |c.D1 U t| ≤ 50 * (ε * ε) := by
      rw [Clk.D1, hy]
      have u1 := mul_le_mul hyε hy1 (abs_nonneg _) hε0.le
      have u2 := mul_le_mul hy1 hpε hp.le (by positivity)
      have u3 := mul_le_mul hyε q3 (abs_nonneg _) hε0.le
      have e1 : |2 * (L * ζ) * c.y1 U t| = 2 * (L * ζ * |c.y1 U t|) := by rw [abs_mul, abs_of_pos (show 0 < 2 * (L * ζ) by positivity)]; ring
      have e2 : |c.y1 U t * p t| = |c.y1 U t| * p t := by rw [abs_mul, abs_of_pos hp]
      have e3 : |L * ζ * c.p1 t| = L * ζ * |c.p1 t| := by rw [abs_mul, abs_of_pos hy0]
      have h2 := abs_add_le (2 * (L * ζ) * c.y1 U t + c.y1 U t * p t) (L * ζ * c.p1 t)
      have h3 := abs_add_le (2 * (L * ζ) * c.y1 U t) (c.y1 U t * p t)
      have h4 := mul_pos hε0 hε0
      linarith
    rw [abs_mul, abs_of_pos hK0]
    have := mul_le_mul_of_nonneg_left h1 hK0.le
    linarith
  have hal : |al'| ≤ 2 := by rw [hal']; have := abs_le.1 hD; rw [abs_le]; constructor <;> linarith
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · rw [Clk.α, ← hal', abs_mul, abs_of_pos hΘ]; exact mul_le_mul_of_nonneg_left hal hΘ.le
  · rw [Clk.α1, ← hal', abs_mul, abs_of_pos hΘ]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hΘ.le
    rw [abs_mul (p t), abs_of_pos hp]
    have := mul_le_mul hpε hal (abs_nonneg _) hε0.le
    linarith
  · rw [Clk.β, abs_neg, abs_mul, abs_of_pos hΘ, ← hLd, abs_of_pos hL, mul_assoc]
    exact mul_le_mul_of_nonneg_left hyε hΘ.le
  · rw [Clk.β1, abs_mul, abs_of_pos hΘ, ← hLd, ← hEd, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hΘ.le
    have : |p t * L - (E - L)| ≤ 3 * L := by
      have h1 : p t * L ≤ 1 * L := mul_le_mul_of_nonneg_right (by linarith) hL.le
      have h2 := mul_pos hp hL
      rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_right this hZ.le
    linarith

set_option maxHeartbeats 1600000 in
/-- **The barrier**: sizes, and sign of the divergence. -/
theorem heat_div (d : ℕ) {C : ℝ} (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {ξ : ℝ} {U : Mon d ξ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {Z p Θ : ℝ → ℝ} {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (P : Prof U Ω C Z h) {I : Set ℝ}
    (c : Clk U I Z p Θ) (z : ℝ × EuclideanSpace ℝ (Fin d)), z ∈ Ω → z.1 ∈ I → 0 < U.La z.1 → U.el z.1 ≤ 3 * U.La z.1 →
    C₀ * (U.La z.1 * Z z.1 + p z.1) ≤ 1 →
    (Θ z.1 * h z / 2 ≤ M P c K z ∧ M P c K z ≤ 2 * (Θ z.1 * h z)) ∧
    |V P c K z| ≤ C₀ * ((U.La z.1 * Z z.1 + p z.1) * (Θ z.1 * h z)) ∧ ‖G P c K z‖ ≤ C₀ * (√(Z z.1) * (Θ z.1 * h z)) ∧
    ∀ g' : ℝ, HasDerivAt U.g g' z.1 → -(U.g z.1 ^ 2) ≤ g' →
      2 * C₀ * (U.La z.1 * Z z.1 + p z.1) ^ 2 ≤ p z.1 + c.p1 z.1 →
      ∃ (α : ℝ) (G₀ a₁ : EuclideanSpace ℝ (Fin d)) (L₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (fun z => M P c K z * (1 - V P c K z * (M P c K z)⁻¹) /
        ((1 - V P c K z * (M P c K z)⁻¹) ^ 2 - (‖(M P c K z)⁻¹ • G P c K z‖ / U.g z.1) ^ 2)) (dv α G₀) z ∧
      HasFDerivAt (fun z => (M P c K z /
        ((1 - V P c K z * (M P c K z)⁻¹) ^ 2 - (‖(M P c K z)⁻¹ • G P c K z‖ / U.g z.1) ^ 2) / U.g z.1) • (M P c K z)⁻¹ • G P c K z) (dV a₁ L₁) z ∧
      α + tr L₁ ≤ -(U.g z.1 * M P c K z * ((p z.1 + c.p1 z.1) / 200)) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have hC2 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have hC1 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B, B = 4000 * (d + 1) * C ^ 3 := ⟨_, rfl⟩
  have hB3 : 4000 * C ^ 3 ≤ B := by
    rw [hB]; have := mul_nonneg hd (by linarith : 0 ≤ C ^ 3); linarith
  have hBd : d * C ≤ B := by
    rw [hB]; have := mul_le_mul_of_nonneg_left hC1 hd; have := mul_nonneg hd (by linarith : 0 ≤ C ^ 3); linarith
  obtain ⟨K, hK, C1, hC1', hpt⟩ := point B (by linarith)
  refine ⟨K, hK, 100 * K + 20 * C + C1, by linarith, ?_⟩
  intro ξ U Ω Z p Θ h P I c z hz hI hL hEL hsm
  have hZ := c.Z0 _ hI
  have hp := c.p0 _ hI
  have hΘ := c.Θ0 _ hI
  have hH := P.pos _ hz
  have hE := U.el_pos z.1
  have b1 := P.bh1 _ hz; have b2 := P.bh2 _ hz; have b3 := P.bS _ hz; have b4 := P.bS1 _ hz; have b5 := P.bS2 _ hz
  have n1 := P.bGh _ hz; have n2 := P.bGh1 _ hz; have n3 := P.bGS _ hz; have n4 := P.bGS1 _ hz
  have n5 := P.bHh _ hz; have n6 := P.bHS _ hz
  have q1 := c.bZ1 _ hI; have q2 := c.bZ2 _ hI; have q3 := c.bp1 _ hI; have q4 := c.bp2 _ hI
  obtain ⟨t, x⟩ := z
  dsimp only at *
  obtain ⟨L, hLd⟩ : ∃ L, L = U.La t := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = U.el t := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Z t := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √ζ := ⟨_, rfl⟩
  obtain ⟨H0, hH0⟩ : ∃ H0, H0 = h (t, x) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Θ t * H0 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L * ζ + p t := ⟨_, rfl⟩
  rw [← hLd] at hL hEL hsm q3 q4 ⊢
  rw [← hEd] at hE hEL
  rw [← hζ] at hZ hsm q1 q2 q3 q4 b1 b2 b3 b4 b5 n1 n2 n3 n4 n5 n6 ⊢
  rw [← hr] at n1 n2 n3 n4 ⊢
  rw [← hH0] at hH b1 b2 b3 b4 b5 n1 n2 n3 n4 n5 n6 ⊢
  rw [← hε] at hsm q3 q4 ⊢
  rw [← hT]
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hZ
  have hr2 : r ^ 2 = ζ := by rw [hr]; exact Real.sq_sqrt hZ.le
  have hT0 : 0 < T := by rw [hT]; positivity
  have hy0 : 0 < L * ζ := by positivity
  have hε0 : 0 < ε := by linarith
  have hK0 : 0 < K := by linarith
  have w1 := mul_pos hK0 hε0
  have w2 := mul_pos (show 0 < C by linarith) hε0
  have w3 := mul_pos (show 0 < C1 by linarith) hε0
  have hs1 : 100 * (K * ε) ≤ 1 := by linarith
  have hs2 : 20 * (C * ε) ≤ 1 := by linarith
  have hs3 : C1 * ε ≤ 1 := by linarith
  have hs4 : ε ≤ 1 / 100 := by have := mul_le_mul_of_nonneg_right hK hε0.le; linarith
  have dvb : ∀ a b k : ℝ, 0 < b → |a| ≤ k * b → |a / b| ≤ k := fun a b k hb h => by
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact h
  obtain ⟨hKD, hα, hα1, hβ, hβ1⟩ := c.coef hI hK (by rwa [← hLd]) (by rwa [← hLd, ← hEd]) (hε.trans (by rw [hLd, hζ])) hs1
  rw [← hζ] at hβ hβ1
  have hT' : ∀ w : ℝ, w * (Θ t * H0) = w * T := fun w => by rw [hT]
  have hC0 : 0 ≤ C := by linarith
  have hCε : C * ε ≤ 1 / 20 := by linarith
  have g1 : ‖G P c K (t, x)‖ ≤ 3 * C * (r * T) := by
    have := smul2 hΘ.le (by norm_num) hε0.le hC0 hr0.le hH.le hZ hα hβ n1 n3
    rw [hT'] at this
    refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hC0) (by positivity))
  have g2 : ‖Q P c K (t, x)‖ ≤ 9 * C * (ε * (r * T)) := by
    have h1 := smul2 hΘ.le (by positivity) (by positivity) hC0 hr0.le hH.le hZ hα1 hβ1 n1 n3
    have h2 := smul2 hΘ.le (by norm_num) hε0.le hC0 (by positivity : 0 ≤ ζ * r) hH.le hZ hα hβ n2 (by
      refine n4.trans (le_of_eq ?_); ring)
    rw [hT'] at h1 h2
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ← hLd, abs_of_pos hL]
    have h3 := mul_le_mul_of_nonneg_left h2 hL.le
    have h4 : L * ((2 + ε) * C * (ζ * r * T)) = (L * ζ) * ((2 + ε) * (C * (r * T))) := by ring
    have h5 : (L * ζ) * ((2 + ε) * (C * (r * T))) ≤ ε * (3 * (C * (r * T))) := by gcongr <;> linarith
    dsimp only
    linarith
  have g3 : ‖H P c K (t, x)‖ ≤ 3 * C * (ζ * T) := by
    have := smul2 hΘ.le (by norm_num) hε0.le hC0 hZ.le hH.le hZ hα hβ n5 (by refine n6.trans (le_of_eq ?_); ring)
    rw [hT'] at this
    refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hC0) (by positivity))
  have g4 : |V P c K (t, x)| ≤ 9 * C * (ε * T) := by
    have h1 := smul2 (F := ℝ) (x := h (t, x)) (y := P.S (t, x)) hΘ.le (by positivity) (by positivity) hC0 (zero_le_one) hH.le hZ hα1 hβ1
      (by rw [← hH0, Real.norm_of_nonneg hH.le, one_mul]; exact le_mul_of_one_le_left hH.le hC) (by rw [mul_one]; exact b3)
    have h2 := smul2 (F := ℝ) (x := P.h1 (t, x)) (y := P.S1 (t, x)) hΘ.le (by norm_num) hε0.le hC0 hZ.le hH.le hZ hα hβ b1 (by
      refine b4.trans (le_of_eq ?_); ring)
    rw [hT'] at h1 h2
    simp only [smul_eq_mul, Real.norm_eq_abs] at h1 h2
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (U.La t), ← hLd, abs_of_pos hL]
    have h3 := mul_le_mul_of_nonneg_left h2 hL.le
    have h4 : L * ((2 + ε) * C * (ζ * T)) = (L * ζ) * ((2 + ε) * (C * T)) := by ring
    have h5 : (L * ζ) * ((2 + ε) * (C * T)) ≤ ε * (3 * (C * T)) := by gcongr <;> linarith
    linarith
  have m0 : T / 2 ≤ M P c K (t, x) := by
    have h1 : M P c K (t, x) = T + K * c.D U t * T - Θ t * (L * P.S (t, x)) := by
      rw [M, Clk.α, Clk.β, ← hH0, ← hLd, hT]; ring
    have h2 := mul_le_mul_of_nonneg_right (abs_le.1 hKD).1 hT0.le
    have h3 : Θ t * (L * P.S (t, x)) ≤ T / 20 := by
      have h4 := mul_le_mul_of_nonneg_left ((abs_le.1 b3).2) hL.le
      have h5 : L * (C * (ζ * H0)) = C * (L * ζ) * H0 := by ring
      have h6 : C * (L * ζ) * H0 ≤ C * ε * H0 := by gcongr; linarith
      have h7 := mul_le_mul_of_nonneg_right hCε hH.le
      have h8 := mul_le_mul_of_nonneg_left (h4.trans (h5.le.trans (h6.trans h7))) hΘ.le
      rw [hT]; linarith
    rw [h1]; linarith
  have m1 : 0 < M P c K (t, x) := by linarith
  obtain ⟨Mz, hMz⟩ : ∃ Mz, Mz = M P c K (t, x) := ⟨_, rfl⟩
  obtain ⟨Vz, hVz⟩ : ∃ Vz, Vz = V P c K (t, x) := ⟨_, rfl⟩
  rw [← hMz] at m0 m1; rw [← hVz] at g4
  have g5 : ‖Mz⁻¹ • G P c K (t, x)‖ ≤ 6 * C * r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 m1).le, inv_mul_le_iff₀ m1]
    refine g1.trans ?_
    have := mul_le_mul_of_nonneg_right m0 (by positivity : 0 ≤ 6 * C * r)
    linarith
  have g6 : ‖Mz⁻¹ • Q P c K (t, x)‖ ≤ 18 * C * (ε * r) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 m1).le, inv_mul_le_iff₀ m1]
    refine g2.trans ?_
    have := mul_le_mul_of_nonneg_right m0 (by positivity : 0 ≤ 18 * C * (ε * r))
    linarith
  have g7 : ‖Mz⁻¹ • H P c K (t, x)‖ ≤ 6 * C * ζ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 m1).le, inv_mul_le_iff₀ m1]
    refine g3.trans ?_
    have := mul_le_mul_of_nonneg_right m0 (by positivity : 0 ≤ 6 * C * ζ)
    linarith
  have g8 : |Vz * Mz⁻¹| ≤ 18 * C * ε := by
    rw [← div_eq_mul_inv, abs_div, abs_of_pos m1, div_le_iff₀ m1]
    refine g4.trans ?_
    have := mul_le_mul_of_nonneg_right m0 (by positivity : 0 ≤ 18 * C * ε)
    linarith
  obtain ⟨kv, hkv⟩ : ∃ kv, kv = Mz⁻¹ • G P c K (t, x) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = E * ⟪kv, Mz⁻¹ • Q P c K (t, x) - (Vz * Mz⁻¹) • kv⟫ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = E * (E * ⟪(Mz⁻¹ • H P c K (t, x)) kv, kv⟫) := ⟨_, rfl⟩
  rw [← hkv] at g5
  have hEζ : E * ζ ≤ 3 * ε := by
    have := mul_le_mul_of_nonneg_right hEL hZ.le
    linarith
  have hub : |u| ≤ B * ε ^ 2 := by
    have h1 : ‖Mz⁻¹ • Q P c K (t, x) - (Vz * Mz⁻¹) • kv‖ ≤ 126 * C ^ 2 * (ε * r) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul (Vz * Mz⁻¹), Real.norm_eq_abs]
      have h2 := mul_le_mul g8 g5 (norm_nonneg _) (by positivity)
      have h3 : C * (ε * r) ≤ C ^ 2 * (ε * r) := mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by norm_num)) (by positivity)
      linarith
    rw [hu, abs_mul, abs_of_pos hE]
    have h4 := (abs_real_inner_le_norm kv (Mz⁻¹ • Q P c K (t, x) - (Vz * Mz⁻¹) • kv)).trans
      (mul_le_mul g5 h1 (norm_nonneg _) (by positivity))
    have h5 := mul_le_mul_of_nonneg_left h4 hE.le
    have h6 : E * (6 * C * r * (126 * C ^ 2 * (ε * r))) = 756 * (C ^ 3 * (ε * (E * r ^ 2))) := by ring
    rw [h6, hr2] at h5
    have h7 : C ^ 3 * (ε * (E * ζ)) ≤ C ^ 3 * (ε * (3 * ε)) := by gcongr
    have h8 := mul_le_mul_of_nonneg_right hB3 (sq_nonneg ε)
    have h9 : 0 ≤ C ^ 3 * ε ^ 2 := by positivity
    linarith
  have hwb : |w| ≤ B * ε ^ 2 := by
    rw [hw, abs_mul, abs_mul, abs_of_pos hE]
    have h1 := (Mz⁻¹ • H P c K (t, x)).le_opNorm kv
    have h2 := (abs_real_inner_le_norm ((Mz⁻¹ • H P c K (t, x)) kv) kv).trans
      (mul_le_mul (h1.trans (mul_le_mul g7 g5 (norm_nonneg _) (by positivity))) g5 (norm_nonneg _) (by positivity))
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hE.le) hE.le
    have h4 : E * (E * (6 * C * ζ * (6 * C * r) * (6 * C * r))) = 216 * (C ^ 3 * ((E * ζ) * (E * r ^ 2))) := by ring
    rw [h4, hr2] at h3
    have h5 : C ^ 3 * ((E * ζ) * (E * ζ)) ≤ C ^ 3 * ((3 * ε) * (3 * ε)) := by gcongr
    have h8 := mul_le_mul_of_nonneg_right hB3 (sq_nonneg ε)
    have h9 : 0 ≤ C ^ 3 * ε ^ 2 := by positivity
    linarith
  have hB1 : 1 ≤ B := by linarith
  have hCB : C ≤ B := by linarith
  have hC2B : C ^ 2 ≤ B := by linarith
  have hr3 : ζ * r * (ζ * r) = ζ ^ 3 := by rw [← hr2]; ring
  obtain ⟨v, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hvB⟩ :
      ∃ v : Fin 18 → ℝ, v 0 = ε ∧ v 1 = L * ζ / ε ∧ v 2 = p t / ε ∧ v 3 = c.p1 t / ε ∧ v 4 = c.p2 t / ε ∧ v 5 = E / L ∧
        v 6 = c.Z1 t / ζ ∧ v 7 = c.Z2 t / ζ ∧ v 8 = P.h1 (t, x) / (ζ * H0) ∧ v 9 = P.h2 (t, x) / (ζ ^ 2 * H0) ∧
        v 10 = P.S (t, x) / (ζ * H0) ∧ v 11 = P.S1 (t, x) / (ζ ^ 2 * H0) ∧ v 12 = P.S2 (t, x) / (ζ ^ 3 * H0) ∧
        v 13 = tr (P.HS (t, x)) / (ζ ^ 2 * H0) ∧ v 14 = ⟪P.Gh (t, x), P.GS (t, x)⟫ / (ζ ^ 2 * H0 ^ 2) ∧
        v 15 = ‖P.GS (t, x)‖ ^ 2 / (ζ ^ 3 * H0 ^ 2) ∧ v 16 = u / ε ^ 2 ∧ v 17 = w / ε ^ 2 ∧ ∀ i, |v i| ≤ B := by
    refine ⟨![ε, L * ζ / ε, p t / ε, c.p1 t / ε, c.p2 t / ε, E / L, c.Z1 t / ζ, c.Z2 t / ζ, P.h1 (t, x) / (ζ * H0), P.h2 (t, x) / (ζ ^ 2 * H0),
      P.S (t, x) / (ζ * H0), P.S1 (t, x) / (ζ ^ 2 * H0), P.S2 (t, x) / (ζ ^ 3 * H0), tr (P.HS (t, x)) / (ζ ^ 2 * H0),
      ⟪P.Gh (t, x), P.GS (t, x)⟫ / (ζ ^ 2 * H0 ^ 2), ‖P.GS (t, x)‖ ^ 2 / (ζ ^ 3 * H0 ^ 2), u / ε ^ 2, w / ε ^ 2],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i => ?_⟩
    have k0 : |ε| ≤ B := by rw [abs_of_pos hε0]; linarith
    have k1 : |L * ζ / ε| ≤ B := dvb _ _ _ hε0 (by rw [abs_of_pos hy0]; have := mul_le_mul_of_nonneg_right hB1 hε0.le; linarith)
    have k2 : |p t / ε| ≤ B := dvb _ _ _ hε0 (by rw [abs_of_pos hp]; have := mul_le_mul_of_nonneg_right hB1 hε0.le; linarith)
    have hB10 := mul_le_mul_of_nonneg_right (show 10 ≤ B by linarith) hε0.le
    have k5 : |E / L| ≤ B := dvb _ _ _ hL (by rw [abs_of_pos hE]; have := mul_le_mul_of_nonneg_right (show 3 ≤ B by linarith) hL.le; linarith)
    have hBζ := mul_le_mul_of_nonneg_right hB1 hZ.le
    have k13 : |tr (P.HS (t, x))| ≤ B * (ζ ^ 2 * H0) := by
      refine (abs_tr_le _).trans ((mul_le_mul_of_nonneg_left n6 hd).trans ?_)
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBd (by positivity)
    have k14 : |⟪P.Gh (t, x), P.GS (t, x)⟫| ≤ B * (ζ ^ 2 * H0 ^ 2) := by
      refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul n1 n3 (norm_nonneg _) (by positivity)).trans ?_)
      calc _ = C ^ 2 * (ζ * r ^ 2 * H0 ^ 2) := by ring
        _ = C ^ 2 * (ζ ^ 2 * H0 ^ 2) := by rw [hr2]; ring
        _ ≤ _ := by gcongr
    have k15 : |‖P.GS (t, x)‖ ^ 2| ≤ B * (ζ ^ 3 * H0 ^ 2) := by
      rw [abs_of_nonneg (sq_nonneg _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) n3 2).trans ?_
      calc _ = C ^ 2 * (ζ * r * (ζ * r) * H0 ^ 2) := by ring
        _ = C ^ 2 * (ζ ^ 3 * H0 ^ 2) := by rw [hr3]
        _ ≤ _ := by gcongr
    have kk : ∀ a w : ℝ, 0 < w → |a| ≤ C * w → |a / w| ≤ B := fun a w hw h =>
      dvb _ _ _ hw (h.trans (mul_le_mul_of_nonneg_right hCB hw.le))
    fin_cases i
    exacts [k0, k1, k2, dvb _ _ _ hε0 (q3.trans hB10), dvb _ _ _ hε0 (q4.trans hB10), k5, dvb _ _ _ hZ (q1.trans (by linarith)),
      dvb _ _ _ hZ (q2.trans (by linarith)), kk _ _ (by positivity) b1, kk _ _ (by positivity) b2, kk _ _ (by positivity) b3,
      kk _ _ (by positivity) b4, kk _ _ (by positivity) b5, dvb _ _ _ (by positivity) k13, dvb _ _ _ (by positivity) k14,
      dvb _ _ _ (by positivity) k15, dvb _ _ _ (by positivity) hub, dvb _ _ _ (by positivity) hwb]
  have mc : ∀ {a b c : ℝ}, b ≠ 0 → c = a / b → a = b * c := fun hb h => by rw [h]; field_simp
  have hidd := fun lv : ℝ => norm_id (v := v) (L := L) (E := E) (Z := ζ) (p := p t) (p1 := c.p1 t) (p2 := c.p2 t) (Z1 := c.Z1 t) (Z2 := c.Z2 t)
    (Θ := Θ t) (K := K) (lv := lv) (h := H0) (h1 := P.h1 (t, x)) (h2 := P.h2 (t, x)) (S := P.S (t, x)) (S1 := P.S1 (t, x)) (S2 := P.S2 (t, x))
    (trS := tr (P.HS (t, x))) (y := c.y U t) (y1 := c.y1 U t) (y2 := c.y2 U (lv * E) t) (D := c.D U t) (D1 := c.D1 U t) (D2 := c.D2 U (lv * E) t)
    (by rw [Clk.y, hLd, hζ]) (by rw [hv0]; exact mc hε0.ne' hv1) (by rw [hv0]; exact mc hε0.ne' hv2) (by rw [hv0]; exact mc hε0.ne' hv3)
    (by rw [hv0]; exact mc hε0.ne' hv4) (mc hL.ne' hv5) (mc hZ.ne' hv6) (mc hZ.ne' hv7) (mc (by positivity) hv8) (mc (by positivity) hv9)
    (mc (by positivity) hv10) (mc (by positivity) hv11) (mc (by positivity) hv12) (mc (by positivity) hv13)
    (by rw [Clk.y1, hLd, hEd, hζ]) (by rw [Clk.y2, hLd, hEd, hζ]) (by rw [Clk.D]) (by rw [Clk.D1]) (by rw [Clk.D2])
  have i1 : Mz = T * mm (K * v 0) v := by rw [hMz, M, Clk.α, Clk.β, ← hLd, ← hH0, (hidd 0).1, hT]
  have i2 : Vz = T * (v 0 * a1 (K * v 0) v) := by rw [hVz, V, Clk.α, Clk.β, Clk.α1, Clk.β1, ← hLd, ← hEd, ← hH0, (hidd 0).2.1, hT]
  have i4 : ‖G P c K (t, x)‖ ^ 2 = T ^ 2 * (ζ * nn (K * v 0) v) := by
    have e1 : ‖P.Gh (t, x)‖ ^ 2 = ζ * H0 * v 10 * H0 := by rw [← P.sq _ hz, ← hH0, ← mc (by positivity) hv10]
    have e2 := mc (by positivity) hv14
    have e3 := mc (by positivity) hv15
    have e4 : L * ζ = v 0 * v 1 := by rw [hv0]; exact mc hε0.ne' hv1
    rw [G, sq_add_smul, e1, e2, e3, Clk.α, Clk.β, (hidd 0).2.2.2.2.1, ← hLd, nn, hT]
    linear_combination (Θ t ^ 2 * H0 ^ 2 * ζ * (-2 * al (K * v 0) v * v 14 + (L * ζ + v 0 * v 1) * v 15)) * e4
  have hnn : 0 ≤ nn (K * v 0) v := by
    by_contra h
    have := mul_neg_of_pos_of_neg (pow_pos hT0 2) (mul_neg_of_pos_of_neg hZ (not_le.1 h))
    linarith [sq_nonneg ‖G P c K (t, x)‖]
  have hE' : (U.g t)⁻¹ ^ 2 = E := by rw [hEd]; rfl
  have hv01 : 1 ≤ v 1 + v 2 := by rw [hv1, hv2, ← add_div, ← hε, div_self hε0.ne']
  have key := fun lv hlv => hpt v hvB (by rw [hv0]; exact hε0.le) (by rw [hv1]; positivity) (by rw [hv2]; positivity) hv01
    (by rw [hv5]; positivity) hnn (by rw [hv0]; exact hs3) lv hlv
  have hm2 : Mz ≤ 2 * T := by
    have := ((key 0 (by norm_num)).2 _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl).2.1
    rw [i1]; have := mul_le_mul_of_nonneg_left this hT0.le; linarith
  have hKC : 100 * K + 20 * C + C1 ≥ 9 * C := by linarith
  refine ⟨⟨by rw [← hMz]; exact m0, by rw [← hMz]; exact hm2⟩, ?_, ?_, ?_⟩
  · rw [← hVz]; exact g4.trans (mul_le_mul_of_nonneg_right hKC (by positivity))
  · exact g1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  intro g' hg' hgg hbig
  have hg0 := U.g_pos t
  obtain ⟨lv, hlv⟩ : ∃ lv, lv = -(2 * g') * (U.g t)⁻¹ ^ 2 := ⟨_, rfl⟩
  have hlv2 : lv ≤ 2 := by
    rw [hlv, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  have hel : HasDerivAt U.el (U.g t * (lv * E)) t := by
    refine ((hg'.fun_inv hg0.ne').pow 2).congr_deriv ?_
    rw [hlv, ← hE']; field_simp; push_cast; linear_combination (-(2 * g')) * mul_inv_cancel₀ hg0.ne'
  refine act_div' (b := b P c K (lv * E) (t, x)) (Q := Q P c K (t, x)) (H := H P c K (t, x)) hg0 hg' (by rw [← hMz]; exact m1) ?_
    (dM P c K hz hI) (dV0 P c K hz hI hel) (dG P c K hz hI)
  intro R hR
  dsimp only at hR ⊢
  have i3 : b P c K (lv * E) (t, x) = T * (v 0 * Heat.b1 (K * v 0) v + lv * (v 5 * (v 0 * v 1) * (K * (v 0 * (2 * v 1 + v 2)) - v 10))) := by
    rw [b, Clk.α, Clk.β, Clk.α1, Clk.β1, Clk.α2, Clk.β2, ← hLd, ← hEd, ← hH0, (hidd lv).2.2.1, hT]
  have i5 : E * tr (H P c K (t, x)) = T * (v 0 * Heat.h1 (K * v 0) v) := by
    rw [H, tr_add, tr_smul, tr_smul, P.heat _ hz, Clk.α, Clk.β, ← hLd, (hidd 0).2.2.2.1, hT]
  have hmm : 0 < mm (K * v 0) v := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hT0.le (not_lt.1 h)
    rw [← i1] at this; linarith
  have e4 : E * ζ = v 5 * (v 0 * v 1) := by
    rw [mc hL.ne' hv5, hv0, ← mc hε0.ne' hv1]; ring
  have key' := (key lv hlv2).2 (Vz * Mz⁻¹) (b P c K (lv * E) (t, x) * Mz⁻¹) (E * ‖kv‖ ^ 2) (E * tr (Mz⁻¹ • H P c K (t, x))) R (mm (K * v 0) v)
    rfl (by rw [i1, i2]; field_simp) (by rw [i1, i3]; field_simp) (by
      rw [hkv, norm_smul, mul_pow, i4, Real.norm_eq_abs, sq_abs, i1, ← e4]; field_simp) (by
      rw [tr_smul, mul_left_comm, i5, i1]; field_simp) (by
      rw [hR, ← hMz, ← hVz, ← hkv, hE'])
  obtain ⟨-, -, hR2, hfin⟩ := key'
  have e5 : v 0 ^ 2 * v 16 = u := by rw [hv0, hv16]; field_simp
  have e6 : v 0 ^ 2 * v 17 = w := by rw [hv0, hv17]; field_simp
  have e7 : v 0 * (v 2 + v 3) = p t + c.p1 t := by rw [hv0, hv2, hv3]; field_simp
  rw [e5, e6, e7] at hfin
  refine ⟨by linarith, ?_⟩
  rw [hE'] at hlv
  rw [← hMz, ← hVz, ← hkv, hE', ← hlv, ← hu, ← hw]
  refine hfin (le_trans ?_ hbig)
  rw [hv0]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)

end Heat

end UniverseBirth
