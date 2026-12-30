/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.Outline
public import UniverseBirth.OneStep.MonotoneDensity
public import UniverseBirth.Threshold.Birth.RegularScale

/-!
# One step under a barrier: the region, the barrier extended to all the events, and its derivative
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

open Mink

variable {d : ℕ} {ξ : ℝ}

/-- The radius of a ball that contains the region. -/
noncomputable def Reg.rad (U : Reg d) (T c lam ρ : ℝ) : ℝ :=
  ρ + 2 * (|U.start T lam| + |U.time (T + c + 1)|)

/-- `lam` is large. All the quantities are bounded by powers of `e^{lam / 16}`. -/
structure BigLam (U : Mon d ξ) (T c lam ρ : ℝ) : Prop where
  c0 : 0 ≤ c
  lam_ge : 32000 ≤ lam
  c_le : c + 10 ≤ lam / 16
  start_ge : U.v U.η₁ ≤ T - 3 / 2 * lam
  g_up : ∀ t, U.η₁ ≤ t → U.v t ≤ T + c + 1 → U.g t ≤ Real.exp (lam / 16)
  g_dn : (Real.exp (lam / 16))⁻¹ ≤ U.g₀
  ρ_ge : 2 ≤ ρ
  R_le : U.rad T c lam ρ + 3 ≤ Real.exp (lam / 16)
  volA : (4 * (U.rad T c lam ρ + 1)) ^ (d + 1) ≤ Real.exp (lam / 16)
  sect : 16 * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (U.rad T c lam ρ + 2))).toReal ≤
    Real.exp (lam / 16)

section Region

variable {U : Reg d} {T c lam ρ : ℝ}

lemma isOpen_cone : IsOpen (U.cone T lam ρ) := by
  have h1 : Continuous fun z : Mink d => z.t := continuous_fst
  have h2 : Continuous fun z : Mink d => z.x := continuous_snd
  exact (isOpen_lt continuous_const h1).inter
    (isOpen_lt h2.norm (continuous_const.add (h1.sub continuous_const)))

lemma upper_cone : IsUpperSet (U.cone T lam ρ) := by
  intro z w hzw hz
  have h1 : ‖w.x - z.x‖ ≤ w.t - z.t := hzw
  have h2 : ‖w.x‖ ≤ ‖z.x‖ + ‖w.x - z.x‖ := by
    have := norm_add_le z.x (w.x - z.x); rwa [add_sub_cancel] at this
  have h3 := norm_nonneg (w.x - z.x)
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

lemma isOpen_slab : IsOpen (U.slab T c lam ρ) :=
  isOpen_cone.inter (isOpen_lt (U.v_continuous.comp continuous_fst) continuous_const)

lemma convex_slab : Convex ℝ (U.slab T c lam ρ) := by
  intro z hz w hw a b ha hb hab
  have e1 : (a • z + b • w : Mink d).t = a * z.t + b * w.t := rfl
  have e2 : (a • z + b • w : Mink d).x = a • z.x + b • w.x := rfl
  obtain ⟨⟨z1, z2⟩, z3⟩ := hz
  obtain ⟨⟨w1, w2⟩, w3⟩ := hw
  have key : ∀ {p q r : ℝ}, p < r → q < r → a * p + b * q < r := fun {p q r} h1 h2 => by
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h] at hab ⊢; have : b = 1 := by linarith
      rw [this]; linarith
    · have h3 := mul_lt_mul_of_pos_left h1 h
      have h4 := mul_le_mul_of_nonneg_left h2.le hb
      have : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
      linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e1]
    have := key (neg_lt_neg z1) (neg_lt_neg w1)
    linarith
  · rw [e1, e2]
    have h1 := norm_add_le (a • z.x) (b • w.x)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h1
    have h2 := key (r := ρ - U.start T lam) (p := ‖z.x‖ - z.t) (q := ‖w.x‖ - w.t) (by linarith) (by linarith)
    linarith
  · change U.v (a • z + b • w : Mink d).t < _
    rw [e1]
    have h1 : z.t < U.time (T + c + 1) := U.v_strictMono.lt_iff_lt.1 (by rwa [U.v_time])
    have h2 : w.t < U.time (T + c + 1) := U.v_strictMono.lt_iff_lt.1 (by rwa [U.v_time])
    have := U.v_strictMono (key h1 h2)
    rwa [U.v_time] at this

lemma slab_bdd {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : ‖z‖ ≤ U.rad T c lam ρ := by
  obtain ⟨⟨z1, z2⟩, z3⟩ := hz
  have h1 : z.t < U.time (T + c + 1) := U.v_strictMono.lt_iff_lt.1 (by rwa [U.v_time])
  have a1 := neg_abs_le (U.start T lam)
  have a2 := le_abs_self (U.time (T + c + 1))
  have a3 := abs_nonneg (U.start T lam)
  have a4 := abs_nonneg (U.time (T + c + 1))
  have a5 : 0 ≤ ‖z.x‖ := norm_nonneg _
  have a6 := neg_abs_le (U.start T lam)
  refine max_le ?_ ?_
  · change |z.t| ≤ _
    rw [Reg.rad, abs_le]
    by_cases hρ : 0 ≤ ρ
    · constructor <;> linarith
    · constructor <;> linarith
  · change ‖z.x‖ ≤ _
    rw [Reg.rad]; linarith

end Region

namespace Bar

variable {U : Mon d ξ} {T c lam ρ : ℝ} (S : Bar U.toReg T c lam ρ) (hB : BigLam U T c lam ρ)

include hB in
lemma x_ge : 2001 ≤ Real.exp (lam / 16) := by
  have := Real.add_one_le_exp (lam / 16); linarith [hB.lam_ge]

lemma after {z : Mink d} (hB : BigLam U T c lam ρ) (hz : z ∈ U.slab T c lam ρ) : U.η₁ ≤ z.t :=
  (U.le_time_iff.2 hB.start_ge).trans hz.1.1.le

lemma M_pos {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : 0 < S.M z := (Real.exp_pos _).trans_le (S.M_ge z hz)

lemma W_pos {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : 0 < S.W z := div_pos (Real.exp_pos _) (S.M_pos hz)

include hB in
lemma g_le {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : U.g z.t ≤ Real.exp (lam / 16) :=
  hB.g_up _ (after hB hz) hz.2.le

include hB in
lemma g_ge (t : ℝ) : (Real.exp (lam / 16))⁻¹ ≤ U.g t := hB.g_dn.trans (U.g_ge t)

/-- The derivative of the barrier. -/
noncomputable def W' (z : Mink d) : Mink d →L[ℝ] ℝ := dv (S.W z * (S.P z * U.g z.t)) (-(S.W z • S.k z))

lemma hasDeriv_W {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : HasFDerivAt S.W (S.W' z) z := by
  have hM := S.M_pos hz
  have h1 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => Real.exp (U.v q.1 - T))
      (dv (Real.exp (U.v z.t - T) * U.g z.t) 0) (z.t, z.x) :=
    dv_time (h := fun η => Real.exp (U.v η - T)) z.x ((U.deriv_v z.t).sub_const T).exp
  have h2 := dv_inv (S.deriv z hz) hM.ne'
  have h3 := Jet.dv_mul h1 h2
  have h4 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) => S.W q) _ z := h3.congr_of_eventuallyEq
    (Eventually.of_forall fun q => div_eq_mul_inv _ _)
  refine h4.congr_fderiv ?_
  have hW : S.W z = Real.exp (U.v z.t - T) * (S.M z)⁻¹ := div_eq_mul_inv _ _
  rw [W', hW]
  have hE := Real.exp_pos (U.v z.t - T)
  refine ContinuousLinearMap.ext fun w => ?_
  have e1 := dv_apply (Real.exp (U.v z.t - T) * (S.M z)⁻¹ * (S.P z * U.g z.t))
    (-((Real.exp (U.v z.t - T) * (S.M z)⁻¹) • S.k z)) w
  refine Eq.trans ?_ e1.symm
  refine (dv_apply _ _ w).trans ?_
  change (Real.exp (U.v z.t - T) * U.g z.t * (S.M z)⁻¹ +
      Real.exp (U.v z.t - T) * (-(S.M z * ((1 - S.P z) * U.g z.t)) / S.M z ^ 2)) * w.1 +
    ⟪(S.M z)⁻¹ • (0 : EuclideanSpace ℝ (Fin d)) +
      Real.exp (U.v z.t - T) • (-1 / S.M z ^ 2) • S.M z • S.k z, w.2⟫ = _
  simp only [inner_add_left, real_inner_smul_left, inner_neg_left, inner_zero_left]
  field_simp
  ring

/-- The square of the slope, divided by `(W g) ^ 2`. -/
noncomputable def Q (z : Mink d) : ℝ := S.P z ^ 2 - (‖S.k z‖ / U.g z.t) ^ 2
/-- The slope. -/
noncomputable def σ (z : Mink d) : ℝ := S.W z * U.g z.t * √(S.Q z)
/-- The direction. -/
noncomputable def p (z : Mink d) : EuclideanSpace ℝ (Fin d) := (U.g z.t * √(S.Q z))⁻¹ • S.k z
/-- The field, divided by `exp T`. -/
noncomputable def Y (z : Mink d) : Mink d :=
  (S.M z * S.P z / S.Q z, (S.M z / S.Q z / U.g z.t) • S.k z)

lemma g_pos (t : ℝ) : 0 < U.g t := U.g₀_pos.trans_le (U.g_ge t)

lemma Q_bd {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : 3 / 16 ≤ S.Q z ∧ S.Q z ≤ 4 := by
  have h1 := S.P_ge z hz
  have h2 := S.P_le z hz
  have hg := g_pos (U := U) z.t
  have h3 : ‖S.k z‖ / U.g z.t ≤ 1 / 4 := by rw [div_le_iff₀ hg]; linarith [S.k_le z hz]
  have h4 : 0 ≤ ‖S.k z‖ / U.g z.t := by positivity
  rw [Q]; constructor <;> nlinarith

lemma sQ_bd {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : 2 / 5 ≤ √(S.Q z) ∧ √(S.Q z) ≤ 2 := by
  have h := S.Q_bd hz
  exact ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩⟩

lemma lf_p {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : lf (S.p z) = S.P z / √(S.Q z) := by
  have hQ : 0 < S.Q z := by linarith [(S.Q_bd hz).1]
  have hs := Real.sqrt_pos.2 hQ
  have hN : 0 < S.P z := by linarith [S.P_ge z hz]
  have hg := g_pos (U := U) z.t
  have h1 : lf (S.p z) ^ 2 = (S.P z / √(S.Q z)) ^ 2 := by
    rw [lf_sq, p, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, inv_pow, mul_pow, Real.sq_sqrt hQ.le]
    have eN : S.P z ^ 2 = S.Q z + (‖S.k z‖ / U.g z.t) ^ 2 := by rw [Q]; ring
    rw [eN]; field_simp
  exact (pow_left_inj₀ (zero_le_one.trans (one_le_lf _)) (by positivity) two_ne_zero).1 h1

lemma W'_apply (z w : Mink d) : S.W' z w = S.W z * (S.P z * U.g z.t * w.t - ⟪S.k z, w.x⟫) := by
  refine (dv_apply (S.W z * (S.P z * U.g z.t)) (-(S.W z • S.k z)) (w : ℝ × EuclideanSpace ℝ (Fin d))).trans ?_
  rw [inner_neg_left, real_inner_smul_left]
  change _ * w.t + -(_ * ⟪S.k z, w.x⟫) = _
  ring

lemma grad {z : Mink d} (hz : z ∈ U.slab T c lam ρ) (w : Mink d) :
    S.W' z w = S.σ z * (boost (-(S.p z)) w).t := by
  have hs := Real.sqrt_pos.2 (show 0 < S.Q z by linarith [(S.Q_bd hz).1])
  have hg := g_pos (U := U) z.t
  rw [W'_apply, boost_apply]
  change _ = S.σ z * (lf (-S.p z) * w.t + ⟪-S.p z, w.x⟫)
  rw [lf_neg, S.lf_p hz, inner_neg_left]
  conv_rhs => rw [p, real_inner_smul_left, σ]
  field_simp
  ring

lemma W'_nonneg {z : Mink d} (hz : z ∈ U.slab T c lam ρ) {w : Mink d} (hw : ‖w.x‖ ≤ w.t) : 0 ≤ S.W' z w := by
  have hg := g_pos (U := U) z.t
  rw [W'_apply]
  refine mul_nonneg (S.W_pos hz).le ?_
  have h1 := S.P_ge z hz
  have h2 := real_inner_le_norm (S.k z) w.x
  have h3 := mul_le_mul (S.k_le z hz) hw (norm_nonneg _) (by positivity)
  have h4 : 0 ≤ w.t := (norm_nonneg _).trans hw
  have h5 : 1 / 2 * (U.g z.t * w.t) ≤ S.P z * (U.g z.t * w.t) := mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith [mul_nonneg hg.le h4]

lemma field_eq {z : Mink d} (hz : z ∈ U.slab T c lam ρ) :
    ((U.g z.t * Real.exp (U.v z.t)) / S.σ z) • boost (S.p z) (time 1) = Real.exp T • S.Y z := by
  have hQ : 0 < S.Q z := by linarith [(S.Q_bd hz).1]
  have hs := Real.sqrt_pos.2 hQ
  have hg := g_pos (U := U) z.t
  have hM := S.M_pos hz
  have hsq := Real.sq_sqrt hQ.le
  have e1 : (U.g z.t * Real.exp (U.v z.t)) / S.σ z = Real.exp T * S.M z / √(S.Q z) := by
    have hE : Real.exp (U.v z.t) = Real.exp T * Real.exp (U.v z.t - T) := by rw [← Real.exp_add]; congr 1; ring
    have := Real.exp_pos (U.v z.t - T)
    rw [σ, W, hE]; field_simp
  have eb : boost (S.p z) (time 1) = (lf (S.p z), S.p z) := by
    refine Mink.ext ?_ ?_
    · change lf (S.p z) * 1 + ⟪S.p z, (0 : EuclideanSpace ℝ (Fin d))⟫ = _
      rw [inner_zero_right]; change _ = lf (S.p z); ring
    · change (0 : EuclideanSpace ℝ (Fin d)) + (1 + ⟪S.p z, (0 : EuclideanSpace ℝ (Fin d))⟫ / (lf (S.p z) + 1)) • S.p z = S.p z
      rw [inner_zero_right]; simp
  rw [eb, e1]
  refine Mink.ext ?_ ?_
  · change Real.exp T * S.M z / √(S.Q z) * lf (S.p z) = Real.exp T * (S.M z * S.P z / S.Q z)
    rw [S.lf_p hz]
    conv_rhs => rw [← hsq]
    field_simp
  · change (Real.exp T * S.M z / √(S.Q z)) • S.p z = Real.exp T • ((S.M z / S.Q z / U.g z.t) • S.k z)
    rw [p, smul_smul, smul_smul]
    congr 1
    conv_rhs => rw [← hsq]
    field_simp

/-! ### The bounds -/

include hB in
lemma v_sub_le {a b : ℝ} (ha : U.η₁ ≤ a) (hab : a ≤ b) (hb : U.v b ≤ T + c + 1) :
    U.v b - U.v a ≤ Real.exp (lam / 16) * (b - a) := by
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b) U.v_continuous.continuousOn
    (fun t _ => (U.deriv_v t).differentiableAt.differentiableWithinAt) (fun t ht => ?_) a
    (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  have ht := interior_subset ht
  rw [(U.deriv_v t).deriv]
  exact hB.g_up t (ha.trans ht.1) ((U.v_strictMono.monotone ht.2).trans hb)

lemma abs_t_le (z w : Mink d) : |z.t - w.t| ≤ ‖z - w‖ := norm_fst_le (z - w : ℝ × EuclideanSpace ℝ (Fin d))
lemma norm_x_le (z w : Mink d) : ‖z.x - w.x‖ ≤ ‖z - w‖ := norm_snd_le (z - w : ℝ × EuclideanSpace ℝ (Fin d))

include hB in
lemma abs_v_le {z w : Mink d} (hz : z ∈ U.slab T c lam ρ) (hw : w ∈ U.slab T c lam ρ) :
    |U.v z.t - U.v w.t| ≤ Real.exp (lam / 16) * ‖z - w‖ := by
  have hx := Real.exp_pos (lam / 16)
  have h0 := abs_t_le z w
  rcases le_total z.t w.t with h | h
  · have h1 := v_sub_le hB (after hB hz) h hw.2.le
    have h2 := U.v_strictMono.monotone h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h0
    exact h1.trans (mul_le_mul_of_nonneg_left h0 hx.le)
  · have h1 := v_sub_le hB (after hB hw) h hz.2.le
    have h2 := U.v_strictMono.monotone h
    rw [abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith)] at h0
    exact h1.trans (mul_le_mul_of_nonneg_left h0 hx.le)

lemma ex_pow (n : ℕ) : Real.exp (lam / 16) ^ n = Real.exp (n * (lam / 16)) := by rw [← Real.exp_nat_mul]

lemma W_le_exp {z : Mink d} (hz : z ∈ U.slab T c lam ρ) :
    S.W z ≤ Real.exp (U.v z.t - T) * Real.exp (lam / 16) := by
  have h1 := S.M_ge z hz
  have h2 : (S.M z)⁻¹ ≤ Real.exp (lam / 16) := by
    refine inv_le_of_inv_le₀ (Real.exp_pos _) ?_
    rwa [← Real.exp_neg]
  rw [W, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

include hB in
lemma W_le {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : S.W z ≤ Real.exp (lam / 16) ^ 2 := by
  refine (S.W_le_exp hz).trans ?_
  rw [sq]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
  have h : U.v z.t < T + c + 1 := hz.2
  linarith [hB.c_le]

/-- The derivative of the logarithm of the barrier. -/
noncomputable def L (z : Mink d) : Mink d →L[ℝ] ℝ := dv (S.P z * U.g z.t) (-S.k z)

lemma L_le {z : Mink d} (hB : BigLam U T c lam ρ) (hz : z ∈ U.slab T c lam ρ) :
    ‖S.L z‖ ≤ 3 * Real.exp (lam / 16) := by
  have hg := g_pos (U := U) z.t
  have h1 := g_le hB hz
  have h2 := S.P_ge z hz
  refine (norm_dv_le (S.P z * U.g z.t) (-S.k z)).trans ?_
  rw [norm_neg, abs_of_pos (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right (S.P_le z hz) hg.le
  linarith [S.k_le z hz]

lemma W'_eq (z : Mink d) : S.W' z = S.W z • S.L z := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [W'_apply]
  change _ = S.W z * dv (S.P z * U.g z.t) (-S.k z) (w : ℝ × EuclideanSpace ℝ (Fin d))
  have h := dv_apply (S.P z * U.g z.t) (-S.k z) (w : ℝ × EuclideanSpace ℝ (Fin d))
  rw [inner_neg_left] at h
  exact congrArg _ h.symm

/-- The logarithm of the barrier is Lipschitz. -/
lemma logW_le (hB : BigLam U T c lam ρ) {z w : Mink d} (hz : z ∈ U.slab T c lam ρ) (hw : w ∈ U.slab T c lam ρ) :
    |Real.log (S.W z) - Real.log (S.W w)| ≤ 3 * Real.exp (lam / 16) * ‖z - w‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun z => Real.log (S.W z))
    (f' := S.L) (s := U.slab T c lam ρ) (C := 3 * Real.exp (lam / 16))
    (x := w) (y := z) (fun q hq => by
      have h1 := (S.hasDeriv_W hq).log (S.W_pos hq).ne'
      rw [W'_eq, smul_smul, inv_mul_cancel₀ (S.W_pos hq).ne', one_smul] at h1
      exact h1.hasFDerivWithinAt) (fun q hq => S.L_le hB hq) convex_slab hw hz
  exact h

lemma W_lip (hB : BigLam U T c lam ρ) {z w : Mink d} (hz : z ∈ U.slab T c lam ρ) (hw : w ∈ U.slab T c lam ρ) :
    |S.W z - S.W w| ≤ 3 * Real.exp (lam / 16) ^ 3 * ‖z - w‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := S.W)
    (f' := S.W') (s := U.slab T c lam ρ) (C := 3 * Real.exp (lam / 16) ^ 3)
    (x := w) (y := z) (fun q hq => (S.hasDeriv_W hq).hasFDerivWithinAt) (fun q hq => ?_) convex_slab hw hz
  · exact h
  · rw [W'_eq, norm_smul, Real.norm_of_nonneg (S.W_pos hq).le]
    calc _ ≤ Real.exp (lam / 16) ^ 2 * (3 * Real.exp (lam / 16)) :=
          mul_le_mul (S.W_le hB hq) (S.L_le hB hq) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- **The margin.** -/
lemma near (hB : BigLam U T c lam ρ) {z w : Mink d} (hz : z ∈ U.cone T lam ρ) (hv : U.v z.t ≤ T + c)
    (hW : (Real.exp (lam / 16) ^ 8)⁻¹ / 2 < S.W z) (hw : ‖w - z‖ ≤ 4 / Real.exp (lam / 16) ^ 16) :
    w ∈ U.slab T c lam ρ ∧ (Real.exp (lam / 16) ^ 8)⁻¹ / 4 ≤ S.W w := by
  have hx := x_ge hB
  obtain ⟨x, hxe⟩ : ∃ x, x = Real.exp (lam / 16) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hxe]; exact Real.exp_pos _
  rw [← hxe] at hx hW hw ⊢
  have hzs : z ∈ U.slab T c lam ρ := ⟨hz, by change U.v z.t < _; linarith⟩
  have h16 : x ^ 16 = x ^ 14 * (x * x) := by ring
  have h14 : 1 ≤ x ^ 14 := one_le_pow₀ (by linarith)
  have hd : ‖w - z‖ ≤ 4 / (x * x) := hw.trans (by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [h16]; nlinarith [mul_pos hx0 hx0])
  have hd' : x * ‖w - z‖ ≤ 1 / 100 := by
    calc x * ‖w - z‖ ≤ x * (4 / (x * x)) := mul_le_mul_of_nonneg_left hd hx0.le
      _ = 4 / x := by field_simp
      _ ≤ _ := by rw [div_le_iff₀ hx0]; linarith
  have hd1 : ‖w - z‖ ≤ 1 / 100 := le_trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith)) hd'
  have ht := abs_t_le w z
  have hxx := norm_x_le w z
  rw [abs_le] at ht
  -- the level of `z`
  have hlev : T - lam < U.v z.t := by
    by_contra h
    rw [not_lt] at h
    have h1 := S.W_le_exp hzs
    have h2 : Real.exp (U.v z.t - T) ≤ (x ^ 16)⁻¹ := by
      rw [hxe, ex_pow, ← Real.exp_neg]; refine Real.exp_le_exp.2 ?_; push_cast; linarith
    rw [← hxe] at h1
    have h3 : S.W z ≤ (x ^ 15)⁻¹ := h1.trans (by
      calc _ ≤ (x ^ 16)⁻¹ * x := mul_le_mul_of_nonneg_right h2 hx0.le
        _ = _ := by field_simp)
    have h4 : (x ^ 15)⁻¹ ≤ (x ^ 8)⁻¹ / 2 := by
      rw [le_div_iff₀ two_pos, inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have : x ^ 15 = x ^ 8 * (x ^ 6 * x) := by ring
      rw [this]
      have h6 : 1 ≤ x ^ 6 := one_le_pow₀ (by linarith)
      have h8 : 0 < x ^ 8 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h6 h8.le, mul_pos h8 hx0]
    linarith
  have hst : U.v (U.start T lam) = T - 3 / 2 * lam := U.v_time _
  have hst1 : U.η₁ ≤ U.start T lam := U.le_time_iff.2 hB.start_ge
  have hw1 : U.start T lam < w.t := by
    by_contra h
    rw [not_lt] at h
    have h1 := v_sub_le hB hst1 hz.1.le hzs.2.le
    have h2 : z.t - U.start T lam ≤ ‖w - z‖ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hx0.le
    rw [← hxe] at h1
    linarith [hB.lam_ge]
  have hw2 : U.v w.t < T + c + 1 := by
    by_contra h
    rw [not_lt] at h
    have h0 : U.v (U.time (T + c + 1)) = T + c + 1 := U.v_time _
    have h1 : U.time (T + c + 1) ≤ w.t := U.v_strictMono.le_iff_le.1 (by rwa [h0])
    have h2 : z.t ≤ U.time (T + c + 1) := U.v_strictMono.le_iff_le.1 (by rw [h0]; linarith)
    have h3 := v_sub_le hB (after hB hzs) h2 h0.le
    have h4 : U.time (T + c + 1) - z.t ≤ ‖w - z‖ := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hx0.le
    rw [← hxe] at h3
    linarith
  have hside : ‖z.x‖ < ρ - 2 := by
    by_contra h
    rw [not_lt] at h
    have h1 := S.side z hzs h
    have h2 : Real.exp (-lam) = (x ^ 16)⁻¹ := by
      rw [hxe, ex_pow, ← Real.exp_neg]; congr 1; push_cast; ring
    rw [h2] at h1
    have h3 : (x ^ 16)⁻¹ ≤ (x ^ 8)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    have h4 : 0 < (x ^ 8)⁻¹ := by positivity
    change S.W z ≤ _ at h1
    linarith
  have hws : w ∈ U.slab T c lam ρ := by
    refine ⟨⟨hw1, ?_⟩, hw2⟩
    have h1 : ‖w.x‖ ≤ ‖z.x‖ + ‖w.x - z.x‖ := by
      have := norm_add_le z.x (w.x - z.x); rwa [add_sub_cancel] at this
    change ‖w.x‖ < _
    linarith
  refine ⟨hws, ?_⟩
  have h1 := S.logW_le hB hws hzs
  rw [← hxe] at h1
  have h2 : Real.log (S.W z) - 1 / 2 ≤ Real.log (S.W w) := by
    have := (abs_le.1 h1).1; linarith
  have h3 := Real.exp_le_exp.2 h2
  rw [Real.exp_sub, Real.exp_log (S.W_pos hzs), Real.exp_log (S.W_pos hws)] at h3
  have h4 : Real.exp (1 / 2) ≤ 2 := by
    have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  refine le_trans ?_ h3
  rw [le_div_iff₀ (Real.exp_pos _)]
  have h5 : 0 < (x ^ 8)⁻¹ := by positivity
  nlinarith

end Bar

end UniverseBirth
