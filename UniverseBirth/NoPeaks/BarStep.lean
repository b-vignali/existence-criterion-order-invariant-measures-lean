/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.BarCeiling
public import UniverseBirth.OneStep.CeilingStep
public import UniverseBirth.OneStep.WeakDivergence
public import UniverseBirth.Threshold.Birth.AllLevels

/-!
# One step under a barrier: the end of the proof
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

universe u

namespace UniverseBirth

open Mink

variable {d : ℕ} {ξ : ℝ}

namespace Bar

variable {U : Mon d ξ} {T c lam ρ : ℝ} (S : Bar U.toReg T c lam ρ)

/-- All the coefficients are Lipschitz, with constants that we do not control. -/
lemma exists_pb (hB : BigLam U T c lam ρ) : ∃ J : ℝ, 2 ≤ J ∧ Pb (U.slab T c lam ρ) J 4 S.M ∧
    Pb (U.slab T c lam ρ) J 1 S.P ∧ Pb (U.slab T c lam ρ) J 1 S.k ∧
    Pb (U.slab T c lam ρ) J 1 (fun z => U.g z.t) ∧ ∀ z ∈ U.slab T c lam ρ, (J ^ 1)⁻¹ ≤ U.g z.t := by
  obtain ⟨K, hK⟩ := U.lip_g (U.time (T + c + 1))
  obtain ⟨B, hM⟩ := S.M_le
  have hx := x_pos lam
  have hX := x_big hB
  have hg0 := U.g₀_pos
  have hgi : 0 < U.g₀⁻¹ := inv_pos.2 hg0
  have hK0 : (0 : ℝ) ≤ K := K.2
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = x lam + U.g₀⁻¹ * K := ⟨_, rfl⟩
  have hK1 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hglip : ∀ z ∈ U.slab T c lam ρ, ∀ w ∈ U.slab T c lam ρ, |U.g z.t - U.g w.t| ≤ K * ‖z - w‖ := by
    have hm : ∀ z ∈ U.slab T c lam ρ, z.t ∈ Icc U.η₁ (U.time (T + c + 1)) := fun z hz =>
      ⟨after hB hz, U.v_strictMono.le_iff_le.1 (by rw [U.v_time]; exact hz.2.le)⟩
    intro z hz w hw
    have h := hK.dist_le_mul _ (hm z hz) _ (hm w hw)
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_t_le z w) hK0)
  have hd : ∀ z ∈ U.slab T c lam ρ, ∀ w ∈ U.slab T c lam ρ, |U.logd z.t - U.logd w.t| ≤ K₁ * ‖z - w‖ := by
    intro z hz w hw
    have h1 := abs_v_le hB hz hw
    have h2 := (Stat.log_sub_le_abs hg0 (U.g_ge z.t) (U.g_ge w.t)).trans
      (mul_le_mul_of_nonneg_left (hglip z hz w hw) hgi.le)
    have e : U.logd z.t - U.logd w.t = (U.v z.t - U.v w.t) + (Real.log (U.g z.t) - Real.log (U.g w.t)) := by
      rw [Reg.logd, Reg.logd]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [hK₁, x]; ring
  have hd' : ∀ z ∈ U.slab T c lam ρ, ∀ w ∈ U.slab T c lam ρ,
      Real.exp (lam / 8) * (‖(z - w : Mink d)‖ + |U.logd z.t - U.logd w.t|) ≤
        x lam ^ 2 * (1 + K₁) * ‖z - w‖ := fun z hz w hw => by
    rw [ex_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [hd z hz w hw]
  obtain ⟨J, hJ⟩ : ∃ J, J = 2 + x lam ^ 2 * (1 + K₁) + K + |B| := ⟨_, rfl⟩
  have p1 : 0 ≤ x lam ^ 2 * (1 + K₁) := by positivity
  have p2 : x lam ≤ x lam ^ 2 * (1 + K₁) := by
    have : x lam ≤ x lam ^ 2 := by nlinarith
    exact this.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hB0 := abs_nonneg B
  have hJ2 : 2 ≤ J := by linarith
  have hJx : x lam ≤ J := by linarith
  have hJ1 : x lam ^ 2 * (1 + K₁) ≤ J := by linarith
  have hJK : (K : ℝ) ≤ J := by linarith
  have hJB : B ≤ J := by linarith [le_abs_self B]
  refine ⟨J, hJ2, ?_, ⟨fun z hz => ?_, fun z hz w hw => ?_⟩, ⟨fun z hz => ?_, fun z hz w hw => ?_⟩,
    ⟨fun z hz => ?_, fun z hz w hw => ?_⟩, fun z hz => ?_⟩
  · have hJ0 : 0 < J := by linarith
    have hJ3 : (1 : ℝ) ≤ J ^ 3 := one_le_pow₀ (by linarith)
    refine Pb.of_deriv convex_slab (fun z hz => S.deriv z hz) (fun z hz => ?_) fun z hz => ?_
    · rw [Real.norm_of_nonneg (S.M_pos hz).le]
      calc _ ≤ J := (hM z hz).trans hJB
        _ = J * 1 := (mul_one _).symm
        _ ≤ J * J ^ 3 := mul_le_mul_of_nonneg_left hJ3 hJ0.le
        _ = _ := by ring
    · have hMz := S.M_pos hz
      have hg := g_pos (U := U) z.t
      have h1 := g_le hB hz
      change _ ≤ x lam at h1
      refine (norm_dv_le (S.M z * ((1 - S.P z) * U.g z.t)) (S.M z • S.k z)).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hMz.le, abs_mul, abs_mul, abs_of_pos hMz, abs_of_pos hg, ← mul_add]
      have h2 : |1 - S.P z| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [S.P_ge z hz, S.P_le z hz]
      have h3 : |1 - S.P z| * U.g z.t + ‖S.k z‖ ≤ 2 * J := by
        have := mul_le_mul_of_nonneg_right h2 hg.le
        linarith [S.k_le z hz]
      have h4 : 0 ≤ |1 - S.P z| * U.g z.t + ‖S.k z‖ := by positivity
      calc _ ≤ J * (2 * J) := mul_le_mul ((hM z hz).trans hJB) h3 h4 hJ0.le
        _ ≤ J ^ 4 := by
          have e : J ^ 4 = J * (J * J * J) := by ring
          rw [e]; refine mul_le_mul_of_nonneg_left ?_ hJ0.le
          have : 4 ≤ J * J := by nlinarith
          nlinarith
  · rw [pow_one, Real.norm_of_nonneg (by linarith [S.P_ge z hz])]; exact (S.P_le z hz).trans hJ2
  · rw [pow_one, Real.norm_eq_abs]
    exact ((S.lipP z hz w hw).trans (hd' z hz w hw)).trans (mul_le_mul_of_nonneg_right hJ1 (norm_nonneg _))
  · rw [pow_one]
    have h1 := g_le hB hz
    change _ ≤ x lam at h1
    have h2 := S.k_le z hz
    have := g_pos (U := U) z.t
    linarith
  · rw [pow_one]
    exact ((S.lipk z hz w hw).trans (hd' z hz w hw)).trans (mul_le_mul_of_nonneg_right hJ1 (norm_nonneg _))
  · rw [pow_one, Real.norm_of_nonneg (g_pos (U := U) z.t).le]; exact (g_le hB hz).trans hJx
  · rw [pow_one, Real.norm_eq_abs]
    exact (hglip z hz w hw).trans (mul_le_mul_of_nonneg_right hJK (norm_nonneg _))
  · rw [pow_one]; exact (inv_anti₀ hx hJx).trans (g_ge hB _)

lemma pb_cont {E : Type*} [NormedAddCommGroup E] {s : Set (Mink d)} {J : ℝ} {m : ℕ} {f : Mink d → E}
    (h : Pb s J m f) (hJ : 2 ≤ J) : ContinuousOn f s := (h.lip hJ).continuousOn

/-- The field is Lipschitz. -/
lemma exists_pb_Y (hB : BigLam U T c lam ρ) : ∃ J : ℝ, 2 ≤ J ∧ ∃ m, Pb (U.slab T c lam ρ) J m S.Y ∧
    Pb (U.slab T c lam ρ) J m S.Q := by
  obtain ⟨J, hJ, hM, hP, hk, hg, hgi⟩ := S.exists_pb hB
  have hkn : Pb (U.slab T c lam ρ) J 1 fun z => ‖S.k z‖ := ⟨fun z hz => by
    rw [norm_norm]; exact hk.1 z hz, fun z hz w hw => by
    rw [Real.norm_eq_abs]; exact (abs_norm_sub_norm_le _ _).trans (hk.2 z hz w hw)⟩
  have hgv := hg.inv hJ hgi
  have h1 := hkn.mul hgv hJ
  have hQ := (hP.mul hP hJ).sub (h1.mul h1 hJ) hJ
  have eQ : (fun z => S.P z * S.P z - ‖S.k z‖ * (U.g z.t)⁻¹ * (‖S.k z‖ * (U.g z.t)⁻¹)) = S.Q := by
    funext z; rw [Q, div_eq_mul_inv]; ring
  rw [eQ] at hQ
  have hQl : ∀ z ∈ U.slab T c lam ρ, (J ^ 3)⁻¹ ≤ S.Q z := fun z hz => by
    refine le_trans ?_ (S.Q_bd hz).1
    have : (2 : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ (by norm_num) hJ 3
    exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
  have hQi := hQ.inv hJ hQl
  have h2 := (hM.mul hP hJ).mul hQi hJ
  have h3 := ((hM.mul hQi hJ).mul hgv hJ).smul hk hJ
  obtain ⟨a, ha⟩ : ∃ a, Pb (U.slab T c lam ρ) J a fun z => S.M z * S.P z / S.Q z := by
    simp_rw [div_eq_mul_inv]; exact ⟨_, h2⟩
  obtain ⟨b, hb⟩ : ∃ b, Pb (U.slab T c lam ρ) J b fun z => (S.M z / S.Q z / U.g z.t) • S.k z := by
    simp_rw [div_eq_mul_inv]; exact ⟨_, h3⟩
  obtain ⟨m, hm⟩ : ∃ m, Pb (U.slab T c lam ρ) J m S.Q := ⟨_, hQ⟩
  have ha' := ha.mono hJ (show a ≤ a + b + m by omega)
  have hb' := hb.mono hJ (show b ≤ a + b + m by omega)
  exact ⟨J, hJ, a + b + m, ⟨fun z hz => max_le (ha'.1 z hz) (hb'.1 z hz), fun z hz w hw =>
    max_le (ha'.2 z hz w hw) (hb'.2 z hz w hw)⟩, hm.mono hJ (by omega)⟩

lemma cont_σp (hB : BigLam U T c lam ρ) : ContinuousOn S.σ (U.slab T c lam ρ) ∧
    ContinuousOn S.p (U.slab T c lam ρ) := by
  obtain ⟨J, hJ, -, -, hk, hg, -⟩ := S.exists_pb hB
  obtain ⟨J', hJ', m, -, hQ⟩ := S.exists_pb_Y hB
  have cQ := (pb_cont hQ hJ').sqrt
  have cg := pb_cont hg hJ
  have cW : ContinuousOn S.W (U.slab T c lam ρ) :=
    fun _ hz => (S.hasDeriv_W hz).continuousAt.continuousWithinAt
  refine ⟨(cW.mul cg).mul cQ, ((cg.mul cQ).inv₀ fun z hz => ?_).smul (pb_cont hk hJ)⟩
  have := (S.sQ_bd hz).1
  exact (mul_pos (g_pos _) (by linarith)).ne'

/-- The weak divergence of the field. -/
lemma weak (hB : BigLam U T c lam ρ) (f : Mink d → ℝ) (f' : Mink d → Mink d →L[ℝ] ℝ) (a b : ℝ)
    (hf : Tame f f' a b) (hN : ∀ z, f z ≠ 0 → z ∈ S.Nb) :
    1 / x lam ^ 16 * ∫ q in S.Nb, S.ϱ q * f q ≤
      ∫ q in S.Nb, S.ϱ q / S.σ q * f' q (boost (S.p q) (time 1)) := by
  obtain ⟨J, hJ, m, hm, -⟩ := S.exists_pb_Y hB
  have hx := x_pos lam
  have hΛ : 0 < x lam ^ 16 := by positivity
  have hNs : S.Nb ⊆ U.slab T c lam ρ := fun z hz => (S.near0 hB hz).1
  have hNm : MeasurableSet S.Nb := Metric.isClosed_cthickening.measurableSet
  have hNb : Bornology.IsBounded S.Nb := by
    refine (Metric.isBounded_closedBall (x := (0 : Mink d)) (r := U.rad T c lam ρ)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]; exact slab_bdd (hNs hz)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z => (hf.deriv z).continuousAt
  have hqc : Continuous fun z => S.ϱ z / Real.exp T / x lam ^ 16 := (S.ϱ_cont.div_const _).div_const _
  have hq : IntegrableOn (fun z => S.ϱ z / Real.exp T / x lam ^ 16 * f z) S.Nb :=
    ((hqc.mul hfc).continuousOn.integrableOn_compact hNb.isCompact_closure).mono_set subset_closure
  have key := weak_div hf hN hNm hNb (fun z hz => nhds_slab (hNs hz)) (hm.lip hJ) (fun z hz => hm.1 z (hNs hz)) hq
    (by
      filter_upwards [S.div] with z hz hzN
      have hzs := hNs hzN
      obtain ⟨α, G₀, a₁, L₁, h1, h2, h3⟩ := hz hzs
      refine ⟨α, G₀, a₁, L₁, h1, h2, h3.trans (neg_le_neg ?_)⟩
      have hg := g_pos (U := U) z.t
      have hM := S.M_pos hzs
      have hW := S.W_le hB hzs
      change _ ≤ x lam ^ 2 at hW
      have e : S.ϱ z / Real.exp T / x lam ^ 16 = S.W z / x lam ^ 16 * (U.g z.t * S.M z) := by
        have := Real.exp_pos T
        rw [ϱ, exp_v (T := T), W]; field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have e4 : Real.exp (-(lam / 4)) = (x lam ^ 4)⁻¹ := by
        rw [Real.exp_neg, x, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [e4, div_le_iff₀ hΛ]
      refine hW.trans ?_
      have e5 : (x lam ^ 4)⁻¹ * x lam ^ 16 = x lam ^ 12 := by field_simp
      rw [e5]; exact pw hB (by norm_num))
  have hy := Real.exp_pos T
  have k1 : ∫ q in S.Nb, S.ϱ q / S.σ q * f' q (boost (S.p q) (time 1)) =
      Real.exp T * ∫ z in S.Nb, f' z (S.Y z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hNm fun z hz => ?_
    have h := S.field_eq (hNs hz)
    calc _ = f' z ((S.ϱ z / S.σ z) • boost (S.p z) (time 1)) := by rw [map_smul, smul_eq_mul]
      _ = _ := by rw [ϱ, h, map_smul, smul_eq_mul]
  have k2 : 1 / x lam ^ 16 * ∫ q in S.Nb, S.ϱ q * f q =
      Real.exp T * ∫ z in S.Nb, S.ϱ z / Real.exp T / x lam ^ 16 * f z := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun hNm fun z _ => ?_
    field_simp
  rw [k1, k2]
  exact mul_le_mul_of_nonneg_left key hy.le

/-- **The barrier is a rough ceiling.** -/
noncomputable def ceil (hB : BigLam U T c lam ρ) : RCeil d (x lam ^ 16) (Real.exp T) where
  U := S.V
  U' := S.W'
  μ := U.μ
  A := S.A
  N := S.Nb
  𝒯 := S.𝒯
  D := S.under
  ϱ := S.ϱ
  σ := (U.slab T c lam ρ).indicator S.σ
  p := (U.slab T c lam ρ).indicator S.p
  rA := U.rad T c lam ρ
  monoU := S.V_mono
  measU := S.V_meas
  meas𝒯 := (measurableSet_lt measurable_const S.V_meas).union (measurableSet_lt measurable_const contv.measurable)
  upper𝒯 := fun z w hzw hz => by
    rcases hz with hz | hz
    · exact Or.inl (lt_of_lt_of_le hz (S.V_mono hzw))
    · exact Or.inr (lt_of_lt_of_le hz (U.v_strictMono.monotone (t_mono hzw)))
  measA := S.measA
  volA := ((measure_mono S.A_sub).trans (vol_le hB)).trans (ENNReal.ofReal_le_ofReal (by
    simpa using pw hB (show 1 ≤ 16 by norm_num)))
  rA_nonneg := rad_nonneg hB
  rA_le := by
    have h1 : x lam ≤ x lam ^ 16 := by simpa using pw hB (show 1 ≤ 16 by norm_num)
    have h2 := hB.R_le
    change _ ≤ x lam at h2
    linarith
  A_bdd := fun z hz => slab_bdd (S.A_sub hz)
  sect := by
    have h1 : x lam ≤ x lam ^ 16 := by simpa using pw hB (show 1 ≤ 16 by norm_num)
    refine le_trans ?_ (hB.sect.trans h1)
    refine (ENNReal.toReal_mono measure_closedBall_lt_top.ne
      (measure_mono (Metric.closedBall_subset_closedBall (show U.rad T c lam ρ ≤ U.rad T c lam ρ + 2 by linarith)))).trans ?_
    exact le_mul_of_one_le_left ENNReal.toReal_nonneg (by norm_num)
  measN := Metric.isClosed_cthickening.measurableSet
  N_bdd := fun z hz => (slab_bdd (S.near0 hB hz).1).trans (by linarith)
  thick := fun v hv q hq => Metric.mem_cthickening_of_dist_le q v _ _ hv (by
    rw [dist_eq_norm, norm_sub_rev]; exact hq)
  measD := S.meas_under
  A_sub := fun z hz => ⟨hz.1.1, hz.1.2.1, by
    have h : ¬ (1 - (x lam ^ 8)⁻¹ / 2 < S.V z) := fun h => hz.2 (Or.inl h)
    rw [S.V_eq (S.A_sub hz.1)] at h; linarith⟩
  D_disj := Set.disjoint_left.2 fun z hz h => by
    rcases h with h | h
    · change 1 - (x lam ^ 8)⁻¹ / 2 < S.V z at h
      rw [S.V_eq (S.under_sub hz)] at h; linarith [hz.2.2]
    · exact absurd hz.2.1 (not_le.2 h)
  U_le := fun z hz => by
    have h : ¬ (1 - (x lam ^ 8)⁻¹ / 2 < S.V z) := fun h => hz (Or.inl h)
    have : 0 < (x lam ^ 8)⁻¹ := by have := x_pos lam; positivity
    linarith
  hA := fun z hz h => by
    have h1 : U.v z.t ≤ T + c := not_lt.1 fun h => hz (Or.inr h)
    have h2 : 0 < S.V z := lt_trans (by have := x_pos lam; positivity) h
    have h3 : z ∈ U.cone T lam ρ := by
      by_contra h3
      have : 0 < (x lam ^ 8)⁻¹ := by have := x_pos lam; positivity
      rw [V, ite_eq_right h3] at h2; linarith
    refine ⟨h3, h1, ?_⟩
    rw [S.V_eq (mem_slab h3 h1)] at h2; linarith
  hμ := U.ac
  μD := S.μ_le hB
  ϱ_meas := S.ϱ_cont.measurable
  σ_meas := measurable_ind (S.cont_σp hB).1
  p_meas := measurable_ind (S.cont_σp hB).2
  dens := fun R hR h => S.dens hB R hR fun z hz => by
    obtain ⟨q, hq, h1⟩ := h z hz
    have := S.near2 hB hq h1
    rwa [add_sub_cancel] at this
  ϱ_ge := fun q hq => S.ϱ_ge hB hq
  ϱ_le := fun q hq => (S.ϱ_le hB (S.near0 hB hq).1).trans
    (mul_le_mul_of_nonneg_right (pw hB (by norm_num)) (Real.exp_pos _).le)
  σ_ge := fun q hq => by rw [indicator_of_mem (S.near0 hB hq).1]; exact (S.σ_bd hB hq).1
  σ_le := fun q hq => by rw [indicator_of_mem (S.near0 hB hq).1]; exact (S.σ_bd hB hq).2.1
  p_le := fun q hq => by rw [indicator_of_mem (S.near0 hB hq).1]; exact (S.σ_bd hB hq).2.2
  deriv := fun q hq z hz => by
    have h2 := S.near2 hB hq hz
    refine ((S.hasDeriv_W h2).sub_const ((x lam ^ 8)⁻¹ / 2)).congr_of_eventuallyEq ?_
    filter_upwards [nhds_slab h2] with w hw
    exact S.V_eq hw
  deriv_bdd := fun q hq z hz => by
    have h2 := S.near2 hB hq hz
    rw [W'_eq, norm_smul, Real.norm_of_nonneg (S.W_pos h2).le]
    have hx := x_pos lam
    calc _ ≤ x lam ^ 2 * (3 * x lam) :=
          mul_le_mul (S.W_le hB h2) (S.L_le hB h2) (norm_nonneg _) (by positivity)
      _ = 3 * x lam ^ 3 := by ring
      _ ≤ 4 * x lam ^ 32 := mul_le_mul (by norm_num) (pw hB (by norm_num)) (by positivity) (by norm_num)
      _ = _ := by ring
  rough := S.rough hB
  grad := fun q hq z => by
    have h := (S.near0 hB hq).1
    rw [indicator_of_mem h, indicator_of_mem h]
    exact S.grad h z
  div := fun f f' a b hf hN => by
    refine (S.weak hB f f' a b hf hN).trans (le_of_eq ?_)
    refine setIntegral_congr_fun Metric.isClosed_cthickening.measurableSet fun q hq => ?_
    have hv := (S.near0 hB hq).1
    simp only [indicator_of_mem hv]

end Bar

/-! ### The conditions hold when `y` is large -/

lemma Reg.abs_time_le (U : Reg d) {s : ℝ} (hs : U.v U.η₁ ≤ s) : |U.time s| ≤ |U.η₁| + s / U.g₀ := by
  have h1 : U.η₁ ≤ U.time s := U.le_time_iff.2 hs
  have h2 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc U.η₁ (U.time s)) (C := U.g₀)
    U.v_continuous.continuousOn (fun t _ => (U.deriv_v t).differentiableAt.differentiableWithinAt)
    (fun t _ => by rw [(U.deriv_v t).deriv]; exact U.g_ge t) U.η₁ (left_mem_Icc.2 h1) (U.time s)
    (right_mem_Icc.2 h1) h1
  rw [U.v_time] at h2
  have h3 : U.time s - U.η₁ ≤ s / U.g₀ := by
    rw [le_div_iff₀ U.g₀_pos, mul_comm]; linarith [U.one_le_v]
  have h4 := le_abs_self U.η₁
  have h5 := neg_abs_le U.η₁
  have h6 : 0 ≤ s / U.g₀ := div_nonneg (by linarith [U.one_le_v]) U.g₀_pos.le
  rw [abs_le]; constructor <;> linarith

lemma eventually_bigLam {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2) (hξ0 : 0 < ξ) (hξ : 64 * ξ ≤ κ)
    (U : Mon d ξ) {c : ℝ} (hc : 0 ≤ c) : ∀ᶠ y : ℝ in atTop, ∀ T ρ : ℝ, y ≤ T → T ≤ y + 1 → 2 ≤ ρ → ρ ≤ y ^ 5 →
    BigLam U T c (κ * y) ρ ∧ U.rad T c (κ * y) ρ + 3 ≤ y ^ 6 := by
  obtain ⟨C, hC⟩ : ∃ C, C = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := ⟨_, rfl⟩
  have hκ' : 0 < κ / 16 := by positivity
  have hg0 := U.g₀_pos
  filter_upwards [eventually_ge_atTop (c + 8), eventually_ge_atTop (32000 / κ),
    eventually_ge_atTop (16 * (c + 10) / κ), eventually_ge_atTop (4 * U.v U.η₁),
    eventually_ge_atTop (|U.η₁| + 3 / U.g₀ + 1), eventually_ge_atTop (16 * C),
    eventually_exp_big (7 * (d + 1)) hκ', eventually_exp_big (6 * d + 1) hκ', eventually_exp_big 6 hκ',
    eventually_exp_big 1 hκ', eventually_ge_atTop U.g₀⁻¹]
    with y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 T ρ hT hT' hρ hρ'
  have hy8 : 8 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have e : κ / 16 * y = κ * y / 16 := by ring
  rw [e] at h7 h8 h9 h10
  rw [div_le_iff₀ hκ0] at h2 h3
  have hκy : κ * y ≤ 1 / 2 * y := mul_le_mul_of_nonneg_right hκ hy0.le
  have hst : U.v U.η₁ ≤ T - 3 / 2 * (κ * y) := by linarith
  have hv1 := U.one_le_v
  have htime : ∀ s, U.v U.η₁ ≤ s → s ≤ 3 * y → |U.time s| ≤ y ^ 2 := fun s hs hs' => by
    refine (U.abs_time_le hs).trans ?_
    have a1 : s / U.g₀ ≤ 3 / U.g₀ * y := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hs' hg0.le
    have a2 := mul_le_mul_of_nonneg_right h5 hy0.le
    have a3 : |U.η₁| ≤ |U.η₁| * y := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    nlinarith
  have t1 := htime _ hst (by nlinarith [mul_pos hκ0 hy0])
  have t2 := htime (T + c + 1) (by linarith) (by linarith)
  have hR : U.rad T c (κ * y) ρ + 3 ≤ y ^ 6 := by
    rw [Reg.rad, Reg.start]
    have a1 : y ^ 2 ≤ y ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have a2 : 1 ≤ y ^ 2 := one_le_pow₀ (by linarith)
    have a3 : y ^ 6 = y * y ^ 5 := by ring
    have a4 : 8 * y ^ 5 ≤ y ^ 6 := by rw [a3]; exact mul_le_mul_of_nonneg_right hy8 (by positivity)
    linarith
  have hR0 : 0 ≤ U.rad T c (κ * y) ρ := by rw [Reg.rad]; positivity
  refine ⟨⟨hc, by linarith, by linarith, hst, fun t ht hv => ?_, ?_, hρ, hR.trans h9, ?_, ?_⟩, hR⟩
  · refine (U.g_le t ht).trans (Real.exp_le_exp.2 ?_)
    have a1 : ξ * U.v t ≤ ξ * (2 * y) := mul_le_mul_of_nonneg_left (by linarith) hξ0.le
    have a2 : 64 * ξ * y ≤ κ * y := mul_le_mul_of_nonneg_right hξ hy0.le
    nlinarith [mul_pos hξ0 hy0]
  · rw [pow_one] at h10
    exact inv_le_of_inv_le₀ hg0 (h11.trans h10)
  · refine le_trans ?_ h7
    rw [pow_mul]
    refine pow_le_pow_left₀ (by linarith) ?_ _
    have a3 : y ^ 7 = y * y ^ 6 := by ring
    have : 0 < y ^ 6 := by positivity
    rw [a3]; nlinarith
  · refine le_trans ?_ h8
    rw [Measure.addHaar_closedBall _ _ (by linarith), ENNReal.toReal_mul, ← hC, finrank_euclideanSpace,
      Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
    have hC0 : 0 ≤ C := by rw [hC]; exact ENNReal.toReal_nonneg
    have a1 : (U.rad T c (κ * y) ρ + 2) ^ d ≤ y ^ (6 * d) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
    calc _ = (U.rad T c (κ * y) ρ + 2) ^ d * (16 * C) := by ring
      _ ≤ y ^ (6 * d) * y := mul_le_mul a1 h6 (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]

/-- **One step under a barrier.** -/
theorem barStep (d : ℕ) : BarStep.{u} d := by
  obtain ⟨Λ₀, a, hstep⟩ := rceil_step d
  refine ⟨min (1 / 2) (1 / (a + 1)), by positivity, fun κ hκ0 hκ ξ hξ0 hξ U c hc => ?_⟩
  have hκ1 := hκ.trans (min_le_left _ _)
  have hκ2 : κ * a ≤ 1 := by
    have h := hκ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  filter_upwards [eventually_bigLam hκ0 hκ1 hξ0 hξ U hc, eventually_ge_atTop (max 2 Λ₀),
    eventually_exp_big 2 hκ0, eventually_exp_big 4 (show 0 < κ / 2 by positivity)]
    with y hbig h1 h2 h3 T ρ hT hT' hρ hρ' S Ω _ Pr _ X hX
  have hB := (hbig T ρ hT hT' hρ hρ').1
  have hy2 : 2 ≤ y := (le_max_left _ _).trans h1
  have hy0 : 0 < y := by linarith
  have hx := Bar.x_pos (κ * y)
  have hX2 := Bar.x_big hB
  have hΛ : Bar.x (κ * y) ^ 16 = Real.exp (κ * y) := by
    rw [Bar.x, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hx8 : Bar.x (κ * y) ^ 8 = Real.exp (κ / 2 * y) := by
    rw [Bar.x, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have : NullSingletonClass (S.ceil hB).μ := ⟨fun x => (S.ceil hB).hμ (measure_singleton x)⟩
  have h4 := hstep _ _ (by
      rw [hΛ]; exact (le_max_right _ _).trans (h1.trans ((by nlinarith : y ≤ y ^ 2).trans h2))) (by
      rw [hΛ, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hκ2 hy0.le
      linarith) (by
      rw [hΛ, Real.log_exp]; nlinarith) (S.ceil hB) Ω Pr X hX
  have hq : Real.exp (y / 4) ≤ √(Real.exp T) := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq (Real.exp_nat_mul _ _).symm) (Real.exp_le_exp.2 ?_))
    push_cast; linarith
  have hq' : Real.exp (y / 8) ≤ √√(Real.exp T) := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hq)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine (measureReal_mono fun ω hω => ?_).trans (h4.trans (Real.exp_le_exp.2 (neg_le_neg hq')))
  change Real.exp (-√(Real.exp T)) < badProb (X ω ∩ S.under) S.V (1 / Bar.x (κ * y) ^ 16)
  refine (Real.exp_le_exp.2 (neg_le_neg hq)).trans_lt (lt_of_lt_of_le hω (Stat.badProb_mono fun z hz => ?_))
  rw [S.V_eq (S.under_sub hz.2)]
  rw [← hx8] at h3
  have h5 : (Bar.x (κ * y) ^ 8)⁻¹ ≤ 1 / y ^ 4 := by
    rw [one_div]; exact inv_anti₀ (by positivity) h3
  have h6 : 1 / Bar.x (κ * y) ^ 16 ≤ (Bar.x (κ * y) ^ 8)⁻¹ / 2 := by
    have a1 : 1 ≤ Bar.x (κ * y) ^ 7 := one_le_pow₀ (by linarith)
    have a2 : 2 * Bar.x (κ * y) ^ 8 ≤ Bar.x (κ * y) ^ 16 := by
      have e : Bar.x (κ * y) ^ 16 = Bar.x (κ * y) ^ 7 * Bar.x (κ * y) * Bar.x (κ * y) ^ 8 := by ring
      rw [e]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
    calc _ ≤ 1 / (2 * Bar.x (κ * y) ^ 8) := one_div_le_one_div_of_le (by positivity) a2
      _ = _ := by field_simp
  linarith

/-! ### All the levels at once -/

namespace Stat

/-- **All the ceilings of a countable family at once**, from a bound on the probability of each one. -/
theorem ae_family {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {X : Ω → Set (Mink d)} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (hι : ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n) : ℝ) ≤ Real.exp (Real.exp ((n : ℝ) / 16)))
    {y : ∀ n, ι n → ℝ} {R : ∀ n, ι n → Set (Mink d)} {W : ∀ n, ι n → Mink d → ℝ}
    (hy : ∀ (n : ℕ) i, (n : ℝ) ≤ y n i)
    (hS : ∀ᶠ n : ℕ in atTop, ∀ i : ι n,
      Pr.real {ω | Real.exp (-Real.exp (y n i / 4)) < badProb (X ω ∩ R n i) (W n i) (1 / y n i ^ 4)} ≤
        Real.exp (-Real.exp (y n i / 8))) :
    ∀ᵐ ω ∂Pr, ∀ᶠ n : ℕ in atTop, ∀ i,
      badProb (X ω ∩ R n i) (W n i) (1 / y n i ^ 4) ≤ Real.exp (-Real.exp (y n i / 4)) := by
  have hreal : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ J : ℕ in atTop, P J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  have key := ae_eventually_family (Pr := Pr) (ι := ι) (b := fun J : ℕ => Real.exp (-(J : ℝ)))
    (E := fun n i => {ω | Real.exp (-Real.exp (y n i / 4)) < badProb (X ω ∩ R n i) (W n i) (1 / y n i ^ 4)})
    summable_exp_nat ?_ fun J => (Real.exp_pos _).le
  · filter_upwards [key] with ω h1
    filter_upwards [h1] with n h2 i using not_lt.1 (h2 i)
  · filter_upwards [hι, hS, hreal (eventually_ge_atTop 16),
      hreal (eventually_exp_big 2 (show (0 : ℝ) < 1 / 16 by norm_num))] with n h1 h2 h4 h6 i
    refine (h2 i).trans ?_
    have : Nonempty (ι n) := ⟨i⟩
    have hc : 0 < (Fintype.card (ι n) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [le_div_iff₀ hc]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h10 : Real.exp ((n : ℝ) / 8) ≤ Real.exp (y n i / 8) := Real.exp_le_exp.2 (by linarith [hy n i])
    have h11 : Real.exp ((n : ℝ) / 8) = Real.exp ((n : ℝ) / 16) * Real.exp ((n : ℝ) / 16) := by
      rw [← Real.exp_add]; congr 1; ring
    have h12 : 1 / 16 * (n : ℝ) = n / 16 := by ring
    rw [h12] at h6
    have h13 : 2 ≤ Real.exp ((n : ℝ) / 16) := le_trans (by nlinarith) h6
    have h14 : (n : ℝ) ≤ Real.exp ((n : ℝ) / 16) := le_trans (by nlinarith) h6
    nlinarith

end Stat

end UniverseBirth
