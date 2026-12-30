/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthKernel

/-!
# From a term to a barrier
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

lemma norm_dV_le₂ (a : 𝔼) (L : 𝔼 →L[ℝ] 𝔼) : ‖dV a L‖ ≤ ‖a‖ + ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have h3 : dV a L z = z.1 • a + L z.2 := by simp [dV_apply]
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have h4 := L.le_opNorm z.2
  have h5 := mul_le_mul_of_nonneg_right h1 (norm_nonneg a)
  have h6 := mul_le_mul_of_nonneg_left h2 (norm_nonneg L)
  linarith

/-- The sizes of the derivatives of `P` and `k`. -/
lemma Nums.sizes {C e c g M a b s : ℝ} {G Q : EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (N : Nums d C e c g M a b s G Q H) (hs : Sm d C e c)
    (hg : 0 < g) (hθ : s / M ≤ e) :
    |a * M⁻¹| ≤ 1 / 1000 ∧ ‖M⁻¹ • G‖ ≤ g / 30 ∧ |b * M⁻¹ - (a * M⁻¹) ^ 2| ≤ 1 / 100 ∧
    ‖M⁻¹ • Q - (a * M⁻¹) • M⁻¹ • G‖ ≤ g / 20 ∧ ‖M⁻¹ • H - Act.pj (M⁻¹ • G)‖ ≤ g ^ 2 / 100 := by
  have hC := hs.C1
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he := hs.e0
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * (d + 1) * C := ⟨_, rfl⟩
  have hK3 : 3 * C ≤ K := by rw [hK]; nlinarith
  have hKe : 1000 * (K ^ 2 * e) ≤ 1 := by
    have h1 := hs.sm
    have h2 := Real.sqrt_nonneg (C * e)
    rw [← hK] at h1; linarith [hs.c1]
  have hKe1 : K * e ≤ 1 / 1000 := by
    have : K * e ≤ K ^ 2 * e := mul_le_mul_of_nonneg_right (by nlinarith) he
    linarith
  have hKθ : K * (s / M) ≤ 1 / 1000 := (mul_le_mul_of_nonneg_left hθ (by linarith)).trans hKe1
  have h3e : 3 * e ≤ 1 / 1000 := (mul_le_mul_of_nonneg_right (by linarith) he).trans hKe1
  have h3θ : 3 * e * (s / M) ≤ 1 / 1000000 := by
    have h1 : s / M ≤ 1 / 1000 := by linarith
    have := mul_le_mul h3e h1 N.th0 (by norm_num); linarith
  have hθ0 := N.th0
  have hCθ : 3 * C * (s / M) ≤ 1 / 1000 := (mul_le_mul_of_nonneg_right hK3 hθ0).trans hKθ
  have hA := N.A.trans (hK ▸ hKθ)
  have hB := N.B.trans (hK ▸ hKθ)
  have sc : ∀ (y : 𝔼) (q r : ℝ), 0 ≤ r → g⁻¹ ^ 2 * ‖y‖ ^ 2 ≤ q → q ≤ r ^ 2 → ‖y‖ ≤ g * r :=
    fun y q r hr h1 h2 => by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg g)
      rw [mul_pow]; linarith
  have hk : ‖M⁻¹ • G‖ ≤ g * (1 / 30) := sc _ _ _ (by norm_num) (N.z.trans (hK ▸ hKθ)) (by norm_num)
  have hq : ‖M⁻¹ • Q‖ ≤ g * (1 / 1000) := sc _ _ _ (by norm_num) (N.q.trans h3θ) (by norm_num)
  have hH : ‖M⁻¹ • H‖ ≤ g ^ 2 * (1 / 1000) := by
    have h1 := N.hes.trans hCθ
    rwa [inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
  have hA2 : (a * M⁻¹) ^ 2 ≤ 1 / 1000 := by
    rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg _) hA 2; linarith
  refine ⟨hA, by linarith, ?_, ?_, ?_⟩
  · have := abs_sub (b * M⁻¹) ((a * M⁻¹) ^ 2)
    rw [abs_of_nonneg (sq_nonneg (a * M⁻¹))] at this; linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul (a * M⁻¹), Real.norm_eq_abs]
    have := mul_le_mul hA hk (norm_nonneg _) (by norm_num)
    linarith
  · refine (norm_sub_le _ _).trans ?_
    have h1 := norm_pj_le (M⁻¹ • G)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
    nlinarith [sq_nonneg g]

variable {U : Mon d ξ} {T c₀ lam ρ : ℝ} {C e c : ℝ} {M s : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}

lemma slab_after (hb : BigLam U T c₀ lam ρ) {z : Mink d} (hz : z ∈ U.slab T c₀ lam ρ) :
    U.η₁ < z.t ∧ z.t < U.time (T + c₀ + 1) := by
  refine ⟨?_, U.v_strictMono.lt_iff_lt.1 (by rw [U.v_time]; exact hz.2)⟩
  have h1 : U.start T lam < z.t := hz.1.1
  exact (U.le_time_iff.2 hb.start_ge).trans_lt h1

/-- A bound of the derivatives gives a Lipschitz function on the slab. -/
lemma slab_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × EuclideanSpace ℝ (Fin d) → E}
    {f' : ℝ × EuclideanSpace ℝ (Fin d) → (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] E} {B : ℝ}
    (hf : ∀ z ∈ U.slab T c₀ lam ρ, HasFDerivAt f (f' z) z) (hB : ∀ z ∈ U.slab T c₀ lam ρ, ‖f' z‖ ≤ B)
    {z w : Mink d} (hz : z ∈ U.slab T c₀ lam ρ) (hw : w ∈ U.slab T c₀ lam ρ) : ‖f z - f w‖ ≤ B * ‖(z - w : Mink d)‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun x hx => (hf x hx).hasFDerivWithinAt) hB (convex_slab) hw hz

/-- **A term that is active enough is a barrier.** -/
theorem IsTm.bar (h : IsTm U C e c (U.slab T c₀ lam ρ) M s) (hs : Sm d C e c) (hb : BigLam U T c₀ lam ρ)
    (low : ∀ z ∈ U.slab T c₀ lam ρ, Real.exp (-(lam / 16)) ≤ M z) (up : ∃ B, ∀ z ∈ U.slab T c₀ lam ρ, M z ≤ B)
    (side : ∀ z ∈ U.slab T c₀ lam ρ, ρ - 2 ≤ ‖z.x‖ → 16 * Real.exp (lam + c₀ + 1) ≤ M z)
    (last : ∀ z ∈ U.slab T c₀ lam ρ, Real.exp (-(lam / 4)) * M z ≤ c / 2 * s z) :
    ∃ S : Bar U.toReg T c₀ lam ρ, (∀ z : Mink d, S.M z = M z) ∧
      ∀ z ∈ U.slab T c₀ lam ρ, ∃ D : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ, HasFDerivAt M D z ∧ ‖D‖ ≤ U.g z.t * M z := by
  obtain ⟨V, b, G, Q, H, h⟩ := h
  have hg : ∀ z ∈ U.slab T c₀ lam ρ, 0 < U.g z.t ∧ U.g z.t ≤ Real.exp (lam / 16) := fun z hz =>
    ⟨U.g_pos _, hb.g_up _ (slab_after hb hz).1.le (le_of_lt hz.2)⟩
  have hN : ∀ z ∈ U.slab T c₀ lam ρ, Nums d C e c (U.g z.t) (M z) (V z) (b z) (s z) (G z) (Q z) (H z) := fun z hz =>
    (h z hz).2.nums hs (Mon.el_le_La (slab_after hb hz).1.le)
  have hS := fun z hz => (hN z hz).sizes hs (hg z hz).1 ((div_le_iff₀ (h z hz).2.pos).2 (h z hz).2.sM)
  have he8 : Real.exp (lam / 8) = Real.exp (lam / 16) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he1 : 1 ≤ Real.exp (lam / 16) := Real.one_le_exp (by linarith [hb.lam_ge])
  have hdA := fun z hz => dv_log (h z hz).1.dM (h z hz).1.dV (h z hz).2.pos.ne'
  have hdk := fun z hz => dV_log (h z hz).1.dM (h z hz).1.dG (h z hz).2.pos.ne'
  refine ⟨{
    M := M
    P := fun z => 1 - V z * (M z)⁻¹
    k := fun z => (M z)⁻¹ • G z
    M_ge := low
    M_le := up
    deriv := fun z hz => ?_
    P_ge := fun z hz => by linarith [(abs_le.1 (hS z hz).1).2]
    P_le := fun z hz => by linarith [(abs_le.1 (hS z hz).1).1]
    k_le := fun z hz => by linarith [(hS z hz).2.1, (hg z hz).1]
    lipP := fun z hz w hw => ?_
    lipk := fun z hz w hw => ?_
    side := fun z hz hx => ?_
    div := ?_ }, fun _ => rfl, fun z hz => ⟨_, (h z hz).1.dM, ?_⟩⟩
  · have hM := (h z hz).2.pos
    refine (h z hz).1.dM.congr_fderiv (congrArg₂ dv ?_ ?_)
    · change U.g z.t * V z = _
      field_simp; ring
    · rw [smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  · have key := slab_lip (B := Real.exp (lam / 8)) hdA (fun z hz => ?_) hz hw
    · rw [Real.norm_eq_abs] at key
      rw [show (1 - V z * (M z)⁻¹) - (1 - V w * (M w)⁻¹) = -(V z * (M z)⁻¹ - V w * (M w)⁻¹) by ring, abs_neg]
      exact key.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (Real.exp_pos _).le)
    · refine (norm_dv_le _ _).trans ?_
      obtain ⟨-, -, a1, a2, -⟩ := hS z hz
      obtain ⟨g0, g1⟩ := hg z hz
      change |U.g z.t * _| + _ ≤ _
      rw [abs_mul, abs_of_pos g0]
      have := mul_le_mul_of_nonneg_left a1 g0.le
      nlinarith
  · have key := slab_lip (B := Real.exp (lam / 8)) hdk (fun z hz => ?_) hz hw
    · exact key.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (Real.exp_pos _).le)
    · refine (norm_dV_le₂ _ _).trans ?_
      obtain ⟨-, -, -, a2, a3⟩ := hS z hz
      obtain ⟨g0, g1⟩ := hg z hz
      change ‖U.g z.t • _‖ + ‖(M z)⁻¹ • H z - Act.pj ((M z)⁻¹ • G z)‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg g0.le]
      have := mul_le_mul_of_nonneg_left a2 g0.le
      have h2 := pow_le_pow_left₀ g0.le g1 2
      nlinarith
  · have h1 := side z hz hx
    have hM := (h z hz).2.pos
    rw [div_le_iff₀ hM]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.exp (-lam) / 16 by positivity)
    refine le_trans ?_ h2
    have e1 : Real.exp (-lam) / 16 * (16 * Real.exp (lam + c₀ + 1)) = Real.exp (c₀ + 1) := by
      rw [show lam + c₀ + 1 = lam + (c₀ + 1) by ring, Real.exp_add lam, Real.exp_neg]; field_simp
    rw [e1]
    have h3 : U.v z.t < T + c₀ + 1 := hz.2
    exact Real.exp_le_exp.2 (by linarith)
  · obtain ⟨Lg, hLg⟩ := U.lip_g (U.time (T + c₀ + 1))
    have h1 : ∀ᵐ η : ℝ, η ∈ Icc U.η₁ (U.time (T + c₀ + 1)) → DifferentiableWithinAt ℝ U.g (Icc U.η₁ (U.time (T + c₀ + 1))) η :=
      hLg.ae_differentiableWithinAt_of_mem
    have h2 : ∀ᵐ z : ℝ × 𝔼, z.1 ∈ Icc U.η₁ (U.time (T + c₀ + 1)) →
        DifferentiableWithinAt ℝ U.g (Icc U.η₁ (U.time (T + c₀ + 1))) z.1 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae h1
    have h3 : ∀ᵐ z : Mink d, z.t ∈ Icc U.η₁ (U.time (T + c₀ + 1)) →
        DifferentiableWithinAt ℝ U.g (Icc U.η₁ (U.time (T + c₀ + 1))) z.t := h2
    filter_upwards [h3] with z hz hzs
    obtain ⟨a1, a2⟩ := slab_after hb hzs
    have hd := (hz ⟨a1.le, a2.le⟩).differentiableAt (Icc_mem_nhds a1 a2)
    obtain ⟨J, A⟩ := h z hzs
    obtain ⟨α, G₀, a₁, L₁, k1, k2, k3⟩ := act_div hs (U.g_pos _) hd.hasDerivAt (U.deriv_g_ge a1 hd.hasDerivAt) A
      (Mon.el_le_La a1.le) J.dM J.dV J.dG
    refine ⟨α, G₀, a₁, L₁, k1, k2, k3.trans (neg_le_neg ?_)⟩
    change _ ≤ c / 2 * (U.g z.t * s z)
    have h4 := mul_le_mul_of_nonneg_left (last z hzs) (U.g_pos z.t).le
    linarith
  · have hM := (h z hz).2.pos
    obtain ⟨a1, a2, -, -, -⟩ := hS z hz
    obtain ⟨g0, g1⟩ := hg z hz
    refine (norm_dv_le _ _).trans ?_
    have e1 : V z = V z * (M z)⁻¹ * M z := by field_simp
    have e2 : G z = M z • (M z)⁻¹ • G z := by rw [smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
    change |U.g z.t * V z| + _ ≤ _
    rw [e2, norm_smul, Real.norm_of_nonneg hM.le, e1, abs_mul, abs_mul, abs_of_pos g0, abs_of_pos hM]
    have h1 := mul_le_mul_of_nonneg_left a1 (mul_pos g0 hM).le
    have h2 := mul_le_mul_of_nonneg_left a2 hM.le
    have h3 := mul_pos g0 hM
    linarith

end UniverseBirth
