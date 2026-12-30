/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.BarRegion

/-!
# One step under a barrier: the barrier as a rough ceiling
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

open Mink

variable {d : ℕ} {ξ : ℝ}

namespace Bar

variable {U : Mon d ξ} {T c lam ρ : ℝ} (S : Bar U.toReg T c lam ρ) (hB : BigLam U T c lam ρ)

/-- The unit of size. -/
noncomputable def x (lam : ℝ) : ℝ := Real.exp (lam / 16)

lemma x_pos (lam : ℝ) : 0 < x lam := Real.exp_pos _

lemma x_big (hB : BigLam U T c lam ρ) : 2001 ≤ x lam := x_ge hB

lemma pw (hB : BigLam U T c lam ρ) {m n : ℕ} (h : m ≤ n) : x lam ^ m ≤ x lam ^ n :=
  pow_le_pow_right₀ (by linarith [x_big hB]) h

open Classical in
/-- The barrier, extended to all the events, and lowered. -/
noncomputable def V (z : Mink d) : ℝ :=
  (if z ∈ U.cone T lam ρ then (if U.v z.t < T + c + 1 then S.W z else Real.exp (c + 1) * x lam) else 0) -
    (x lam ^ 8)⁻¹ / 2

lemma V_eq {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : S.V z = S.W z - (x lam ^ 8)⁻¹ / 2 := by
  rw [V, ite_eq_left hz.1, ite_eq_left (show U.v z.t < T + c + 1 from hz.2)]

lemma W_le_B {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : S.W z ≤ Real.exp (c + 1) * x lam := by
  refine (S.W_le_exp hz).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (x_pos _).le)
  have h : U.v z.t < T + c + 1 := hz.2
  linarith

lemma W_mono {z w : Mink d} (hzw : z ≤ w) (hz : z ∈ U.slab T c lam ρ) (hw : w ∈ U.slab T c lam ρ) :
    S.W z ≤ S.W w := by
  have hzw' : ‖w.x - z.x‖ ≤ w.t - z.t := hzw
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → Mink d, γ = fun r => z + r • (w - z) := ⟨_, rfl⟩
  have hv : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ U.slab T c lam ρ := fun r hr => by
    have h := convex_slab hz hw (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel _ _)
    have e : γ r = (1 - r) • z + r • w := by rw [hγ]; module
    rw [e]; exact h
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => S.W (γ r)) (S.W' (γ r) (w - z)) r := fun r hr => by
    have h1 : HasDerivAt γ (w - z) r := by
      rw [hγ]; simpa using ((hasDerivAt_id r).smul_const (w - z)).const_add z
    exact (S.hasDeriv_W (hv r hr)).comp_hasDerivAt r h1
  have hm : MonotoneOn (fun r => S.W (γ r)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [(hd r (interior_subset hr)).deriv]
    exact S.W'_nonneg (hv r (interior_subset hr)) hzw'
  have := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have e0 : γ 0 = z := by rw [hγ]; simp
  have e1 : γ 1 = w := by rw [hγ]; simp
  simpa only [e0, e1] using this

lemma t_mono {z w : Mink d} (hzw : z ≤ w) : z.t ≤ w.t := by
  have h : ‖w.x - z.x‖ ≤ w.t - z.t := hzw
  linarith [norm_nonneg (w.x - z.x)]

lemma V_mono : Monotone S.V := by
  intro z w hzw
  have ht := t_mono hzw
  have hB : 0 < Real.exp (c + 1) * x lam := mul_pos (Real.exp_pos _) (x_pos _)
  rw [V, V]
  refine sub_le_sub_right ?_ _
  by_cases hz : z ∈ U.cone T lam ρ
  · have hw := upper_cone hzw hz
    rw [ite_eq_left hz, ite_eq_left hw]
    by_cases hv : U.v w.t < T + c + 1
    · have hv' := (U.v_strictMono.monotone ht).trans_lt hv
      rw [ite_eq_left hv, ite_eq_left hv']; exact S.W_mono hzw ⟨hz, hv'⟩ ⟨hw, hv⟩
    · rw [ite_eq_right hv]; split_ifs with h
      · exact S.W_le_B ⟨hz, h⟩
      · exact le_rfl
  · rw [ite_eq_right hz]; split_ifs with h h'
    · exact (S.W_pos ⟨h, h'⟩).le
    · exact hB.le
    · exact le_rfl

lemma measurable_ind {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {f : Mink d → E}
    (hf : ContinuousOn f (U.slab T c lam ρ)) : Measurable ((U.slab T c lam ρ).indicator f) := by
  classical
  have h := hf.measurable_piecewise (g := fun _ => (0 : E)) continuousOn_const isOpen_slab.measurableSet
  exact (piecewise_eq_indicator (s := U.slab T c lam ρ) (f := f)) ▸ h

lemma contv : Continuous fun z : Mink d => U.v z.t := U.v_continuous.comp continuous_fst

lemma V_meas : Measurable S.V := by
  classical
  have h1 := measurable_ind (fun _ hz => (S.hasDeriv_W hz).continuousAt.continuousWithinAt : ContinuousOn S.W _)
  have hO : MeasurableSet {z : Mink d | U.v z.t < T + c + 1} :=
    (isOpen_lt (contv (U := U)) continuous_const).measurableSet
  have e : S.V = fun z => (U.cone T lam ρ).indicator (fun z => (U.slab T c lam ρ).indicator S.W z +
      {z : Mink d | U.v z.t < T + c + 1}ᶜ.indicator (fun _ => Real.exp (c + 1) * x lam) z) z -
      (x lam ^ 8)⁻¹ / 2 := by
    funext z
    rw [V]; congr 1
    by_cases h : z ∈ U.cone T lam ρ
    · rw [ite_eq_left h, indicator_of_mem h]
      by_cases h' : U.v z.t < T + c + 1
      · rw [ite_eq_left h', indicator_of_mem (show z ∈ U.slab T c lam ρ from ⟨h, h'⟩),
          indicator_of_notMem (show z ∉ {z : Mink d | U.v z.t < T + c + 1}ᶜ from fun h2 => h2 h'), add_zero]
      · rw [ite_eq_right h', indicator_of_notMem (show z ∉ U.slab T c lam ρ from fun h2 => h' h2.2),
          indicator_of_mem (show z ∈ {z : Mink d | U.v z.t < T + c + 1}ᶜ from h'), zero_add]
    · rw [ite_eq_right h, indicator_of_notMem h]
  rw [e]
  exact ((h1.add (measurable_const.indicator hO.compl)).indicator isOpen_cone.measurableSet).sub_const _

/-- Where the barrier matters. -/
def A : Set (Mink d) := {z | z ∈ U.cone T lam ρ ∧ U.v z.t ≤ T + c ∧ (x lam ^ 8)⁻¹ / 2 < S.W z}
/-- Above the barrier. -/
def 𝒯 : Set (Mink d) := {z | 1 - (x lam ^ 8)⁻¹ / 2 < S.V z} ∪ {z | T + c < U.v z.t}
/-- The neighbourhood. -/
noncomputable def Nb : Set (Mink d) := Metric.cthickening (1 / x lam ^ 16) S.A

lemma mem_slab {z : Mink d} (h1 : z ∈ U.cone T lam ρ) (h2 : U.v z.t ≤ T + c) : z ∈ U.slab T c lam ρ :=
  ⟨h1, h2.trans_lt (by linarith)⟩

lemma A_eq : S.A = U.cone T lam ρ ∩ {z | U.v z.t ≤ T + c} ∩ {z | 0 < S.V z} := by
  ext z; constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, ?_⟩; change 0 < S.V z; rw [S.V_eq (mem_slab h1 h2)]; linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, ?_⟩; change 0 < S.V z at h3; rw [S.V_eq (mem_slab h1 h2)] at h3; linarith

lemma under_eq : S.under = U.cone T lam ρ ∩ {z | U.v z.t ≤ T + c} ∩ {z | S.V z ≤ 1 - (x lam ^ 8)⁻¹ / 2} := by
  ext z; constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, ?_⟩; change S.V z ≤ _; rw [S.V_eq (mem_slab h1 h2)]; linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, ?_⟩; change S.V z ≤ _ at h3; rw [S.V_eq (mem_slab h1 h2)] at h3; linarith

lemma meas_v : MeasurableSet {z : Mink d | U.v z.t ≤ T + c} := measurableSet_le contv.measurable measurable_const

lemma measA : MeasurableSet S.A := by
  rw [A_eq]; exact (isOpen_cone.measurableSet.inter meas_v).inter (measurableSet_lt measurable_const S.V_meas)

lemma meas_under : MeasurableSet S.under := by
  rw [under_eq]; exact (isOpen_cone.measurableSet.inter meas_v).inter (measurableSet_le S.V_meas measurable_const)

lemma A_sub : S.A ⊆ U.slab T c lam ρ := fun _ hz => mem_slab hz.1 hz.2.1
lemma under_sub : S.under ⊆ U.slab T c lam ρ := fun _ hz => mem_slab hz.1 hz.2.1

lemma near1 (hB : BigLam U T c lam ρ) {q : Mink d} (hq : q ∈ S.Nb) {z : Mink d} (hz : ‖z‖ ≤ 2 / x lam ^ 16) :
    q + z ∈ U.slab T c lam ρ ∧ (x lam ^ 8)⁻¹ / 4 ≤ S.W (q + z) := by
  have hx : 0 < x lam ^ 16 := pow_pos (x_pos _) _
  have h1 : (1 : ℝ) / x lam ^ 16 < 2 / x lam ^ 16 := div_lt_div_of_pos_right one_lt_two hx
  obtain ⟨a, ha, h2⟩ := Metric.mem_thickening_iff.1
    (Metric.cthickening_subset_thickening' (by positivity) h1 _ hq)
  refine S.near hB ha.1 ha.2.1 ha.2.2 ?_
  rw [dist_eq_norm] at h2
  have e : q + z - a = (q - a) + z := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  change _ ≤ 4 / x lam ^ 16
  have : 4 / x lam ^ 16 = 2 / x lam ^ 16 + 2 / x lam ^ 16 := by ring
  linarith

lemma near0 (hB : BigLam U T c lam ρ) {q : Mink d} (hq : q ∈ S.Nb) :
    q ∈ U.slab T c lam ρ ∧ (x lam ^ 8)⁻¹ / 4 ≤ S.W q := by
  have := S.near1 hB hq (z := 0) (by rw [norm_zero]; have := x_pos lam; positivity)
  rwa [add_zero] at this

lemma near2 (hB : BigLam U T c lam ρ) {q : Mink d} (hq : q ∈ S.Nb) {z : Mink d} (hz : ‖z‖ ≤ 1 / x lam ^ 16) :
    q + z ∈ U.slab T c lam ρ :=
  (S.near1 hB hq (hz.trans (div_le_div_of_nonneg_right one_le_two (pow_pos (x_pos _) _).le))).1

lemma nhds_slab {z : Mink d} (hz : z ∈ U.slab T c lam ρ) : U.slab T c lam ρ ∈ 𝓝 z := isOpen_slab.mem_nhds hz

/-! ### Density -/

/-- The density. -/
noncomputable def ϱ (_ : Bar U.toReg T c lam ρ) (z : Mink d) : ℝ := U.g z.t * Real.exp (U.v z.t)

lemma ϱ_cont : Continuous S.ϱ :=
  (U.cont_g.comp continuous_fst).mul (Real.continuous_exp.comp contv)

lemma dens (hB : BigLam U T c lam ρ) (R : Set (Mink d)) (hR : MeasurableSet R) (h : R ⊆ U.slab T c lam ρ) :
    U.μ R = ∫⁻ z in R, ENNReal.ofReal (S.ϱ z) := U.dens R hR fun _ hz => after hB (h hz)

lemma exp_v (z : Mink d) : Real.exp (U.v z.t) = Real.exp T * Real.exp (U.v z.t - T) := by
  rw [← Real.exp_add]; congr 1; ring

lemma ϱ_le (hB : BigLam U T c lam ρ) {z : Mink d} (hz : z ∈ U.slab T c lam ρ) :
    S.ϱ z ≤ x lam ^ 2 * Real.exp T := by
  have h1 := g_le hB hz
  have h2 : Real.exp (U.v z.t - T) ≤ x lam := by
    refine Real.exp_le_exp.2 ?_
    have h : U.v z.t < T + c + 1 := hz.2
    linarith [hB.c_le]
  have hx := x_pos lam
  rw [ϱ, exp_v (T := T)]
  calc _ ≤ x lam * (Real.exp T * x lam) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (by positivity) hx.le
    _ = _ := by ring

lemma ϱ_ge (hB : BigLam U T c lam ρ) {q : Mink d} (hq : q ∈ S.Nb) : Real.exp T / x lam ^ 16 ≤ S.ϱ q := by
  obtain ⟨hs, hW⟩ := S.near0 hB hq
  have hx := x_pos lam
  have hM := S.M_pos hs
  have h1 : (x lam)⁻¹ ≤ S.M q := by
    have := S.M_ge q hs; rwa [Real.exp_neg] at this
  have h2 : (x lam)⁻¹ ≤ U.g q.t := g_ge hB _
  have e : Real.exp (U.v q.t - T) = S.W q * S.M q := by rw [W]; field_simp
  have h3 : (x lam ^ 8)⁻¹ / 4 * (x lam)⁻¹ ≤ S.W q * S.M q := mul_le_mul hW h1 (by positivity) (S.W_pos hs).le
  rw [ϱ, exp_v (T := T), e]
  have h4 : (x lam)⁻¹ * (Real.exp T * ((x lam ^ 8)⁻¹ / 4 * (x lam)⁻¹)) ≤
      U.g q.t * (Real.exp T * (S.W q * S.M q)) :=
    mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le) (by positivity) (g_pos _).le
  refine le_trans ?_ h4
  have h5 : 4 * x lam ^ 10 ≤ x lam ^ 16 := by
    have := pw hB (show 11 ≤ 16 by norm_num)
    have h6 : x lam ^ 11 = x lam * x lam ^ 10 := by ring
    have := x_big hB
    have h7 : 0 < x lam ^ 10 := by positivity
    nlinarith
  have h6 : (x lam ^ 16)⁻¹ ≤ (4 * x lam ^ 10)⁻¹ := inv_anti₀ (by positivity) h5
  calc _ = Real.exp T * (x lam ^ 16)⁻¹ := div_eq_mul_inv _ _
    _ ≤ Real.exp T * (4 * x lam ^ 10)⁻¹ := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
    _ = _ := by field_simp

lemma rad_nonneg (hB : BigLam U T c lam ρ) : 0 ≤ U.rad T c lam ρ := by
  rw [Reg.rad]; have := hB.ρ_ge; positivity

lemma vol_le (hB : BigLam U T c lam ρ) : volume (U.slab T c lam ρ) ≤ ENNReal.ofReal (x lam) := by
  have h0 := rad_nonneg hB
  refine (measure_mono (t := Metric.closedBall (0 : Mink d) (U.rad T c lam ρ + 1)) fun z hz => ?_).trans
    ((volume_closedBall_le (by linarith)).trans (ENNReal.ofReal_le_ofReal hB.volA))
  rw [mem_closedBall_zero_iff]; linarith [slab_bdd hz]

lemma μ_le (hB : BigLam U T c lam ρ) : U.μ S.under ≤ ENNReal.ofReal (x lam ^ 16 * Real.exp T) := by
  have hx := x_pos lam
  rw [S.dens hB _ S.meas_under S.under_sub]
  calc ∫⁻ z in S.under, ENNReal.ofReal (S.ϱ z) ≤ ∫⁻ _ in S.under, ENNReal.ofReal (x lam ^ 2 * Real.exp T) :=
        setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal (S.ϱ_le hB (S.under_sub hz))
    _ = ENNReal.ofReal (x lam ^ 2 * Real.exp T) * volume S.under := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (x lam ^ 2 * Real.exp T) * ENNReal.ofReal (x lam) := by
        gcongr; exact (measure_mono S.under_sub).trans (vol_le hB)
    _ = ENNReal.ofReal (x lam ^ 3 * Real.exp T) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pw hB (by norm_num)) (Real.exp_pos _).le)

lemma σ_bd (hB : BigLam U T c lam ρ) {q : Mink d} (hq : q ∈ S.Nb) :
    1 / x lam ^ 16 ≤ S.σ q ∧ S.σ q ≤ x lam ^ 16 ∧ lf (S.p q) ≤ x lam ^ 16 := by
  obtain ⟨hs, hW⟩ := S.near0 hB hq
  have hx := x_pos lam
  have hX := x_big hB
  have h2 : (x lam)⁻¹ ≤ U.g q.t := g_ge hB _
  have h3 := g_le hB hs
  obtain ⟨h4, h5⟩ := S.sQ_bd hs
  have h6 := S.W_le hB hs
  have hg := g_pos (U := U) q.t
  have hW0 := S.W_pos hs
  refine ⟨?_, ?_, ?_⟩
  · have h7 : (x lam ^ 8)⁻¹ / 4 * (x lam)⁻¹ * (2 / 5) ≤ S.σ q :=
      mul_le_mul (mul_le_mul hW h2 (by positivity) hW0.le) h4 (by norm_num) (by positivity)
    refine le_trans ?_ h7
    have h8 : 10 * x lam ^ 9 ≤ x lam ^ 16 := by
      have := pw hB (show 10 ≤ 16 by norm_num)
      have h6 : x lam ^ 10 = x lam * x lam ^ 9 := by ring
      have h7 : 0 < x lam ^ 9 := by positivity
      nlinarith
    calc 1 / x lam ^ 16 ≤ 1 / (10 * x lam ^ 9) := one_div_le_one_div_of_le (by positivity) h8
      _ = _ := by field_simp; norm_num
  · have h7 : S.σ q ≤ x lam ^ 2 * x lam * 2 :=
      mul_le_mul (mul_le_mul h6 h3 hg.le (by positivity)) h5 (Real.sqrt_nonneg _) (by positivity)
    refine h7.trans ?_
    have := pw hB (show 4 ≤ 16 by norm_num)
    have h6 : x lam ^ 4 = x lam * x lam ^ 3 := by ring
    have h7 : 0 < x lam ^ 3 := by positivity
    nlinarith
  · rw [S.lf_p hs, div_le_iff₀ (by linarith)]
    have h1 := pw hB (show 1 ≤ 16 by norm_num)
    rw [pow_one] at h1
    have h7 : 2001 * (2 / 5) ≤ x lam ^ 16 * √(S.Q q) := mul_le_mul (hX.trans h1) h4 (by norm_num) (by positivity)
    linarith [S.P_le q hs]

/-! ### Roughness -/

/-- The logarithm of the density, up to a constant, made constant outside of the region. -/
noncomputable def G (_ : Bar U.toReg T c lam ρ) (t : ℝ) : ℝ :=
  U.logd (max (U.start T lam) (min (U.time (T + c + 1)) t)) - (T - 2 * lam)

lemma start_after (hB : BigLam U T c lam ρ) : U.η₁ ≤ U.start T lam := U.le_time_iff.2 hB.start_ge

lemma G_mono (hB : BigLam U T c lam ρ) : Monotone S.G := fun a b hab =>
  sub_le_sub_right (U.mono _ _ ((start_after hB).trans (le_max_left _ _))
    (max_le_max le_rfl (min_le_min le_rfl hab))) _

lemma G_eq (hB : BigLam U T c lam ρ) {z : Mink d} (hz : z ∈ U.slab T c lam ρ) :
    S.G z.t = U.logd z.t - (T - 2 * lam) := by
  have h1 : z.t ≤ U.time (T + c + 1) := U.v_strictMono.le_iff_le.1 (by rw [U.v_time]; exact hz.2.le)
  rw [G, min_eq_right h1, max_eq_right hz.1.1.le]

lemma G_bd (hB : BigLam U T c lam ρ) (t : ℝ) : 0 ≤ S.G t ∧ S.G t ≤ x lam ^ 16 := by
  obtain ⟨s, hs⟩ : ∃ s, s = max (U.start T lam) (min (U.time (T + c + 1)) t) := ⟨_, rfl⟩
  have hl := hB.lam_ge
  have hc := hB.c0
  have e1 : U.v (U.start T lam) = T - 3 / 2 * lam := U.v_time _
  have e2 : U.v (U.time (T + c + 1)) = T + c + 1 := U.v_time _
  have h1 : U.start T lam ≤ s := hs ▸ le_max_left _ _
  have h2 : s ≤ U.time (T + c + 1) := by
    rw [hs]; refine max_le (U.v_strictMono.le_iff_le.1 ?_) (min_le_left _ _)
    rw [e1, e2]; linarith
  have h3 := U.v_strictMono.monotone h1
  have h4 := U.v_strictMono.monotone h2
  rw [e1] at h3; rw [e2] at h4
  have hg := g_pos (U := U) s
  have h5 : Real.log (U.g s) ≤ lam / 16 := by
    rw [Real.log_le_iff_le_exp hg]; exact hB.g_up s ((start_after hB).trans h1) h4
  have h6 : -(lam / 16) ≤ Real.log (U.g s) := by
    rw [Real.le_log_iff_exp_le hg, Real.exp_neg]; exact g_ge hB _
  have h7 : 1 + (lam / 16 * 16) ≤ x lam ^ 16 := by
    rw [x, ← Real.exp_nat_mul]
    have := Real.quadratic_le_exp_of_nonneg (x := ((16 : ℕ) : ℝ) * (lam / 16)) (by positivity)
    push_cast at this ⊢; nlinarith
  have h8 : 3 * lam ≤ x lam ^ 16 := by
    rw [x, ← Real.exp_nat_mul]
    have := Real.quadratic_le_exp_of_nonneg (x := ((16 : ℕ) : ℝ) * (lam / 16)) (by positivity)
    push_cast at this ⊢; nlinarith
  rw [G, ← hs, Reg.logd]
  have := hB.c_le
  constructor <;> linarith

lemma sub_le_log {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (ham : a ≤ m) (hbm : b ≤ m) :
    |a - b| ≤ m * |Real.log a - Real.log b| := by
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≤ m → a - b ≤ m * |Real.log a - Real.log b| := fun {a b} ha hb h => by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne', inv_div] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 ha.le
    have e : a * (1 - b / a) = a - b := by field_simp
    rw [e] at h2
    refine h2.trans ?_
    calc _ ≤ a * |Real.log a - Real.log b| := mul_le_mul_of_nonneg_left (le_abs_self _) ha.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h (abs_nonneg _)
  rw [abs_le]
  have h1 := key ha hb ham
  have h2 := key hb ha hbm
  rw [abs_sub_comm] at h2
  constructor <;> linarith

lemma g_diff (hB : BigLam U T c lam ρ) {z w : Mink d} (hz : z ∈ U.slab T c lam ρ) (hw : w ∈ U.slab T c lam ρ) :
    |U.g z.t - U.g w.t| ≤ x lam ^ 2 * (‖z - w‖ + |U.logd z.t - U.logd w.t|) := by
  have hx := x_pos lam
  have hX := x_big hB
  refine (sub_le_log (g_pos _) (g_pos _) (g_le hB hz) (g_le hB hw)).trans ?_
  have e : Real.log (U.g z.t) - Real.log (U.g w.t) =
      (U.logd z.t - U.logd w.t) - (U.v z.t - U.v w.t) := by rw [Reg.logd, Reg.logd]; ring
  have h1 := abs_v_le hB hz hw
  have h2 : |Real.log (U.g z.t) - Real.log (U.g w.t)| ≤ |U.logd z.t - U.logd w.t| + x lam * ‖z - w‖ := by
    rw [e]; exact (abs_sub _ _).trans (add_le_add le_rfl h1)
  have h3 := abs_nonneg (U.logd z.t - U.logd w.t)
  calc _ ≤ x lam * (|U.logd z.t - U.logd w.t| + x lam * ‖z - w‖) := mul_le_mul_of_nonneg_left h2 hx.le
    _ ≤ x lam * (x lam * |U.logd z.t - U.logd w.t| + x lam * ‖z - w‖) := by
      gcongr; exact le_mul_of_one_le_left h3 (by linarith)
    _ = _ := by ring

lemma ex_two : Real.exp (lam / 8) = x lam ^ 2 := by
  rw [x, ← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma L_diff (hB : BigLam U T c lam ρ) {z w : Mink d} (hz : z ∈ U.slab T c lam ρ) (hw : w ∈ U.slab T c lam ρ) :
    ‖S.L z - S.L w‖ ≤ 2 * x lam ^ 3 * (‖z - w‖ + |U.logd z.t - U.logd w.t|) := by
  have hx := x_pos lam
  have hX := x_big hB
  have h1 := S.lipP z hz w hw
  have h2 := S.lipk z hz w hw
  have h3 := g_diff hB hz hw
  rw [ex_two] at h1 h2
  obtain ⟨s, hs⟩ : ∃ s, s = ‖z - w‖ + |U.logd z.t - U.logd w.t| := ⟨_, rfl⟩
  rw [← hs] at h1 h2 h3 ⊢
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have e : S.L z - S.L w = dv (S.P z * U.g z.t - S.P w * U.g w.t) (-(S.k z - S.k w)) := by
    refine ContinuousLinearMap.ext fun q => ?_
    have a1 := dv_apply (S.P z * U.g z.t) (-S.k z) (q : ℝ × EuclideanSpace ℝ (Fin d))
    have a2 := dv_apply (S.P w * U.g w.t) (-S.k w) (q : ℝ × EuclideanSpace ℝ (Fin d))
    have a3 := dv_apply (S.P z * U.g z.t - S.P w * U.g w.t) (-(S.k z - S.k w)) (q : ℝ × EuclideanSpace ℝ (Fin d))
    refine Eq.trans ?_ a3.symm
    refine (congrArg₂ (· - ·) a1 a2).trans ?_
    simp only [inner_neg_left, inner_sub_left]
    ring
  rw [e]
  refine (norm_dv_le _ _).trans ?_
  rw [norm_neg]
  have e2 : S.P z * U.g z.t - S.P w * U.g w.t = (S.P z - S.P w) * U.g z.t + S.P w * (U.g z.t - U.g w.t) := by ring
  have hPw : |S.P w| ≤ 2 := by
    rw [abs_of_pos (by linarith [S.P_ge w hw])]; exact S.P_le w hw
  have h4 : |S.P z * U.g z.t - S.P w * U.g w.t| ≤ x lam ^ 2 * s * x lam + 2 * (x lam ^ 2 * s) := by
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (g_pos (U := U) z.t)]
    exact add_le_add (mul_le_mul h1 (g_le hB hz) (g_pos _).le (by positivity))
      (mul_le_mul hPw h3 (abs_nonneg _) (by norm_num))
  have h5 : 3 * (x lam ^ 2 * s) ≤ x lam * (x lam ^ 2 * s) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc _ ≤ x lam ^ 2 * s * x lam + 2 * (x lam ^ 2 * s) + x lam ^ 2 * s := add_le_add h4 h2
    _ ≤ x lam ^ 2 * s * x lam + x lam * (x lam ^ 2 * s) := by linarith
    _ = _ := by ring

lemma W'_diff (hB : BigLam U T c lam ρ) {z w : Mink d} (hz : z ∈ U.slab T c lam ρ) (hw : w ∈ U.slab T c lam ρ) :
    ‖S.W' z - S.W' w‖ ≤ x lam ^ 16 * (‖z - w‖ + |U.logd z.t - U.logd w.t|) := by
  have hx := x_pos lam
  have hX := x_big hB
  have h1 := S.L_diff hB hz hw
  have h2 := S.W_lip hB hz hw
  have h3 := S.L_le hB hz
  have h4 := S.W_le hB hw
  change _ ≤ 3 * x lam ^ 3 * _ at h2
  change _ ≤ 3 * x lam at h3
  change _ ≤ x lam ^ 2 at h4
  have hs1 : ‖z - w‖ ≤ ‖z - w‖ + |U.logd z.t - U.logd w.t| := le_add_of_nonneg_right (abs_nonneg _)
  obtain ⟨s, hs⟩ : ∃ s, s = ‖z - w‖ + |U.logd z.t - U.logd w.t| := ⟨_, rfl⟩
  rw [← hs] at h1 hs1 ⊢
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have e : S.W' z - S.W' w = (S.W z - S.W w) • S.L z + S.W w • (S.L z - S.L w) := by
    rw [W'_eq, W'_eq]; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (S.W_pos hw).le]
  have h5 : |S.W z - S.W w| * ‖S.L z‖ ≤ 3 * x lam ^ 3 * s * (3 * x lam) :=
    mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left hs1 (by positivity))) h3 (norm_nonneg _) (by positivity)
  have h6 : S.W w * ‖S.L z - S.L w‖ ≤ x lam ^ 2 * (2 * x lam ^ 3 * s) :=
    mul_le_mul h4 h1 (norm_nonneg _) (by positivity)
  have h7 : 9 * x lam ^ 4 + 2 * x lam ^ 5 ≤ x lam ^ 16 := by
    have a := pw hB (show 6 ≤ 16 by norm_num)
    have b := pw hB (show 4 ≤ 5 by norm_num)
    have c : x lam ^ 6 = x lam * x lam ^ 5 := by ring
    have d : 0 < x lam ^ 5 := by positivity
    nlinarith
  calc _ ≤ _ := add_le_add h5 h6
    _ = (9 * x lam ^ 4 + 2 * x lam ^ 5) * s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h7 hs0

lemma rough (hB : BigLam U T c lam ρ) : ∀ r δ : ℝ, 0 < r → (x lam ^ 16) ^ 2 * r ≤ δ → δ ≤ 1 / x lam ^ 16 →
    ∃ E : Set (Mink d), MeasurableSet E ∧ volume E ≤ ENNReal.ofReal ((x lam ^ 16) ^ 3 * r / δ) ∧
    ∀ q ∈ S.Nb, ¬ Metric.closedBall q r ⊆ E → ∀ z : Mink d, ‖z‖ ≤ r →
      |S.ϱ (q + z) - S.ϱ q| ≤ δ * S.ϱ q ∧ ‖S.W' (q + z) - S.W' q‖ ≤ δ := by
  have h1 := pw hB (show 1 ≤ 16 by norm_num)
  rw [pow_one] at h1
  have hX := x_big hB
  refine rough_of_monotone (b := T - 2 * lam) (g := S.G) (rA := U.rad T c lam ρ) (by linarith) (rad_nonneg hB)
    (hB.sect.trans h1) (fun z hz => by linarith [slab_bdd (S.near0 hB hz).1]) (S.G_mono hB)
    (fun t => (S.G_bd hB t).1) (fun t => (S.G_bd hB t).2) (fun q hq z hz => ?_) fun q hq z hz => ?_
  · have h := S.near2 hB hq hz
    rw [S.G_eq hB h, ϱ, Reg.logd]
    have e : T - 2 * lam + (U.v (q + z).t + Real.log (U.g (q + z).t) - (T - 2 * lam)) =
      Real.log (U.g (q + z).t) + U.v (q + z).t := by ring
    rw [e, Real.exp_add, Real.exp_log (g_pos _)]
  · have h := S.near2 hB hq hz
    have h2 := S.W'_diff hB h (S.near0 hB hq).1
    rw [S.G_eq hB h, S.G_eq hB (S.near0 hB hq).1, sub_sub_sub_cancel_right, ← mul_add]
    rwa [add_sub_cancel_left] at h2

end Bar

end UniverseBirth
