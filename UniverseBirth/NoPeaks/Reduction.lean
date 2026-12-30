/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Horizon.TheoremB2
public import UniverseBirth.NoPeaks.Outline
public import UniverseBirth.Threshold.BirthBlur
public import UniverseBirth.Threshold.ConformalCoordinates
public import UniverseBirth.TooSlow.Theorem

/-!
# The criterion without peaks of the density: reduction to conformal coordinates

With a horizon, `𝔟 < ∞` and Theorem B (2) applies. If `ℓ` is unbounded, `𝔟 = ∞` and `corollarySlow`
applies. Otherwise the expansion is a `Mon` in conformal coordinates.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

namespace NoPeaks

open Expansion Hyp

variable {E : Expansion} {d : ℕ}

/-- `a` is nondecreasing after `t₁`. -/
def MonoFrom (E : Expansion) (t₁ : ℝ) : Prop := t₁ ∈ E.I ∧ MonotoneOn E.a (E.I ∩ Ici t₁)

lemma MonoFrom.v_le {t₁ : ℝ} (h : MonoFrom E t₁) (hE : E.FinitePasts d) {s t : ℝ} (hs : s ∈ E.I)
    (ht : t ∈ E.I) (h1 : t₁ ≤ s) (h2 : s ≤ t) :
    E.v d t ≤ E.v d s + E.a t ^ (d + 1) * E.eta s t := by
  have := integral_pow_le (d := d) hs ht h2 (M := E.a t) fun u hu =>
    h.2 ⟨I_ordConnected.out hs ht hu, h1.trans hu.1⟩ ⟨ht, h1.trans h2⟩ hu.2
  linarith [v_sub hE hs ht h2]

lemma MonoFrom.pow_le {t₁ : ℝ} (h : MonoFrom E t₁) {s t : ℝ} (hs : s ∈ E.I)
    (ht : t ∈ E.I) (h1 : t₁ ≤ s) (h2 : s ≤ t) : E.a s ^ (d + 1) ≤ E.a t ^ (d + 1) :=
  pow_le_pow_left₀ (a_pos hs).le (h.2 ⟨hs, h1⟩ ⟨ht, h1.trans h2⟩ h2) _

lemma MonoFrom.ell_le {t₁ : ℝ} (h : MonoFrom E t₁) (hE : E.FinitePasts d) {s t : ℝ} (hs : s ∈ E.I)
    (ht : t ∈ E.I) (h1 : t₁ ≤ s) (h2 : s ≤ t) : E.ell d t ≤ E.ell d s + E.eta s t := by
  have h3 := pow_pos (a_pos hs) (d + 1)
  have h4 := pow_pos (a_pos ht) (d + 1)
  have h6 : 0 ≤ E.v d s := ENNReal.toReal_nonneg
  change E.v d t / _ ≤ E.v d s / _ + _
  rw [div_le_iff₀ h4, add_mul]
  have h7 : E.v d s ≤ E.v d s / E.a s ^ (d + 1) * E.a t ^ (d + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h3]; exact mul_le_mul_of_nonneg_left (h.pow_le hs ht h1 h2) h6
  linarith [h.v_le hE hs ht h1 h2]

/-- When the volume grows by a factor at most `e`, `ℓ` keeps a proportion at least `1 / e`. -/
lemma MonoFrom.ell_ge {t₁ : ℝ} (h : MonoFrom E t₁) (hE : E.FinitePasts d) {s t : ℝ} (hs : s ∈ E.I)
    (ht : t ∈ E.I) (h1 : t₁ ≤ s) (h2 : s ≤ t) (hv : Real.log (E.v d t) ≤ Real.log (E.v d s) + 1) :
    E.ell d t * Real.exp (-1) ≤ E.ell d s := by
  have h3 := pow_pos (a_pos hs) (d + 1)
  have h4 := pow_pos (a_pos ht) (d + 1)
  have p1 := v_pos hE hs
  have p2 := v_pos hE ht
  have h5 : E.v d t * Real.exp (-1) ≤ E.v d s := by
    have := Real.exp_le_exp.2 hv
    rw [Real.exp_log p2, Real.exp_add, Real.exp_log p1] at this
    calc _ ≤ E.v d s * Real.exp 1 * Real.exp (-1) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; norm_num
  change E.v d t / _ * _ ≤ E.v d s / _
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ p1.le h5 h3 (h.pow_le hs ht h1 h2)

/-- With a horizon, the birth blur is finite. -/
lemma MonoFrom.blur_lt_top {t₁ : ℝ} (h : MonoFrom E t₁) (hE : E.FinitePasts d) (hH : E.Horizon) :
    E.blur d < ∞ := by
  have hL : ∀ s ∈ E.I, t₁ ≤ s → E.ell d s ≤ E.ell d t₁ + E.rem t₁ := fun s hs h0 => by
    have h1 := h.ell_le hE h.1 hs le_rfl h0
    rw [eta_eq_rem hH h.1 hs h0] at h1
    linarith [rem_nonneg (E := E) (t := s)]
  have hsplit : {t ∈ E.I | 1 ≤ E.V d t}
      ⊆ ({t ∈ E.I | 1 ≤ E.V d t} ∩ Iic t₁) ∪ (E.I ∩ Ioi t₁) := fun t ht => by
    rcases le_or_gt t t₁ with h1 | h1
    · exact Or.inl ⟨ht, h1⟩
    · exact Or.inr ⟨ht.1, h1⟩
  refine (lintegral_mono_set hsplit).trans_lt ((lintegral_union_le _ _ _).trans_lt
    (ENNReal.add_lt_top.2 ⟨blur_early hE h.1, ?_⟩))
  refine (setLIntegral_mono' (measurableSet_I.inter measurableSet_Ioi)
    (g := fun t => ENNReal.ofReal ((E.ell d t₁ + E.rem t₁) * (E.a t)⁻¹)) fun t ht =>
      ENNReal.ofReal_le_ofReal ?_).trans_lt
    ((integrable_rem hH h.1).const_mul _).lintegral_lt_top
  change E.ell d t ^ 2 * (E.a t ^ d / E.v d t) ≤ _
  rw [sq, mul_assoc, ell_mul_level hE ht.1]
  exact mul_le_mul_of_nonneg_right (hL t ht.1 ht.2.le) (inv_pos.2 (a_pos ht.1)).le

/-- The volume is large after some instant. -/
lemma exists_late (hE : E.FinitePasts d) (hV : E.InfiniteVolume d) {t₁ : ℝ} (h₁ : t₁ ∈ E.I) (r : ℝ) :
    ∃ t ∈ E.I, t₁ ≤ t ∧ r ≤ Real.log (E.v d t) := by
  obtain ⟨t, ht, h1, h2⟩ := Hyp.exists_level hE hV h₁ (u := max r (Real.log (E.v d t₁))) (le_max_right _ _)
  exact ⟨t, ht, h1, h2 ▸ le_max_left _ _⟩

/-- If `ℓ` is unbounded, the birth blur is infinite. -/
lemma MonoFrom.blur_eq_top {t₁ : ℝ} (h : MonoFrom E t₁) (hE : E.FinitePasts d) (hV : E.InfiniteVolume d)
    (hell : E.EllUnbounded d) : E.blur d = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨t₂, h₂, h12, hv2⟩ := exists_late hE hV h.1 1
  obtain ⟨t₃, h₃, h23, hv3⟩ := exists_late hE hV h₂ (Real.log (E.v d t₂) + 1)
  obtain ⟨t, ht, h3t, hl⟩ := hell ((r + 1) * Real.exp 1) t₃ h₃
  have hv := level_mono hE h₃ ht h3t
  obtain ⟨s, hs, h2s, hvs⟩ := Hyp.exists_level hE hV h₂ (u := Real.log (E.v d t) - 1) (by linarith)
  have hst : s ≤ t := by
    by_contra hc
    have := level_mono hE ht hs (not_le.1 hc).le
    linarith
  have hr : (0 : ℝ) ≤ r := r.2
  have key := blur_ge hE hs ht hst (m := r + 1) (by linarith) (by positivity) fun u hu => by
    have huI := I_ordConnected.out hs ht hu
    have h4 := h.ell_ge hE huI ht (h12.trans (h2s.trans hu.1)) hu.2 (by
      have := level_mono hE hs huI hu.1; linarith)
    refine le_trans ?_ h4
    calc (r + 1 : ℝ) = (r + 1) * Real.exp 1 * Real.exp (-1) := by
          rw [mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ _ := by gcongr
  refine le_trans ?_ key
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hvs]; nlinarith

/-! ### Conformal coordinates -/

/-- The growth rate is locally Lipschitz in the conformal time. -/
lemma lip_confG {t₁ L : ℝ} (h : RConf.Start0 E d t₁ L) (T : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (RConf.confG E d t₁) (Icc 0 T) := by
  obtain ⟨t, ht, h1, h2⟩ := h.reach _ (le_max_right T 0)
  have hsub : Icc t₁ t ⊆ E.I := I_ordConnected.out h.mem ht
  have hr : LocallyLipschitzOn (Icc t₁ t) (E.rate d) := fun x hx => by
    have hxI := hsub hx
    obtain ⟨K₁, s₁, hs₁, hK₁⟩ := E.lipschitz hxI
    have hv : ∃ K₂, ∃ s₂ ∈ 𝓝 x, LipschitzOnWith K₂ (E.v d) s₂ := by
      refine ((hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (𝕜 := ℝ)
        (f' := fun u => ContinuousLinearMap.toSpanSingleton ℝ (E.a u ^ d)) ?_ ?_)).exists_lipschitzOnWith
      · filter_upwards [isOpen_I.mem_nhds hxI] with u hu using (hasDerivAt_v h.past hu).hasFDerivAt
      · exact (ContinuousLinearMap.toSpanSingletonCLE.continuous.continuousAt).comp
          ((E.lipschitz.continuousOn.continuousAt (isOpen_I.mem_nhds hxI)).pow d)
    obtain ⟨K₂, s₂, hs₂, hK₂⟩ := hv
    have hc : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => p.1 ^ (d + 1) / p.2) (E.a x, E.v d x) :=
      (contDiffAt_fst.pow _).div contDiffAt_snd (v_pos h.past hxI).ne'
    obtain ⟨K₃, s₃, hs₃, hK₃⟩ := hc.exists_lipschitzOnWith
    have hcont : ContinuousAt (fun u => (E.a u, E.v d u)) x :=
      (E.lipschitz.continuousOn.continuousAt (isOpen_I.mem_nhds hxI)).prodMk (hasDerivAt_v h.past hxI).continuousAt
    have hs₁' : s₁ ∈ 𝓝 x := ((isOpen_I (E := E)).nhdsWithin_eq hxI) ▸ hs₁
    refine ⟨K₃ * max K₁ K₂, _, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (Filter.inter_mem hs₁' hs₂) (hcont hs₃)), ?_⟩
    have k₁ : LipschitzOnWith K₁ E.a (s₁ ∩ s₂ ∩ (fun u => (E.a u, E.v d u)) ⁻¹' s₃) := hK₁.mono fun u hu => hu.1.1
    have k₂ : LipschitzOnWith K₂ (E.v d) (s₁ ∩ s₂ ∩ (fun u => (E.a u, E.v d u)) ⁻¹' s₃) := hK₂.mono fun u hu => hu.1.2
    exact hK₃.comp (k₁.prodMk k₂) fun u hu => hu.2
  obtain ⟨K, hK⟩ := hr.exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (E.lipschitz.continuousOn.mono hsub)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA t₁ ⟨le_rfl, h1⟩)
  refine ⟨K * Real.toNNReal A, LipschitzOnWith.of_dist_le_mul fun η hη η' hη' => ?_⟩
  have hb : ∀ η ∈ Icc 0 T, ∃ s ∈ Icc t₁ t, E.eta t₁ s = η := fun η hη => by
    obtain ⟨s, hs, h3, h4⟩ := h.reach η hη.1
    refine ⟨s, ⟨h3, ((eta_strictMonoOn h.mem).le_iff_le hs ht).1 ?_⟩, h4⟩
    simp only [h4, h2]; exact hη.2.trans (le_max_left _ _)
  obtain ⟨s, hs, rfl⟩ := hb η hη
  obtain ⟨s', hs', rfl⟩ := hb η' hη'
  rw [h.confG_eta (hsub hs) hs.1, h.confG_eta (hsub hs') hs'.1]
  refine (hK.dist_le_mul s hs s' hs').trans ?_
  rw [NNReal.coe_mul, mul_assoc, Real.coe_toNNReal _ hA0]
  refine mul_le_mul_of_nonneg_left ?_ K.2
  change dist s s' ≤ A * _
  wlog hss : s ≤ s' generalizing s s'
  · rw [dist_comm, dist_comm (E.eta t₁ s)]; exact this s' hs' hη' s hs hη (le_of_not_ge hss)
  have e1 := eta_add h.mem (hsub hs) (hsub hs')
  have h5 : A⁻¹ * (s' - s) ≤ E.eta s s' := by
    have h6 : ∀ u ∈ Icc s s', A⁻¹ ≤ (E.a u)⁻¹ := fun u hu => by
      have hu' : u ∈ Icc t₁ t := ⟨hs.1.trans hu.1, hu.2.trans hs'.2⟩
      exact inv_anti₀ (a_pos (hsub hu')) ((le_abs_self _).trans (hA u hu'))
    have h7 := intervalIntegral.integral_mono_on hss (intervalIntegrable_const (c := A⁻¹) (μ := volume))
      (intervalIntegrable_inv (hsub hs) (hsub hs')) h6
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h7
    exact h7
  have hA1 : 0 < A := (a_pos h.mem).trans_le ((le_abs_self _).trans (hA t₁ ⟨le_rfl, h1⟩))
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hss), abs_sub_comm, abs_of_nonneg]
  · rw [inv_mul_le_iff₀ hA1] at h5
    rw [show E.eta t₁ s' - E.eta t₁ s = E.eta s s' by linarith]; exact h5
  · have : 0 ≤ E.eta s s' := le_trans (mul_nonneg (inv_pos.2 hA1).le (sub_nonneg.2 hss)) h5
    linarith

/-- The logarithm of the density. -/
lemma log_dens {t₁ L : ℝ} (h : RConf.Start0 E d t₁ L) {t : ℝ} (ht : t ∈ E.I) (h1 : t₁ ≤ t) :
    RConf.confV E d t₁ (E.eta t₁ t) + Real.log (RConf.confG E d t₁ (E.eta t₁ t)) =
      Real.log (E.a t ^ (d + 1)) := by
  rw [← h.confG_mul_exp ht h1, Real.log_mul _ (Real.exp_pos _).ne', Real.log_exp, add_comm]
  rw [h.confG_eta ht h1]; exact (h.rate_pos ht h1).ne'

/-- **The expansion in conformal coordinates.** -/
noncomputable def toMon {t₁ L ξ : ℝ} (h : RConf.Start0 E d t₁ L) (hm : MonoFrom E t₁)
    (hξ : ∀ t ∈ E.I, t₁ ≤ t → E.a t ^ (d + 1) ≤ E.v d t ^ (1 + ξ)) : Mon d ξ where
  toReg := h.toReg
  cont_g := h.continuous_confG
  lip_g := lip_confG h
  mono η η' h0 h1 := by
    obtain ⟨s, hs, hs1, rfl⟩ := h.reach η h0
    obtain ⟨t, ht, ht1, rfl⟩ := h.reach η' (le_trans h0 h1)
    have hst := ((eta_strictMonoOn h.mem).le_iff_le hs ht).1 h1
    change RConf.confV E d t₁ _ + Real.log (RConf.confG E d t₁ _) ≤
      RConf.confV E d t₁ _ + Real.log (RConf.confG E d t₁ _)
    rw [log_dens h hs hs1, log_dens h ht ht1]
    exact Real.log_le_log (pow_pos (a_pos hs) _) (hm.pow_le hs ht hs1 hst)
  g_le η h0 := by
    obtain ⟨t, ht, ht1, rfl⟩ := h.reach η h0
    change RConf.confG E d t₁ _ ≤ Real.exp (ξ * RConf.confV E d t₁ _)
    have hv := h.v_pos ht ht1
    rw [h.confV_eta ht ht1, h.confG_eta ht ht1, rate, div_le_iff₀ hv]
    refine (hξ t ht ht1).trans (le_of_eq ?_)
    rw [Real.rpow_add hv, Real.rpow_one, Real.rpow_def_of_pos hv, mul_comm, mul_comm ξ]

lemma Mon.exists_mono {ξ ξ' : ℝ} (hξ : ξ ≤ ξ') (U : Mon d ξ) : ∃ U' : Mon d ξ', U'.toReg = U.toReg :=
  ⟨{ U with
      g_le := fun η h => (U.g_le η h).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hξ (by
        have h1 : 1 ≤ U.v U.η₁ := U.one_le_v
        have h2 := U.v_strictMono.monotone h
        linarith))) }, rfl⟩

/-- **The criterion**, from the two statements in conformal coordinates. -/
theorem of_mon (hB : ∀ d, 1 ≤ d → ∃ ξ : ℝ, 0 < ξ ∧ MonBirth.{u} d ξ)
    (hN : ∀ d, 1 ≤ d → ∃ ξ : ℝ, 0 < ξ ∧ MonNoBirth.{u} d ξ) : TheoremNoPeaks.{u} := by
  intro d hd
  obtain ⟨ξ₁, p1, hB⟩ := hB d hd
  obtain ⟨ξ₂, p2, hN⟩ := hN d hd
  refine ⟨min ξ₁ ξ₂, lt_min p1 p2, fun E hE hV hM hD Ω _ Pr _ X hX => ?_⟩
  obtain ⟨t₁, ht₁, hmono⟩ := id hM
  have hm : MonoFrom E t₁ := ⟨ht₁, hmono⟩
  have bad : E.blur d = ∞ → (∀ᵐ ω ∂Pr, ¬ ∃ m : Measure (ℕ → X ω), IsOrderInvariant m) →
      ∀ᵐ ω ∂Pr, ((∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ↔ E.blur d < ∞) ∧
        (E.blur d < ∞ → ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ ∧ IsFaithful μ) := fun hb h => by
    filter_upwards [h] with ω hω
    exact ⟨⟨fun h => (hω h).elim, fun h => (h.ne hb).elim⟩, fun h => (h.ne hb).elim⟩
  have good : E.blur d < ∞ → (∀ᵐ ω ∂Pr, ∃ m : Measure (ℕ → X ω), IsOrderInvariant m ∧ IsFaithful m) →
      ∀ᵐ ω ∂Pr, ((∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ↔ E.blur d < ∞) ∧
        (E.blur d < ∞ → ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ ∧ IsFaithful μ) := fun hb h => by
    filter_upwards [h] with ω hω
    exact ⟨⟨fun _ => hb, fun _ => hω.imp fun _ h => h.1⟩, fun _ => hω⟩
  by_cases hH : E.Horizon
  · exact good (hm.blur_lt_top hE hH) (theoremB2 d hd E hE hH hV Ω Pr X hX)
  by_cases hell : E.EllUnbounded d
  · refine bad (hm.blur_eq_top hE hV hell) ?_
    filter_upwards [corollarySlow d hd E hE hM hell Ω Pr X hX] with ω hω using hω.1
  obtain ⟨t₀, ht₀, hD⟩ := hD
  unfold EllUnbounded at hell
  push Not at hell
  obtain ⟨L, t₂, ht₂, hL⟩ := hell
  obtain ⟨t₃, ht₃, h3, hv3⟩ := exists_late hE hV (t₁ := max t₁ (max t₀ t₂)) (by
    rcases max_choice t₁ (max t₀ t₂) with h | h <;> rw [h]
    · exact ht₁
    · rcases max_choice t₀ t₂ with h | h <;> rw [h] <;> assumption) 1
  simp only [max_le_iff] at h3
  obtain ⟨h31, h30, h32⟩ := h3
  have h : RConf.Start0 E d t₃ (max L 1) := ⟨hE, ht₃, fun η hη => RConf.exists_eta hH ht₃ hη, hv3,
    lt_max_of_lt_right one_pos, fun t ht h => (hL t ht (h32.trans h)).trans (le_max_left _ _)⟩
  have hm3 : MonoFrom E t₃ := ⟨ht₃, hmono.mono fun t ht => ⟨ht.1, h31.trans ht.2⟩⟩
  let U := toMon h hm3 (ξ := min ξ₁ ξ₂) fun t ht h1 => hD t ht (h30.trans h1)
  rcases eq_or_ne (E.blur d) ∞ with hb | hb
  · refine bad hb ((RConf.transfer0 h hX).1 ?_)
    obtain ⟨U', hU'⟩ := Mon.exists_mono (min_le_right ξ₁ ξ₂) U
    have ht : U'.tail U'.η₁ = ∞ := by
      rw [hU']; by_contra hc
      exact (h.blur_lt_top_iff.2 (lt_top_iff_ne_top.2 hc)).ne hb
    have := hN U' ht
    rwa [hU'] at this
  · have hb := lt_top_iff_ne_top.2 hb
    refine good hb ((RConf.transfer0 h hX).2 ?_)
    obtain ⟨U', hU'⟩ := Mon.exists_mono (min_le_left ξ₁ ξ₂) U
    have := hB U' (by rw [hU']; exact h.blur_lt_top_iff.1 hb)
    rwa [hU'] at this

end NoPeaks

end UniverseBirth
