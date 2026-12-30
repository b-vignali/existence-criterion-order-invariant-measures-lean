/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthSel
public import UniverseBirth.NoPeaks.NoBirthStart

/-!
# Points in thin cells just below a good level
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Ce

open JMix Sel RDep

variable {d : ℕ} {ξ : ℝ} (U : Mon d ξ)

/-- A level where the size of the cells controls the past. -/
structure Rc (N : ℝ) : Prop where
  h0 : U.v U.η₁ + 1 ≤ N
  el : U.La (U.time N) ≤ 2 * U.el (U.time N)

lemma Rc.of_lev {L E : ℝ} {k₀ n : ℕ} {N : ℝ} (hL : 2 ≤ L) (h : Lev U L E k₀ N n) (h0 : U.v U.η₁ + 1 ≤ N) : Rc U N := by
  refine ⟨h0, ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = U.time N := ⟨_, rfl⟩
  have vt : U.v t = N := by rw [ht, U.v_time]
  rw [← ht]
  have hd := ((U.deriv_La t).const_mul L).fun_add (U.deriv_si t)
  have hg := U.g_pos t
  have h1 : 0 ≤ L * (U.g t * (U.el t - U.La t)) + U.g t * U.La t := by
    by_contra hc
    push Not at hc
    have h2 : ∀ᶠ s in 𝓝[<] t, L * U.La t + U.si t < L * U.La s + U.si s := by
      have h3 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono t (show Iio t ⊆ {t}ᶜ from fun s hs => ne_of_lt hs))
      filter_upwards [h3.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with s h4 h5
      have h5 : s < t := h5
      rw [slope_def_field] at h4
      by_contra h11
      push Not at h11
      exact absurd h4 (not_lt.2 (div_nonneg_of_nonpos (by linarith) (by linarith)))
    have h6 : ∀ᶠ s in 𝓝[<] t, (k₀ : ℝ) ≤ U.v s := by
      refine nhdsWithin_le_nhds ((U.v_continuous.continuousAt.eventually (lt_mem_nhds (a := (k₀ : ℝ)) ?_)).mono fun s hs => hs.le)
      rw [vt]; exact h.N0
    obtain ⟨s, ⟨h7, h8⟩, h9⟩ := ((h2.and h6).and self_mem_nhdsWithin).exists
    have h9 : s < t := h9
    have h10 := h.rc s h8 (by rw [← vt]; exact (U.v_strictMono h9).le)
    rw [← ht, TT] at h10; linarith
  have h2 : 0 ≤ U.g t * (L * (U.el t - U.La t) + U.La t) := by linarith
  have h3 := nonneg_of_mul_nonneg_right h2 hg
  have h4 := U.el_pos t
  have h5 : (L - 1) * U.La t ≤ L * U.el t := by linarith
  have h6 : L * U.el t ≤ (L - 1) * (2 * U.el t) := by nlinarith
  exact le_of_mul_le_mul_left (h5.trans h6) (by linarith)

/-- The side of the small cells. -/
noncomputable def hN (N : ℝ) : ℝ := (12 * ((d : ℝ) + 1) * U.g (U.time N))⁻¹

/-- The points of a thin cell. -/
def Bq (N : ℝ) (q : Fin d → ℤ) : Set (Mink d) :=
  {z | U.time N - 2 * ((d : ℝ) + 1) * hN U N - hN U N / 2 < z.t ∧ z.t ≤ U.time N - 2 * ((d : ℝ) + 1) * hN U N ∧ z.x ∈ RDep.cell (hN U N) (fun i => 2 * q i)}

variable {U} {N : ℝ}

lemma hN_pos : 0 < hN U N := by
  have := U.g_pos (U.time N)
  unfold hN; positivity

/-- Just below the level. -/
lemma Rc.band (h : Rc U N) {s : ℝ} (h1 : U.time N - 3 * ((d : ℝ) + 1) * hN U N ≤ s) (h2 : s ≤ U.time N) :
    U.η₁ ≤ s ∧ N - 1 ≤ U.v s ∧ U.g (U.time N) / 5 ≤ U.g s := by
  obtain ⟨t, ht⟩ : ∃ t, t = U.time N := ⟨_, rfl⟩
  have vt : U.v t = N := by rw [ht, U.v_time]
  have h2' := h.el
  have hh := h.h0
  have hG := U.g_pos (U.time N)
  have eh : 3 * ((d : ℝ) + 1) * hN U N * U.g (U.time N) = 1 / 4 := by unfold hN; field_simp; norm_num
  rw [← ht] at h1 h2 h2' eh hG ⊢
  have he := Real.exp_one_lt_d9
  have ea : ∀ r, U.v r = N - 1 → r ≤ t → r < s := fun r hr hrt => by
    have hη : U.η₁ ≤ r := U.v_strictMono.le_iff_le.1 (by linarith)
    have h3 := (convex_Icc r t).image_sub_le_mul_sub_of_deriv_le (f := U.v) (C := Real.exp 1 * U.g t)
      U.v_continuous.continuousOn (fun x _ => (U.deriv_v x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(U.deriv_v x).deriv]
        have hx' := interior_subset hx
        have h4 := U.mono x t (hη.trans hx'.1) hx'.2
        have h5 := U.v_strictMono.monotone hx'.1
        rw [← Real.exp_log (U.g_pos x), ← Real.exp_log hG, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)) _ (left_mem_Icc.2 hrt) _ (right_mem_Icc.2 hrt) hrt
    rw [vt, hr] at h3
    by_contra hc
    push Not at hc
    have h4 : t - r ≤ 3 * ((d : ℝ) + 1) * hN U N := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ Real.exp 1 * U.g t by positivity)
    have e : Real.exp 1 * U.g t * (3 * ((d : ℝ) + 1) * hN U N) = Real.exp 1 * (3 * ((d : ℝ) + 1) * hN U N * U.g t) := by ring
    rw [e, eh] at h5; linarith
  have h3 : U.time (N - 1) < s := ea _ (U.v_time _) (U.v_strictMono.le_iff_le.1 (by rw [U.v_time]; linarith))
  have h4 : N - 1 ≤ U.v s := by have := U.v_strictMono h3; rw [U.v_time] at this; exact this.le
  have h5 : U.η₁ ≤ s := U.v_strictMono.le_iff_le.1 (by linarith)
  refine ⟨h5, h4, ?_⟩
  have h6 := U.el_le_La h5
  have h7 : U.La s ≤ Real.exp 1 * U.La t := (La_dn h2).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (U.La_pos (h5.trans h2)).le)
  have h8 : U.el s ≤ 25 * U.el t := by
    have h9 := U.el_pos t
    have h10 := mul_le_mul_of_nonneg_left h2' (Real.exp_pos 1).le
    nlinarith
  have h9 : (U.g s)⁻¹ ≤ 5 * (U.g t)⁻¹ := by
    refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity) ?_
    rw [mul_pow]; norm_num; simpa [Mon.el] using h8
  have hgs := U.g_pos s
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hgs hG] at h9
  linarith

/-- The mean number of points of a thin cell. -/
lemma Rc.mean (h : Rc U N) (q : Fin d → ℤ) : ∃ μ : ℝ, U.μ (Bq U N q) = ENNReal.ofReal μ ∧ MeasurableSet (Bq U N q) ∧
    (400 * ((d : ℝ) + 1))⁻¹ * (Real.exp N * hN U N ^ d) ≤ μ := by
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = U.time N - 2 * ((d : ℝ) + 1) * hN U N - hN U N / 2 := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = U.time N - 2 * ((d : ℝ) + 1) * hN U N := ⟨_, rfl⟩
  have hp := hN_pos (U := U) (N := N)
  have hD : (1 : ℝ) ≤ (d : ℝ) + 1 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
                                        linarith
  have hDh := mul_le_mul_of_nonneg_right hD hp.le
  obtain ⟨b1, b2, -⟩ := h.band (s := t1) (by rw [ht1]; linarith) (by rw [ht1]; linarith)
  have h12 : t1 ≤ t2 := by rw [ht1, ht2]; linarith
  have hC := RDep.measurableSet_cell hp fun i => 2 * q i
  have e1 : Bq U N q = RDep.column t2 (hN U N) (fun i => 2 * q i) \ RDep.column t1 (hN U N) (fun i => 2 * q i) := by
    ext z
    simp only [Bq, RDep.column, Set.mem_diff, mem_setOf_eq]
    rw [← ht1, ← ht2]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h3⟩, fun h4 => absurd h4.1 (not_le.2 h1)⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨not_le.1 fun h5 => h4 ⟨h5, h3⟩, h2, h3⟩
  have v1 := U.vol t1 b1 _ hC
  have v2 := U.vol t2 (b1.trans h12) _ hC
  rw [RDep.volume_cell hp, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at v1 v2
  refine ⟨Real.exp (U.v t2) * hN U N ^ d - Real.exp (U.v t1) * hN U N ^ d, ?_, ?_, ?_⟩
  · rw [e1, measure_sdiff (show RDep.column t1 (hN U N) (fun i => 2 * q i) ⊆ RDep.column t2 (hN U N) (fun i => 2 * q i) from fun z hz => ⟨hz.1.trans h12, hz.2⟩) (RDep.measurableSet_column _ hp _).nullMeasurableSet
      (by change U.μ {z | z.t ≤ t1 ∧ z.x ∈ _} ≠ ∞; rw [v1]; exact ENNReal.ofReal_ne_top)]
    change U.μ {z | z.t ≤ t2 ∧ z.x ∈ _} - U.μ {z | z.t ≤ t1 ∧ z.x ∈ _} = _
    rw [v1, v2, ENNReal.ofReal_sub _ (by positivity)]
  · rw [e1]; exact (RDep.measurableSet_column _ hp _).diff (RDep.measurableSet_column _ hp _)
  · have hG := U.g_pos (U.time N)
    have h3 := (convex_Icc t1 t2).mul_sub_le_image_sub_of_le_deriv (f := U.v) (C := U.g (U.time N) / 5)
      U.v_continuous.continuousOn (fun x _ => (U.deriv_v x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(U.deriv_v x).deriv]
        have hx' := interior_subset hx
        exact (h.band (s := x) (by have := hx'.1; rw [ht1] at this; linarith) (by have := hx'.2; rw [ht2] at this; nlinarith)).2.2)
      _ (left_mem_Icc.2 h12) _ (right_mem_Icc.2 h12) h12
    have e2 : U.g (U.time N) / 5 * (t2 - t1) = (120 * ((d : ℝ) + 1))⁻¹ := by
      rw [ht1, ht2, show U.time N - 2 * ((d : ℝ) + 1) * hN U N - (U.time N - 2 * ((d : ℝ) + 1) * hN U N - hN U N / 2) = hN U N / 2 by ring]
      unfold hN; field_simp; norm_num
    rw [e2] at h3
    have h4 : Real.exp N * (400 * ((d : ℝ) + 1))⁻¹ ≤ Real.exp (U.v t2) - Real.exp (U.v t1) := by
      have h5 : Real.exp (U.v t1) * (U.v t2 - U.v t1) ≤ Real.exp (U.v t2) - Real.exp (U.v t1) := by
        have h6 := Real.add_one_le_exp (U.v t2 - U.v t1)
        have h7 : Real.exp (U.v t2) = Real.exp (U.v t1) * Real.exp (U.v t2 - U.v t1) := by rw [← Real.exp_add]; congr 1; ring
        rw [h7]; nlinarith [Real.exp_pos (U.v t1)]
      refine le_trans ?_ h5
      have h8 : Real.exp N ≤ 3 * Real.exp (U.v t1) := by
        calc Real.exp N ≤ Real.exp (1 + U.v t1) := Real.exp_le_exp.2 (by linarith)
          _ = Real.exp 1 * Real.exp (U.v t1) := Real.exp_add _ _
          _ ≤ _ := by gcongr; linarith [Real.exp_one_lt_d9]
      have e3 : (120 * ((d : ℝ) + 1))⁻¹ = 10 / 3 * (400 * ((d : ℝ) + 1))⁻¹ := by field_simp; norm_num
      rw [e3] at h3
      calc _ ≤ 3 * Real.exp (U.v t1) * (400 * ((d : ℝ) + 1))⁻¹ := by gcongr
        _ ≤ Real.exp (U.v t1) * (10 / 3 * (400 * ((d : ℝ) + 1))⁻¹) := by
          have : 0 < Real.exp (U.v t1) * (400 * ((d : ℝ) + 1))⁻¹ := by positivity
          linarith
        _ ≤ _ := by gcongr
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ hN U N ^ d by positivity)
    linarith

/-- The radius, in cells. -/
noncomputable def rN (U : Mon d ξ) (N : ℝ) : ℕ := ⌈(2 * (N + 2)) ^ 4 / hN U N⌉₊

/-- **All the thin cells contain many points.** -/
theorem ae_cells (U : Mon d ξ) (hξ : 8 * ((d : ℝ) + 1) * ξ ≤ 1) {N : ℕ → ℝ} (hN' : ∀ j : ℕ, (j : ℝ) ≤ N j) (hR : ∀ᶠ j in atTop, Rc U (N j))
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)}
    (hX : IsPoissonProcess U.μ Pr X) : ∀ᵐ ω ∂Pr, ∀ᶠ j : ℕ in atTop, ∀ q ∈ RDep.cells d (rN U (N j)), ∀ n : ℕ,
      (X ω ∩ Bq U (N j) q).encard ≤ n → (800 * ((d : ℝ) + 1))⁻¹ * (Real.exp (N j) * hN U (N j) ^ d) < n := by
  have hs : Summable fun k : ℕ => Real.exp (-(k : ℝ)) := Real.summable_exp_neg_nat
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hN' tendsto_natCast_atTop_atTop
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have key : ∀ᵐ ω ∂Pr, ∀ᶠ j : ℕ in atTop, ω ∉ {ω | ∃ q ∈ RDep.cells d (rN U (N j)),
      (X ω ∩ Bq U (N j) q).encard ≤ ⌊(800 * ((d : ℝ) + 1))⁻¹ * (Real.exp (N j) * hN U (N j) ^ d)⌋₊} := by
    refine ae_eventually_not hs ?_
    have h1 := (isLittleO_pow_exp_pos_mul_atTop 1 (show (0 : ℝ) < 1 / 2 by norm_num)).def
      (show (0 : ℝ) < ((6400 * ((d : ℝ) + 1)) * 2)⁻¹ by positivity)
    have h5 : ∀ᶠ x : ℝ in atTop, 12 * ((d : ℝ) + 1) ≤ Real.exp (1 / (8 * ((d : ℝ) + 1)) * x) :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))).eventually_ge_atTop _
    filter_upwards [hNt.eventually h1, hNt.eventually (NStart.eventually_card (d := d)), hR, hNt.eventually h5, hNt.eventually (eventually_ge_atTop (1 : ℝ))] with j h1 h3 h4 h5 h6
    have hj := hN' j
    generalize N j = N at *
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, pow_one] at h1
    have hk0 := hN_pos (U := U) (N := N)
    have hh : Real.exp (-(1 / (4 * ((d : ℝ) + 1)) * N)) ≤ hN U N := by
      have hG := U.g_pos (U.time N)
      have g1 := U.g_le (U.time N) (U.v_strictMono.le_iff_le.1 (by rw [U.v_time]; linarith [h4.h0]))
      rw [U.v_time] at g1
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      have g2 : ξ * N ≤ 1 / (8 * ((d : ℝ) + 1)) * N := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        rw [le_div_iff₀ (by positivity)]; linarith
      calc 12 * ((d : ℝ) + 1) * U.g (U.time N) ≤ Real.exp (1 / (8 * ((d : ℝ) + 1)) * N) * Real.exp (1 / (8 * ((d : ℝ) + 1)) * N) := by
            exact mul_le_mul h5 (g1.trans (Real.exp_le_exp.2 g2)) hG.le (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; field_simp; try norm_num
    have h3' := h3 (hN U N) hk0 hh
    obtain ⟨M, hM⟩ : ∃ M, M = Real.exp N * hN U N ^ d := ⟨_, rfl⟩
    have hM1 : Real.exp (1 / 2 * N) ≤ M := by
      rw [hM]
      calc Real.exp (1 / 2 * N) ≤ Real.exp N * Real.exp (-(1 / (4 * ((d : ℝ) + 1)) * N)) ^ d := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have : (d : ℝ) * (1 / (4 * ((d : ℝ) + 1)) * N) ≤ 1 / 4 * N := by
              rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by linarith)
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
        _ ≤ _ := by gcongr
    rw [← hM]
    have hM0 : 0 < M := (Real.exp_pos _).trans_le hM1
    have h7 : 2 * N ≤ (6400 * ((d : ℝ) + 1))⁻¹ * M := by
      have e : (6400 * ((d : ℝ) + 1) * 2)⁻¹ = (6400 * ((d : ℝ) + 1))⁻¹ / 2 := by rw [mul_inv]; ring
      rw [e] at h1
      have := mul_le_mul_of_nonneg_left hM1 (show 0 ≤ (6400 * ((d : ℝ) + 1))⁻¹ by positivity)
      linarith
    have h5 : {ω | ∃ q ∈ RDep.cells d (rN U N), (X ω ∩ Bq U N q).encard ≤ ⌊(800 * ((d : ℝ) + 1))⁻¹ * M⌋₊} ⊆
        ⋃ q ∈ RDep.cells d (rN U N), {ω | (X ω ∩ Bq U N q).encard ≤ ⌊(800 * ((d : ℝ) + 1))⁻¹ * M⌋₊} := by
      rintro ω ⟨q, hq, h⟩
      exact mem_iUnion₂.2 ⟨q, hq, h⟩
    have h6 : ∀ q ∈ RDep.cells d (rN U N), Pr {ω | (X ω ∩ Bq U N q).encard ≤ ⌊(800 * ((d : ℝ) + 1))⁻¹ * M⌋₊} ≤ ENNReal.ofReal (Real.exp (-(2 * N))) := by
      intro q _
      obtain ⟨μ, m1, m2, m3⟩ := h4.mean q
      rw [← hM] at m3
      have hμ : 0 < μ := lt_of_lt_of_le (by positivity) m3
      have h8 : (U.μ (Bq U N q)).toReal = μ := by rw [m1, ENNReal.toReal_ofReal hμ.le]
      have e4 : (400 * ((d : ℝ) + 1))⁻¹ = 2 * (800 * ((d : ℝ) + 1))⁻¹ := by field_simp; norm_num
      have e5 : (400 * ((d : ℝ) + 1))⁻¹ = 16 * (6400 * ((d : ℝ) + 1))⁻¹ := by field_simp; norm_num
      refine (prob_few hX m2 (m1 ▸ ENNReal.ofReal_lt_top) ?_).trans ?_
      · rw [h8]
        have := Nat.floor_le (show 0 ≤ (800 * ((d : ℝ) + 1))⁻¹ * M by positivity)
        rw [e4] at m3; linarith
      · rw [h8]
        rw [e5] at m3
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
    refine (measure_mono h5).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h6).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h3' (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  filter_upwards [key] with ω hω
  filter_upwards [hω] with k hk j hj n hn
  have h1 : ⌊(800 * ((d : ℝ) + 1))⁻¹ * (Real.exp (N k) * hN U (N k) ^ d)⌋₊ < n := by
    by_contra hc
    exact hk ⟨j, hj, hn.trans (by exact_mod_cast not_lt.1 hc)⟩
  have := hN_pos (U := U) (N := N k)
  exact (Nat.floor_lt (by positivity)).1 h1

end UniverseBirth.Ce
