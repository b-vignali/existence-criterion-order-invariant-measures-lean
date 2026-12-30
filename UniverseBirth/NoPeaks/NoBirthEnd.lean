/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthTop

/-!
# The criterion, without peaks of the density: the end of the proof
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Ce

open Sel Fu NStart NDesc Near

universe u

variable {d : ℕ} {ξ : ℝ}

set_option maxHeartbeats 2000000 in
/-- **Low sets**, when `ℓ` tends to zero. -/
theorem lowTop (d : ℕ) (hd : 1 ≤ d) : ∃ ξ : ℝ, 0 < ξ ∧ ∀ U : Mon d ξ, U.tail U.η₁ = ∞ →
    (∀ G, ∀ᶠ η in atTop, G ≤ U.g η) → LowAt.{u} U.toReg := by
  obtain ⟨κ₁, hκ₁, hstep1⟩ := UniverseBirth.barStep.{u} d
  obtain ⟨κ₂, hκ₂, hstep2⟩ := UniverseBirth.barStepTop.{u} d
  obtain ⟨a, hnet⟩ := JNet.finiteNet d 1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (min κ₁ κ₂) (min (1 / 2) (1 / (256 * ((a : ℝ) + 1)))) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκa1 : κ ≤ κ₁ := hκ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hκa2 : κ ≤ κ₂ := hκ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hκ1 : κ ≤ 1 / 2 := hκ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hκa : 256 * ((a : ℝ) + 1) * κ ≤ 1 := by
    have : κ ≤ 1 / (256 * ((a : ℝ) + 1)) := hκ ▸ (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  obtain ⟨ξ, hξe⟩ : ∃ ξ, ξ = κ / (2000 * ((d : ℝ) + 1)) := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := by rw [hξe]; positivity
  have hξκ : 2000 * (((d : ℝ) + 1) * ξ) = κ := by rw [hξe]; field_simp
  have hdξ : ξ ≤ (d : ℝ) * ξ := le_mul_of_one_le_left hξ0.le hd1
  have hξ1 : 2000 * ξ ≤ κ := by linarith
  refine ⟨ξ, hξ0, fun U htail hg Ω _ Pr _ X hX => ?_⟩
  obtain ⟨K₀, C₀, Cg, Cp, hc⟩ := exists_cst d
  have hC₀ : 1 ≤ C₀ := hc.K1.trans hc.KC
  obtain ⟨A₀, hA₀, hlev⟩ := exists_lev
  obtain ⟨L, hL0, hLd, c1, c2⟩ := exists_L d (C₀ := C₀) hA₀
  obtain ⟨E, hE⟩ : ∃ E, E = A₀ * L := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  rw [← hE] at c1
  obtain ⟨k₁, hk₁⟩ := la_small hg
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (max (max 1 (U.v U.η₁)) (max k₁ (2 * (40 * (10 ^ 38 * C₀ ^ 2)))))
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ : ((1 : ℝ) ≤ k₀ ∧ U.v U.η₁ ≤ k₀) ∧ k₁ ≤ k₀ ∧ 2 * (40 * (10 ^ 38 * C₀ ^ 2)) ≤ (k₀ : ℝ) := by simpa only [max_le_iff] using hk₀
  have c3 : 40 * (1 / (k₀ : ℝ)) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2 := by
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  -- the levels
  have hlev' := fun j : ℕ => hlev L (by linarith) (U := U) htail k₀ k2 (max j (U.v U.η₁ + 1))
  choose N hN n hNn using hlev'
  have hNj : ∀ j : ℕ, (j : ℝ) ≤ N j := fun j => (le_max_left _ _).trans (hN j)
  have hNη : ∀ j : ℕ, U.v U.η₁ + 1 ≤ N j := fun j => (le_max_right _ _).trans (hN j)
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hNj tendsto_natCast_atTop_atTop
  have hCtx : ∀ j, Ctx U L E k₀ (N j) (n j) := fun j => ⟨hE ▸ hNn j, by exact_mod_cast k1, k2, fun t ht => hk₁ t (k3.trans ht), hL0⟩
  have hRc : ∀ j, Rc U (N j) := fun j => Rc.of_lev U (L := L) (by linarith) (hNn j) (hNη j)
  -- the parameters of an integer level
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = La' C₀ E := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact Real.one_le_exp (by positivity)
  let δ : ℕ → ℝ := fun i => (2 * Λ)⁻¹ * (((i : ℝ) + 1) ^ (d + 4))⁻¹
  have hδ0 : ∀ i, 0 < δ i := fun i => by positivity
  have hδ1 : ∀ i, 2 * Λ * δ i = (((i : ℝ) + 1) ^ (d + 4))⁻¹ := fun i => by simp only [δ]; field_simp
  let A : ℕ → ℝ := fun i => 2 / δ i
  have hA0 : ∀ i, 0 ≤ A i := fun i => by have := hδ0 i; positivity
  have hA : ∀ i, 2 ≤ Real.exp (A i) * δ i := fun i => by
    have h1 := hδ0 i
    have h2 : 2 / δ i ≤ Real.exp (A i) := by linarith [Real.add_one_le_exp (A i)]
    rwa [div_le_iff₀ h1] at h2
  let K : ℕ → ℝ := fun i => 8 * Real.exp ((i + 1) / 4)
  have hK8 : ∀ i, 8 ≤ K i := fun i => by
    have := Real.one_le_exp (show 0 ≤ ((i : ℝ) + 1) / 4 by positivity)
    simp only [K]; linarith
  have hMb0 : ∀ i, 0 < Mb d L (K i) := fun i => by have := hK8 i; unfold Mb; positivity
  have hIex := fun i j : ℕ => exists_I d (ww U L E (N j) (n j)) (ss U L (N j)) (n j)
    (fun ν => ((ww_ge hE0 (hCtx j) ν).1.trans_le (ww_ge hE0 (hCtx j) ν).2).le) (fun ν hν => ss_pos (hCtx j) hν) (ε := δ i / Mb d L (K i)) (div_pos (hδ0 i) (hMb0 i))
  choose I hI3 hI0 hI1 using hIex
  have hI2 : ∀ i j, Mb d L (K i) * Jt.fl d (ww U L E (N j) (n j)) (ss U L (N j)) (n j) (I i j) ≤ δ i := fun i j => by
    have := hI1 i j
    rwa [le_div_iff₀ (hMb0 i), mul_comm] at this
  -- the almost sure events
  have hs1 := hstep1 κ hκ0 hκa1 ξ hξ0 (by linarith) U 0 le_rfl
  have hs2 := hstep2 κ hκ0 hκa2 ξ hξ0 (by linarith) U 0 le_rfl
  have ev1 := desc hc U hκ0 hκ1 hξ0 hξ1 hκa hnet hs1 (L := L) (E := E) (d + 5) k₀ hX
  have hsml : 2 * ξ ≤ 1 / (10 * ((d : ℝ) + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have ev2 := ae_mn U (h := fun k => Real.exp (-(2 * ξ * k))) (fun k => Real.exp_pos _)
    (Eventually.of_forall fun k => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hsml (Nat.cast_nonneg k)))) hX
  have ev3 := ae_cells U (by linarith) hNj (Eventually.of_forall hRc) hX
  have ev4 := ae_all_iff.2 fun i : ℕ => ae_pat hc U hκ0 hκ1 hξ0 hξ1 (by linarith) hs2 hLd hE0 c1 c2 k₀ c3 (hδ0 i) (hA0 i) (hA i) (K := K i) hNj (n := n) (I := I i)
    (Eventually.of_forall hCtx) (Eventually.of_forall hRc) (hI3 i) (Eventually.of_forall fun j => ⟨hI0 i j, hI2 i j⟩) hX
  have hms : ∀ᶠ k : ℕ in atTop, Real.exp (9 / 10 * k) ≤ Real.exp k * Real.exp (-(2 * ξ * k)) ^ d ∧
      U.v U.η₁ ≤ k ∧ √d ≤ Real.exp (ξ * k - ξ) := by
    have h1 : Tendsto (fun k : ℕ => Real.exp (ξ * k - ξ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hξ0))
    filter_upwards [h1.eventually_ge_atTop (√d), tendsto_natCast_atTop_atTop.eventually_ge_atTop (U.v U.η₁)] with k h1 h2
    exact ⟨mass_ge (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hsml (Nat.cast_nonneg k)))), h2, h1⟩
  filter_upwards [ev1, ev2, ev3, ev4, ae_cone_finite (U := U.toReg) hX] with ω hω1 hω2 hω3 hω4 hω5
  obtain ⟨kf, hkf⟩ := eventually_atTop.1 (hω2.and hms)
  obtain ⟨v₀, hv₀⟩ := eventually_atTop.1 (hω1.and ((ev_lev U.toReg 0).and ((eventually_ge_atTop (300 : ℝ)).and ((eventually_ge_atTop (kf : ℝ)).and
    ((eventually_ge_atTop (2 * ((k₀ : ℝ) + 1))).and ((eventually_ge_atTop (200 / κ)).and (eventually_ge_atTop (4 * Λ * 2 ^ (d + 4)))))))))
  refine ⟨max v₀ 1, le_max_right _ _, fun v hv => ?_⟩
  obtain ⟨hdesc, ⟨q1, q2, q3, -⟩, hv300, hvkf, hvk₀, hvκ, hvΛ⟩ := hv₀ v ((le_max_left _ _).trans hv)
  have hv0 : 0 < v := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl9 := Real.log_two_lt_d9
  obtain ⟨i, hi⟩ : ∃ i, i = ⌊v⌋₊ := ⟨_, rfl⟩
  have hi1 : v ≤ i + 1 := by rw [hi]; exact (Nat.lt_floor_add_one v).le
  have hi2 : (i : ℝ) + 1 ≤ 2 * v := by have := Nat.floor_le hv0.le; rw [← hi] at this; linarith
  have hδi := hδ0 i
  have hδv : 2 * (v ^ (d + 5))⁻¹ ≤ δ i := by
    have h1 : ((2 * v) ^ (d + 4))⁻¹ ≤ (((i : ℝ) + 1) ^ (d + 4))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hi2 _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [← div_eq_mul_inv, ← mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_pow]
    have h2 : 4 * Λ * 2 ^ (d + 4) * v ^ (d + 4) ≤ v * v ^ (d + 4) := by gcongr
    have e : v ^ (d + 5) = v * v ^ (d + 4) := by ring
    rw [e]; linarith
  have hδ4 : 4 * Λ * δ i ≤ 2 * (v ^ (d + 4))⁻¹ := by
    have h1 : (((i : ℝ) + 1) ^ (d + 4))⁻¹ ≤ (v ^ (d + 4))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hv0.le hi1 _)
    have := hδ1 i
    linarith
  have hvp : (v ^ (d + 4))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; refine inv_anti₀ two_pos ?_
    calc (2 : ℝ) ≤ v ^ 1 := by linarith
      _ ≤ v ^ (d + 4) := pow_le_pow_right₀ (by linarith) (by omega)
  have hδ5 : 4 * Λ * δ i ≤ 1 := by linarith
  have hδ6 : δ i ≤ 1 := by
    have : 1 * δ i ≤ 4 * Λ * δ i := by gcongr; linarith
    linarith
  -- the level where the masses are felt
  obtain ⟨W₀, hW1, hW2⟩ : ∃ W₀, 2 * v ≤ W₀ ∧ (4 * Mb d L (K i) * 3 ^ ((d : ℝ) / 2) + 1) * (2 * Λ) ≤ Real.exp (κ * W₀ / 2000) := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (κ / 2000 * x)) atTop atTop := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
    obtain ⟨x, h2, h3⟩ := ((eventually_ge_atTop (2 * v)).and (h1.eventually_ge_atTop ((4 * Mb d L (K i) * 3 ^ ((d : ℝ) / 2) + 1) * (2 * Λ)))).exists
    exact ⟨x, h2, h3.trans_eq (by congr 1; ring)⟩
  have hlo : ∀ᶠ j in atTop, ∀ t, (k₀ : ℝ) ≤ U.v t → U.v t ≤ W₀ → 4 * Mb d L (K i) * TT U (KN U L (N j)) t ^ (-(d : ℝ) / 2) ≤ δ i := by
    have h1 : Tendsto (fun x : ℝ => 4 * Mb d L (K i) * x ^ (-((d : ℝ) / 2))) atTop (𝓝 (4 * Mb d L (K i) * 0)) :=
      (tendsto_rpow_neg_atTop (by positivity)).const_mul _
    rw [mul_zero] at h1
    obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hδi))
    have h2 := ((Mon.tendsto_si htail).comp (time_tendsto U.toReg)).comp hNt
    filter_upwards [h2.eventually_ge_atTop (x₀ + U.si (U.time W₀))] with j hj t t1 t2
    have t3 := (hCtx j).after t1
    have h3 := Mon.si_mono t3 (U.le_time_iff.2 t2)
    have h4 := U.La_pos (U.le_time_iff.2 (show U.v U.η₁ ≤ N j by linarith [hNη j]))
    have h5 : x₀ ≤ TT U (KN U L (N j)) t := by
      have : 0 ≤ L * U.La (U.time (N j)) := by positivity
      change x₀ + _ ≤ U.si (U.time (N j)) at hj
      rw [TT, KN]; linarith
    have := (hx₀ _ h5).le
    rwa [← neg_div] at this
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := (hω3.and ((hω4 i).and (hlo.and ((hNt.eventually (lg_ev U hκ0 hκ1 hξ0 (by linarith) (A i) (K i) hδi)).and
    (hNt.eventually_ge_atTop (2 * (v + 10))))))).exists
  have hCj := hCtx j; have hRj := hRc j; have hIj := hI3 i j
  have hfj : 0 ≤ Jt.fl d (ww U L E (N j) (n j)) (ss U L (N j)) (n j) (I i j) ∧ Mb d L (K i) * Jt.fl d (ww U L E (N j) (n j)) (ss U L (N j)) (n j) (I i j) ≤ δ i := ⟨hI0 i j, hI2 i j⟩
  generalize hNe : N j = M at *
  generalize n j = nj at *
  generalize I i j = Ij at *
  have hcf := fun g (hg : Pat U M (K i) (Nat.log 2 (nn (A i) M)) g) => cf_mk (P := d + 5) hC₀ hκ0 (by linarith) hCj hRj hE0 c1 c2 c3 hδi hδv hIj hfj
    (by rw [← hΛ]; exact hδ5) (by linarith) hj3 (by rw [← hΛ]; exact hW2) hg
  have b0 := hj4.b0; have b3 := hj4.b3
  have hκM : 0 < κ * M := by positivity
  have hκM2 : κ * M ≤ 1 / 2 * M := by gcongr
  have hAi := hA0 i
  obtain ⟨-, n2, n3⟩ := nn_bd (N := M) hAi (by linarith)
  -- the first scale
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈(M + A i - κ * M / 2 + 4 - v) / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = v + m * Real.log 2 := ⟨_, rfl⟩
  have hJ1 : M + A i - κ * M / 2 + 4 ≤ J := by
    have h1 := Nat.le_ceil ((M + A i - κ * M / 2 + 4 - v) / Real.log 2)
    rw [← hm, div_le_iff₀ hl] at h1; linarith
  have hJ2 : J ≤ M + A i - κ * M / 2 + 5 := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (M + A i - κ * M / 2 + 4 - v) / Real.log 2 from div_nonneg (by linarith) hl.le)).le
    rw [← hm, ← sub_le_iff_le_add, le_div_iff₀ hl] at h1; linarith
  have hvJ : v ≤ J := by linarith
  have hJ8 : 8 ≤ J := by linarith
  refine ⟨nn (A i) M, n3, fun D hD hDc B => ?_⟩
  have hfin : (X ω ∩ (U.cone M (κ * M) (BirthM.ro M) ∩ {z | U.v z.t ≤ M})).Finite := by
    obtain ⟨r, hr⟩ := exists_nat_ge (max (U.time M) (BirthM.ro M - U.start M (κ * M) + 2 * U.time M))
    refine (hω5 r).subset (inter_subset_inter_right _ fun z hz => ?_)
    have h1 : z.t ≤ U.time M := U.le_time_iff.2 hz.2
    have h2 := hz.1.2
    have h3 := (le_max_left _ _).trans hr
    have h4 := (le_max_right _ _).trans hr
    exact ⟨by linarith, by linarith⟩
  obtain ⟨A₁, g1, g2, g3, g4, g, hg, g5⟩ := big hj4 hκ0 hκ1 hAi (hK8 i) hδi (F := fun g => Fq U C₀ K₀ L E M k₀ nj Ij (δ i) (Qg U M g) (mg U L M g))
    (fun g hg p => f_ge hc (hcf g hg) hδ6 p) hfin hj1 hj2 hJ1 hJ2 hD hDc B
  have hC := hcf g hg
  obtain ⟨f, hf⟩ : ∃ f, f = Fq U C₀ K₀ L E M k₀ nj Ij (δ i) (Qg U M g) (mg U L M g) := ⟨_, rfl⟩
  have hf0 : ∀ p, 0 < f p := fun p => by rw [hf]; linarith [f_ge hc hC hδ6 p]
  have hdesc' := hdesc hC
  rw [← hf] at hdesc'
  have hup := fun {y : ℝ} (hy : v ≤ y) (q : Mink d) => hC.hup hc hκ0 hκ1 (by linarith) (by linarith) (by linarith) hy (by
    rw [div_le_iff₀ hκ0] at hvκ
    have y0 : 0 < y := by linarith
    have : κ * v * 1 ≤ κ * y * y := mul_le_mul (by gcongr) (by linarith) zero_le_one (by positivity)
    linarith) q
  rw [← hf] at hup
  have eJ1 : 1 ≤ Real.exp J := Real.one_le_exp (by linarith)
  have fl1 : (⌊Real.exp J⌋₊ : ℝ) ≤ Real.exp J := Nat.floor_le (Real.exp_pos _).le
  have fl2 : Real.exp J < ⌊Real.exp J⌋₊ + 1 := Nat.lt_floor_add_one _
  have hfar : U.Far J A₁ := NStart.far hξ0 (fun k hk => (hkf k hk).1) (fun k hk => (hkf k hk).2) hJ8 (hvkf.trans hvJ) g2 (by rw [g3]; linarith)
  obtain ⟨A', hA'D, hA', hmass⟩ := steps' (U := U.toReg) (f := f) hv300 m (D := A₁) (by
      rw [← hJ]
      refine ⟨g2, hfar, fun z hz hzx _ => ?_, ?_⟩
      · refine (g5 z hz hzx).trans ?_
        have := hf0 z
        rw [← hf]
        gcongr
        have : 0 ≤ 1 / J := by have : 0 < J := by linarith
                               positivity
        linarith
      · rw [g3, abs_le]
        have := Real.one_le_exp (show 0 ≤ 7 / 8 * J by linarith)
        constructor <;> linarith)
    (fun y y1 y2 D' hD' => by
      rw [← hJ] at y2
      refine hdesc' y y1 ?_ D' hD'.under hD'.far
      have h1 : y + 1 ≤ M - 7 / 16 * (κ * M) := by linarith
      have h2 : κ / 100 * (y + 1) ≤ κ / 100 * M := by gcongr; linarith
      linarith)
    (fun y y1 y2 z hz => by
      have h1 := hup y1 z hz
      have h2 : κ * y ≤ 1 / 2 * y := by gcongr; linarith
      have h3 : (2 : ℝ) ≤ (y - Real.log 2) ^ (1 / 3 : ℝ) := by
        calc (2 : ℝ) = (2 ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ _ := Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
      have h4 : (y - Real.log 2) ^ (4 / 3 : ℝ) = (y - Real.log 2) * (y - Real.log 2) ^ (1 / 3 : ℝ) := by
        rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ y - Real.log 2 by linarith)
      rw [h4]; linarith) B
  have n2' := (LowB.exp_num hv300).2
  have hcd := (abs_le.1 hA'.card).1
  refine ⟨A', hA'D.trans g1, hA'.lower, by linarith [Real.exp_pos v], ?_, hA'.far, fun z hz hzx => ?_⟩
  · have h3 : 12 ≤ Real.exp (v / 4) := by linarith [Real.add_one_le_exp (v / 4)]
    have e0 := Real.exp_pos (-(v / 4))
    have e1 : 3 * Real.exp (-(v / 2)) ≤ 1 / 4 * Real.exp (-(v / 4)) := by
      have e : Real.exp (-(v / 4)) = Real.exp (-(v / 2)) * Real.exp (v / 4) := by rw [← Real.exp_add]; congr 1; ring
      rw [e]; nlinarith [Real.exp_pos (-(v / 2))]
    have e2 : 2 / K i ≤ 1 / 4 * Real.exp (-(v / 4)) := by
      have e : 2 / K i = 1 / 4 * Real.exp (-((i + 1) / 4)) := by simp only [K]; rw [Real.exp_neg]; field_simp; norm_num
      rw [e]; gcongr
    have e3 : 2 * Real.exp (-M) ≤ 1 / 4 * Real.exp (-(v / 4)) := by
      have : Real.exp (-M) ≤ Real.exp (-(v / 2)) := Real.exp_le_exp.2 (by linarith)
      linarith [Real.exp_pos (-(v / 2))]
    linarith
  · have h1 := hA'.under z hz hzx
    rcases lt_or_ge (U.v (z : Mink d).t) ((k₀ : ℝ) + 1) with h | h
    · linarith
    have h2 := hup le_rfl z h1
    have h3 : κ * v ≤ 1 / 2 * v := by gcongr
    have h4 : f z ≤ 4 * Λ * δ i := by
      rw [hf, hΛ]
      refine f_le hc hC h (by linarith) (le_trans ?_ (hj3 _ (by linarith) (by linarith)))
      have T0 := (hCj.clock (t := (z : Mink d).t) (by linarith) (by linarith)).1
      have := sum_mg (L := L) (by linarith) hRj hg
      gcongr
    exact low_end (by linarith) q1 (h4.trans hδ4) (h1 (by linarith))

/-- A smaller exponent is allowed. -/
noncomputable def _root_.UniverseBirth.Mon.up {ξ ξ' : ℝ} (U : Mon d ξ) (h : ξ ≤ ξ') : Mon d ξ' :=
  { U with g_le := fun η hη => (U.g_le η hη).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (by
      have h1 := U.one_le_v
      have h2 := U.v_strictMono.monotone hη
      linarith))) }

/-- **No faithful list**, in conformal coordinates. -/
theorem monNoBirth (d : ℕ) (hd : 1 ≤ d) : ∃ ξ : ℝ, 0 < ξ ∧ MonNoBirth.{u} d ξ := by
  obtain ⟨ξ₁, p1, h1⟩ := monNoBirth_of_frequently.{u} d hd
  obtain ⟨ξ₂, p2, h2⟩ := lowTop.{u} d hd
  refine ⟨min ξ₁ ξ₂, lt_min p1 p2, fun U hU => ?_⟩
  by_cases h : ∃ G, ∃ᶠ η in atTop, U.g η ≤ G
  · exact h1 (U.up (min_le_left _ _)) hU h
  · refine RDep.noBirthOfLowAt (h2 (U.up (min_le_right _ _)) hU fun G => ?_)
    push Not at h
    exact (h G).mono fun η hη => hη.le

end UniverseBirth.Ce

namespace UniverseBirth.NoPeaks

universe u

/-- **The criterion, without peaks of the density.** -/
theorem theoremNoPeaks : TheoremNoPeaks.{u} := of_mon (fun d _ => BirthM.monBirth.{u} d) (fun d hd => Ce.monNoBirth.{u} d hd)

/-- **The criterion for `ϱ ≤ V^{1 + o(1)}`.** -/
theorem corollaryNoPeaks : CorollaryNoPeaks.{u} := corollaryNoPeaks_of_theorem theoremNoPeaks

end UniverseBirth.NoPeaks
