/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthStep

/-!
# The blocks for the descent, almost surely, for all the barriers and all the levels
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

namespace WPar

/-- The conditions on the parameters. The number `a` is the exponent of the nets. -/
structure Good (P : WPar) (U : Mon d ξ) (a : ℕ) : Prop where
  ξ0 : 0 < ξ
  ξκ : 64 * ξ ≤ P.κ
  κ1 : P.κ ≤ 1 / 2
  κa : 384 * (P.κ * a) ≤ 1
  c0 : 0 ≤ P.c₀
  b0 : 0 < P.b
  b1 : P.b ≤ 1
  sm : Sm d P.C P.e P.c
  C18 : 18 * ((d : ℝ) + 6) ^ 2 ≤ P.C
  c8 : P.c ≤ 1 / 8
  hbe : 108 * ((d : ℝ) + 6) ^ 3 * (P.b * (3 * U.g₀⁻¹ ^ 2)) ≤ P.e
  hbe1 : 72 * ((d : ℝ) + 6) ^ 2 * (P.b * (3 * U.g₀⁻¹ ^ 2)) ≤ 1
  hbB : 3 * (P.b * (U.g₀⁻¹ + (d + 6) * U.g₀⁻¹ ^ 2)) ≤ 1
  CF0 : 0 ≤ P.CF
  CFc : P.CF ≤ Real.exp P.c₀

variable {P : WPar} {U : Mon d ξ} {a : ℕ} (hP : P.Good U a)
include hP

lemma Good.κ0 : 0 < P.κ := by linarith [hP.ξ0, hP.ξκ]

lemma Good.eventually_ne : ∀ᶠ z : ℝ in atTop, P.Ne U z := by
  have hκ := hP.κ0
  have hg := U.g₀_pos
  have hb := hP.b0
  have hc := hP.sm.c0
  have hc0 := hP.c0
  have hCF := hP.CF0
  have hl2 := Real.log_two_lt_d9
  obtain ⟨A, hA⟩ : ∃ A, A = U.g₀⁻¹ + ((d : ℝ) + 6) * U.g₀⁻¹ ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨A', hA'⟩ : ∃ A', A' = (P.c₀ + 1) * A + 2 * U.g₀⁻¹ ^ 2 + 1 := ⟨_, rfl⟩
  have hA'0 : 0 ≤ A' := by rw [hA']; positivity
  filter_upwards [eventually_bigLam hκ hP.κ1 hP.ξ0 hP.ξκ U hP.c0, eventually_ge_atTop 30, eventually_ge_atTop (1 / P.b),
    eventually_ge_atTop (2 * (P.b * (A' + 2)) / P.κ), eventually_ge_atTop (A + A'), eventually_ge_atTop (128 / P.κ),
    eventually_ge_atTop ((4 * P.κ + 6 + P.p₀) / P.b),
    Stat.mul_log_le (show (0 : ℝ) ≤ 5 + P.p₀ by positivity) (show 0 < P.κ / 128 by positivity),
    eventually_ge_atTop ((Real.log 16 + P.c₀ + 1) / (2 * P.κ)), eventually_exp_big 6 (show 0 < P.κ * 3 / 32 by positivity),
    eventually_ge_atTop (6 * (P.CF + 1) / P.c), eventually_ge_atTop (4 * U.v U.η₁), eventually_ge_atTop (33 / U.g₀ ^ 3),
    (eventually_ge_atTop ((P.c₀ + 1) / U.g₀)).and (eventually_ge_atTop (8 / P.κ))]
    with z h1 h30 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13'
  obtain ⟨h13, h14⟩ := h13'
  have h0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  rw [div_le_iff₀ (by positivity)] at h2 h3 h5 h6 h8 h10 h12 h13 h14
  have z2 : 900 ≤ z ^ 2 := by nlinarith
  have z4 : z ^ 4 = z ^ 2 * z ^ 2 := by ring
  have z5 : z ^ 5 = z ^ 4 * z := by ring
  have t1 : z ≤ tz z ∧ tz z ≤ z + 1 := by
    have h1 : 1 / z ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    have h2 : (z ^ 5)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le two_pos ((show 2 ≤ z by linarith).trans (le_self_pow₀ (by linarith) (by norm_num)))
    have h3 : 0 < 1 / z := by positivity
    have h4 : 0 < (z ^ 5)⁻¹ := by positivity
    rw [tz]; constructor <;> linarith
  have hBz : P.Bz U z = 3 / 2 * (P.κ * z) * A + A' := by rw [Bz, hA', hA]; ring
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz1
  have hlz : Real.log z ≤ z := (Real.log_le_sub_one_of_pos h0).trans (by linarith)
  have hbB := hP.hbB
  rw [← hA] at hbB
  have hκz : 0 < P.κ * z := by positivity
  have hκz1 : P.κ * z ≤ 1 / 2 * z := mul_le_mul_of_nonneg_right hP.κ1 h0.le
  refine ⟨⟨(h1 (tz z) (BirthM.ro z) t1.1 t1.2 (by rw [BirthM.ro, z4]; nlinarith) (by
    rw [BirthM.ro]
    have : z ^ 4 ≤ z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith)).1, h30, hP.κ1, hP.b0, hP.b1, ?_, hP.sm, hP.C18, hP.c8, hP.hbe, hP.hbe1, ?_, ?_, ?_, ?_, by linarith, hP.CF0, ?_, by linarith⟩,
    hκ, by linarith, ?_, by linarith, hP.CFc⟩
  · refine (inv_anti₀ h0 (le_self_pow₀ hz1 (by norm_num))).trans ?_
    rw [inv_le_iff_one_le_mul₀ h0]; linarith
  · rw [hBz]
    have := mul_le_mul_of_nonneg_right hbB hκz.le
    linarith
  · have h15 : P.Bz U z ≤ z ^ 4 := by
      have a1 : 3 / 2 * (P.κ * z) * A ≤ z * A := mul_le_mul_of_nonneg_right (by linarith) hA0
      have a2 : A' ≤ z * A' := le_mul_of_one_le_left hA'0 hz1
      have a3 := mul_le_mul_of_nonneg_left h4 h0.le
      rw [hBz, z4]; nlinarith
    rw [inv_mul_le_iff₀ (by positivity)]
    have a1 : 2 ≤ P.κ * z / 64 := by linarith
    have a2 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ z ^ 4 by positivity)
    have a3 : P.κ * z / 64 * z ^ 4 ≤ P.κ * z / 64 * z ^ 5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by norm_num)) (by positivity)
    linarith
  · have a1 := mul_le_mul_of_nonneg_right h6 h0.le
    have a2 := mul_le_mul_of_nonneg_left hlz (show (0 : ℝ) ≤ 5 + P.p₀ by positivity)
    linarith
  · linarith
  · have a1 : Real.exp (P.κ * z / 32) = Real.exp (P.κ * z / 4) * Real.exp (-(P.κ * z / 8)) * (Real.exp (P.κ * 3 / 32 * z))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have a2 : 1 ≤ Real.exp (P.κ * z / 32) := Real.one_le_exp (by positivity)
    have a3 : P.CF * Real.exp (P.κ * z / 32) + 1 ≤ (P.CF + 1) * Real.exp (P.κ * z / 32) := by linarith
    refine (mul_le_mul_of_nonneg_left a3 (Real.exp_pos _).le).trans ?_
    have e1 : Real.exp (-(P.κ * z / 4)) * Real.exp (P.κ * z / 4) = 1 := by rw [← Real.exp_add]; simp
    have a4 : Real.exp (-(P.κ * z / 4)) * ((P.CF + 1) * Real.exp (P.κ * z / 32)) =
        (P.CF + 1) * Real.exp (-(P.κ * z / 8)) * (Real.exp (P.κ * 3 / 32 * z))⁻¹ := by
      rw [a1]; linear_combination ((P.CF + 1) * Real.exp (-(P.κ * z / 8)) * (Real.exp (P.κ * 3 / 32 * z))⁻¹) * e1
    rw [a4]
    have a5 := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h9)
      (show 0 ≤ (P.CF + 1) * Real.exp (-(P.κ * z / 8)) by positivity)
    refine a5.trans ?_
    have a6 : (P.CF + 1) * z⁻¹ ≤ P.c / 6 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h0]; linarith
    have a7 := mul_le_mul_of_nonneg_left a6 (show 0 ≤ Real.exp (-(P.κ * z / 8)) * (z ^ 5)⁻¹ by positivity)
    have e6 : (z ^ 6)⁻¹ = (z ^ 5)⁻¹ * z⁻¹ := by rw [← mul_inv]; congr 1
    rw [e6]; linarith
  · have : (P.p₀ : ℝ) * Real.log z ≤ (5 + P.p₀) * Real.log z := mul_le_mul_of_nonneg_right (by linarith) hlogz
    linarith

/-- The finite nets. -/
lemma Good.net (ha : ∃ J₀ : ℝ, 2 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ s : Set (Mink d), (∀ z ∈ s, ‖z‖ ≤ J ^ 1) →
      ∀ 𝓗 : Set (Mink d → ℝ), (∀ h ∈ 𝓗, Pb s J 1 h) →
      ∃ 𝓖 : Finset (Mink d → ℝ), (∀ g ∈ 𝓖, g ∈ 𝓗) ∧ (𝓖.card : ℝ) ≤ Real.exp (J ^ a) ∧
      ∀ h ∈ 𝓗, ∃ g ∈ 𝓖, ∀ z ∈ s, |h z - g z| ≤ (J ^ 1)⁻¹) :
    ∀ᶠ z : ℝ in atTop, ∃ G : Finset (Mink d → ℝ), (∀ g ∈ G, g ∈ P.Hz U z) ∧ (G.card : ℝ) ≤ Real.exp (Real.exp (z / 64)) ∧
      ∀ h ∈ P.Hz U z, ∃ g ∈ G, ∀ p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z),
        |h p - g p| ≤ (z ^ 5)⁻¹ / 2 * (z ^ P.p₀)⁻¹ := by
  obtain ⟨J₀, -, hJ⟩ := ha
  have hκ := hP.κ0
  filter_upwards [hP.eventually_ne, eventually_exp_big 1 (show 0 < 6 * P.κ by positivity), eventually_ge_atTop J₀,
    eventually_exp_big 1 (show 0 < P.κ by positivity), eventually_ge_atTop (P.CF + 2),
    eventually_exp_big (6 + P.p₀) (show 0 < 6 * P.κ by positivity)] with z hz h1 h2 h3 h4 h5
  have h0 := hz.z0
  rw [pow_one] at h1 h3
  have hκz : 0 < P.κ * z := by positivity
  have hsz : ∀ F s : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, IsTm U P.C P.e P.c (U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z)) F s →
      (∀ p, (z ^ P.p₀)⁻¹ ≤ F p ∧ F p ≤ P.CF) → ∀ p ∈ U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z),
      0 < P.full U z F p ∧ P.full U z F p ≤ Real.exp (5 * (P.κ * z)) := fun F s _ hF p hp => by
    have a1 := hz.nz.w₁_le hp
    have a2 := hz.nz.w₂_le hp
    have a3 : Real.exp (-(P.κ * z / 64)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have b1 : 0 < P.w₁ U z p := Real.exp_pos _
    have b2 : 0 < P.w₂ U z p := Real.exp_pos _
    have b3 : 0 < (z ^ P.p₀)⁻¹ := by positivity
    have b4 := hF p
    change 0 < F p + P.w₂ U z p + P.w₁ U z p ∧ F p + P.w₂ U z p + P.w₁ U z p ≤ _
    refine ⟨by linarith, ?_⟩
    have e : Real.exp (5 * (P.κ * z)) = Real.exp (P.κ * z) * Real.exp (4 * (P.κ * z)) := by rw [← Real.exp_add]; congr 1; ring
    have b5 : 1 ≤ Real.exp (4 * (P.κ * z)) := Real.one_le_exp (by positivity)
    rw [e]; nlinarith
  obtain ⟨G, g1, g2, g3⟩ := hJ (Real.exp (6 * P.κ * z)) (h2.trans h1) (U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z))
    (fun p hp => by
      rw [pow_one]
      have b1 := slab_bdd hp
      have b2 := hz.nz.big.R_le
      have b3 : Real.exp (P.κ * z / 16) ≤ Real.exp (6 * P.κ * z) := Real.exp_le_exp.2 (by linarith)
      linarith) (P.Hz U z) (by
      rintro _ ⟨F, s, hF, hF1, rfl⟩
      have hF0 : ∀ p, 0 < F p := fun p => lt_of_lt_of_le (by positivity) (hF1 p).1
      obtain ⟨S, -, hS⟩ := hz.nz.bar hF hF0 (fun p => (hF1 p).2)
      choose! D hD1 hD2 using hS
      rw [Pb, pow_one]
      refine ⟨fun p hp => ?_, fun p hp q hq => ?_⟩
      · rw [Real.norm_of_nonneg (hsz F s hF hF1 p hp).1.le]
        exact (hsz F s hF hF1 p hp).2.trans (Real.exp_le_exp.2 (by linarith))
      · refine slab_lip hD1 (fun p hp => (hD2 p hp).trans ?_) hp hq
        have b1 := hz.nz.big.g_up _ (slab_after hz.nz.big hp).1.le (le_of_lt hp.2)
        obtain ⟨b2, b3⟩ := hsz F s hF hF1 p hp
        refine (mul_le_mul b1 b3 b2.le (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith))
  refine ⟨G, g1, g2.trans (Real.exp_le_exp.2 ?_), fun h hh => ?_⟩
  · rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hP.κa h0.le
    linarith
  · obtain ⟨g, hg, hh⟩ := g3 h hh
    refine ⟨g, hg, fun p hp => (hh p hp).trans ?_⟩
    rw [pow_one]
    refine (inv_anti₀ (by positivity) h5).trans ?_
    have e6 : (z ^ (6 + P.p₀))⁻¹ = (z ^ 5)⁻¹ * z⁻¹ * (z ^ P.p₀)⁻¹ := by rw [← mul_inv, ← mul_inv]; congr 1; ring
    rw [e6, div_eq_mul_inv]
    have : z⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith [hz.z30])
    gcongr

/-- **One step under any of the barriers.** -/
theorem Good.ae_blocks (ha : ∃ J₀ : ℝ, 2 ≤ J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ s : Set (Mink d), (∀ z ∈ s, ‖z‖ ≤ J ^ 1) →
      ∀ 𝓗 : Set (Mink d → ℝ), (∀ h ∈ 𝓗, Pb s J 1 h) →
      ∃ 𝓖 : Finset (Mink d → ℝ), (∀ g ∈ 𝓖, g ∈ 𝓗) ∧ (𝓖.card : ℝ) ≤ Real.exp (J ^ a) ∧
      ∀ h ∈ 𝓗, ∃ g ∈ 𝓖, ∀ z ∈ s, |h z - g z| ≤ (J ^ 1)⁻¹)
    (hstep : ∀ᶠ y : ℝ in atTop, ∀ T ρ : ℝ, y ≤ T → T ≤ y + 1 → 2 ≤ ρ → ρ ≤ y ^ 5 →
      ∀ (S : Bar U.toReg T P.c₀ (P.κ * y) ρ) (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω)
      [IsProbabilityMeasure Pr] (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
      Pr.real {ω | Real.exp (-Real.exp (y / 4)) < badProb (X ω ∩ S.under) S.W (1 / y ^ 4)} ≤
        Real.exp (-Real.exp (y / 8)))
    {Ω : Type u} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)}
    (hX : IsPoissonProcess U.μ Pr X) :
    ∀ᵐ ω ∂Pr, ∃ y₀ : ℝ, 300 ≤ y₀ ∧ ∀ y, y₀ ≤ y → ∀ F : Mink d → ℝ,
      (∀ p, (y ^ P.p₀)⁻¹ ≤ F p ∧ F p ≤ P.CF) →
      (∀ z, y ≤ z → z ≤ y + 1 → ∃ s, IsTm U P.C P.e P.c (U.slab (tz z) P.c₀ (P.κ * z) (BirthM.ro z)) F s) →
      ∀ D : Finset (X ω), (∀ q ∈ D, ‖(q : Mink d).x‖ ≤ y ^ 4 → Und U.toReg F y (q : Mink d)) → U.Far y D →
      Blocks (X ω) y D {q | ‖q.x‖ ≤ (y - Real.log 2) ^ 4 ∧ ¬ Und U.toReg F (y - Real.log 2) q} := by
  have hne := hP.eventually_ne
  have hS : ∀ᶠ z : ℝ in atTop, ∀ h ∈ P.Hz U z, Pr.real {ω | Real.exp (-Real.exp (z / 4)) <
      badProb (X ω ∩ P.Rg U z h) (fun p => Real.exp (U.v p.t - tz z) / h p) (1 / z ^ 4)} ≤ Real.exp (-Real.exp (z / 8)) := by
    filter_upwards [hstep, hne] with z h1 hz
    rintro _ ⟨F, s, hF, hF1, rfl⟩
    have h0 := hz.z0
    have h30 := hz.z30
    have hF0 : ∀ p, 0 < F p := fun p => lt_of_lt_of_le (by positivity) (hF1 p).1
    obtain ⟨S, hS, -⟩ := hz.nz.bar hF hF0 (fun p => (hF1 p).2)
    have t := hz.nz.tz_bd
    have z2 : 900 ≤ z ^ 2 := by nlinarith
    have z4 : z ^ 4 = z ^ 2 * z ^ 2 := by ring
    have h2 := h1 (tz z) (BirthM.ro z) t.1 t.2 (by rw [BirthM.ro, z4]; nlinarith) (by
      rw [BirthM.ro]
      have : z ^ 4 ≤ z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith) S Ω Pr X hX
    have e1 : S.W = fun p => Real.exp (U.v p.t - tz z) / P.full U z F p := by funext p; rw [Bar.W, hS]
    have e2 : S.under = P.Rg U z (P.full U z F) := by rw [Bar.under, e1]; rfl
    rwa [e1, e2] at h2
  filter_upwards [ae_net (Pr := Pr) (X := X) 6 hS (hP.net ha), BirthM.ae_ncard U.toReg hP.c0 hX] with ω h1 h2
  have h2' := (tendsto_nat_floor_atTop (α := ℝ)).eventually h2
  obtain ⟨z₀, hz₀⟩ := eventually_atTop.1 hne
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (h1.and (h2'.and ((eventually_ge_atTop z₀).and
    (eventually_exp_big 2 (show (0 : ℝ) < 1 / 4 by norm_num)))))
  refine ⟨max y₀ 300, le_max_right _ _, fun y hy F hF hFk D hs hf => ?_⟩
  have hy40 := (le_max_right _ _).trans hy
  obtain ⟨⟨z, hyz, hz1, hz2, hb⟩, ⟨hfin, hcard⟩, hyz₀, h3e⟩ := hy₀ y ((le_max_left _ _).trans hy)
  have hz := hz₀ z (hyz₀.trans hyz)
  have hy0 : 0 < y := by linarith
  have hyf := Nat.floor_le hy0.le
  have h3 : (y ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨s, hIs⟩ := hFk z hyz (by linarith)
  have hFz : ∀ p, (z ^ P.p₀)⁻¹ ≤ F p ∧ F p ≤ P.CF := fun p =>
    ⟨(inv_anti₀ (by positivity) (pow_le_pow_left₀ hy0.le hyz _)).trans (hF p).1, (hF p).2⟩
  obtain ⟨g, -, hg, hbad⟩ := hb _ ⟨F, s, hIs, hFz, rfl⟩
  have hclose : z - (z ^ 5)⁻¹ ≤ y := by
    have h4 : z ^ 5 ≤ y ^ 6 := by
      have h5 : z ^ 5 ≤ (2 * y) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have h6 : (2 * y) ^ 5 = 32 * y ^ 5 := by ring
      have h7 : y ^ 6 = y * y ^ 5 := by ring
      have h8 : 0 < y ^ 5 := by positivity
      nlinarith
    have h5 := inv_anti₀ (by have := hz.z0; positivity) h4
    linarith
  have hsub := hz.R_sub hz2 g
  have hRf : (X ω ∩ P.Rg U z g).Finite := hfin.subset (inter_subset_inter_right _ hsub)
  classical
  refine ⟨U.cone (tz z) (P.κ * z) (BirthM.ro z), P.Rg U z g,
    fun q => if q ∈ P.Rg U z g then Real.exp (U.v q.t - tz z) / g q else 1,
    upper_cone, fun q hq => hq.1, hRf, ?_, fun x hx hxH => ?_, ?_, fun q hq => ?_⟩
  · refine le_trans ?_ (hcard.trans (Real.exp_le_exp.2 (by linarith)))
    exact_mod_cast ncard_le_ncard (inter_subset_inter_right _ hsub) hfin
  · exact hz.det1 hFz hg hclose hyz hxH (fun h => hs x hx h) (fun h => hf x hx h)
  · refine (Stat.badProb_mono (V := fun q => Real.exp (U.v q.t - tz z) / g q) (g := 1 / z ^ 4) fun x hx => ?_).trans
      (hbad.trans (Real.exp_le_exp.2 ?_))
    · rw [ite_eq_left hx.2]
      have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hy0.le hyz 4)
      linarith
    · have h4 : Real.exp (1 / 4 * y) ≤ Real.exp (z / 4) := Real.exp_le_exp.2 (by linarith)
      nlinarith
  · obtain ⟨h3, h4⟩ := hz.det2 hFz hg hclose hyz hq.1 hq.2
    refine ⟨h3, ?_⟩
    change _ ≤ if q ∈ P.Rg U z g then _ else (1 : ℝ)
    by_cases h5 : q ∈ P.Rg U z g
    · rw [ite_eq_left h5]; exact h4 h5
    · rw [ite_eq_right h5]
      have : 1 / y ^ 4 ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by
        have : y ≤ y ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        linarith)
      linarith

end WPar

end UniverseBirth
