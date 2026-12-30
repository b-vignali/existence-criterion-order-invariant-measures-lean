/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthBar
public import UniverseBirth.NoPeaks.BirthStep
public import UniverseBirth.Threshold.NoBirth.FiniteNet

/-!
# All the barriers at once

The step holds almost surely for a finite net of barriers at all the levels of a fine grid.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

/-- A bound that holds for all the members of finite nets, at levels in a fine grid. -/
theorem ae_net {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)}
    (m : ℕ) {H : ℝ → Set (Mink d → ℝ)} {R : ℝ → (Mink d → ℝ) → Set (Mink d)} {W : ℝ → (Mink d → ℝ) → Mink d → ℝ}
    {near : ℝ → (Mink d → ℝ) → (Mink d → ℝ) → Prop}
    (hS : ∀ᶠ y : ℝ in atTop, ∀ h ∈ H y,
      Pr.real {ω | Real.exp (-Real.exp (y / 4)) < badProb (X ω ∩ R y h) (W y h) (1 / y ^ 4)} ≤ Real.exp (-Real.exp (y / 8)))
    (hG : ∀ᶠ y : ℝ in atTop, ∃ G : Finset (Mink d → ℝ), (∀ g ∈ G, g ∈ H y) ∧ (G.card : ℝ) ≤ Real.exp (Real.exp (y / 64)) ∧
      ∀ h ∈ H y, ∃ g ∈ G, near y h g) :
    ∀ᵐ ω ∂Pr, ∀ᶠ y : ℝ in atTop, ∃ y', y ≤ y' ∧ y' ≤ y + (y ^ m)⁻¹ ∧ y' ≤ ⌊y⌋₊ + 1 ∧
      ∀ h ∈ H y', ∃ g ∈ H y', near y' h g ∧ badProb (X ω ∩ R y' g) (W y' g) (1 / y' ^ 4) ≤ Real.exp (-Real.exp (y' / 4)) := by
  classical
  have hreal : ∀ {P : ℝ → Prop}, (∀ᶠ x : ℝ in atTop, P x) → ∀ᶠ J : ℕ in atTop, P J := fun h =>
    tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (hS.and hG)
  let G : ℝ → Finset (Mink d → ℝ) := fun y => if h : y₀ ≤ y then (hy₀ y h).2.choose else ∅
  have hGs : ∀ y, y₀ ≤ y → (∀ g ∈ G y, g ∈ H y) ∧ ((G y).card : ℝ) ≤ Real.exp (Real.exp (y / 64)) ∧
      ∀ h ∈ H y, ∃ g ∈ G y, near y h g := fun y h => by
    simp only [G, dite_eq_left h]; exact (hy₀ y h).2.choose_spec
  let lv : ∀ n : ℕ, Fin ((2 * n) ^ m + 1) → ℝ := fun n i => (n : ℝ) + (i : ℕ) / ((2 * n) ^ m : ℕ)
  have lv0 : ∀ (n : ℕ) i, (n : ℝ) ≤ lv n i := fun n i => le_add_of_nonneg_right (by positivity)
  have key := Stat.ae_family (Pr := Pr) (X := X) (ι := fun n => Σ i : Fin ((2 * n) ^ m + 1), {g // g ∈ G (lv n i)}) ?_
    (y := fun n i => lv n i.1) (R := fun n i => R (lv n i.1) i.2.1) (W := fun n i => W (lv n i.1) i.2.1)
    (fun n i => lv0 n i.1) ?_
  · filter_upwards [key] with ω h1
    have h2 := (tendsto_nat_floor_atTop (α := ℝ)).eventually h1
    filter_upwards [h2, eventually_ge_atTop 1, (tendsto_nat_floor_atTop (α := ℝ)).eventually (hreal (eventually_ge_atTop y₀))]
      with y h3 h4 h4'
    have hn := Nat.floor_le (by linarith : 0 ≤ y)
    have hn' := Nat.lt_floor_add_one y
    have hn1 : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff _).2 h4
    obtain ⟨n, hnd⟩ : ∃ n, n = ⌊y⌋₊ := ⟨_, rfl⟩
    rw [← hnd] at h3 hn hn' hn1 h4' ⊢
    have hK : (0 : ℝ) < ((2 * n) ^ m : ℕ) := by exact_mod_cast pow_pos (by omega) m
    have h5 : 0 ≤ (y - n) * ((2 * n) ^ m : ℕ) := mul_nonneg (by linarith) hK.le
    have h6 : ⌈(y - n) * ((2 * n) ^ m : ℕ)⌉₊ ≤ (2 * n) ^ m :=
      Nat.ceil_le.2 (mul_le_of_le_one_left hK.le (by linarith))
    have h7 := Nat.le_ceil ((y - n) * ((2 * n) ^ m : ℕ))
    have h8 := Nat.ceil_lt_add_one h5
    obtain ⟨j, hj⟩ : ∃ j, j = ⌈(y - n) * ((2 * n) ^ m : ℕ)⌉₊ := ⟨_, rfl⟩
    rw [← hj] at h6 h7 h8
    refine ⟨lv n ⟨j, by omega⟩, ?_, ?_, ?_, fun h hh => ?_⟩
    · have := (le_div_iff₀ hK).2 h7; simp only [lv]; linarith
    · have h9 : (j : ℝ) / ((2 * n) ^ m : ℕ) ≤ (y - n) + (((2 * n) ^ m : ℕ) : ℝ)⁻¹ := by
        rw [div_le_iff₀ hK, add_mul, inv_mul_cancel₀ hK.ne']; exact h8.le
      have h10 : (((2 * n) ^ m : ℕ) : ℝ)⁻¹ ≤ (y ^ m)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        push_cast
        refine pow_le_pow_left₀ (by linarith) ?_ m
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      simp only [lv]; linarith
    · have : (j : ℝ) / ((2 * n) ^ m : ℕ) ≤ 1 := (div_le_one hK).2 (by exact_mod_cast h6)
      simp only [lv]; linarith
    · obtain ⟨g1, -, g3⟩ := hGs _ (h4'.trans (lv0 n ⟨j, by omega⟩))
      obtain ⟨g, hg, hn⟩ := g3 h hh
      exact ⟨g, g1 g hg, hn, h3 ⟨⟨j, by omega⟩, ⟨g, hg⟩⟩⟩
  · filter_upwards [hreal (eventually_exp_big (m + m + 1) (show (0 : ℝ) < 1 by norm_num)),
      hreal (eventually_ge_atTop 200), hreal (eventually_exp_big 1 (show (0 : ℝ) < 1 / 32 by norm_num)),
      hreal (eventually_ge_atTop y₀)] with n h1 h2 h2' h3'
    rw [one_mul] at h1
    rw [pow_one, show 1 / 32 * (n : ℝ) = n / 32 by ring] at h2'
    rw [Fintype.card_sigma]
    push_cast
    have hb : ∀ i ∈ (Finset.univ : Finset (Fin ((2 * n) ^ m + 1))), (Fintype.card {g // g ∈ G (lv n i)} : ℝ) ≤
        Real.exp (Real.exp ((n : ℝ) / 32)) := fun i _ => by
      rw [Fintype.card_coe]
      refine (hGs _ (h3'.trans (lv0 n i))).2.1.trans (Real.exp_le_exp.2 (Real.exp_le_exp.2 ?_))
      have h7 : ((i : ℕ) : ℝ) / ((2 * n) ^ m : ℕ) ≤ 1 := by
        refine (div_le_one (by exact_mod_cast pow_pos (by have : (0 : ℝ) < n := by linarith
                                                          have : 0 < n := by exact_mod_cast this
                                                          omega) m)).2 ?_
        exact_mod_cast (by omega : (i : ℕ) ≤ (2 * n) ^ m)
      simp only [lv]; linarith
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (2 * n : ℝ) ^ m ≤ (n : ℝ) ^ (m + m) := by
      rw [← two_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) m
    have h4 : (1 : ℝ) ≤ (n : ℝ) ^ (m + m) := one_le_pow₀ (by linarith)
    have h5 : (((2 * n) ^ m + 1 : ℕ) : ℝ) ≤ Real.exp (Real.exp ((n : ℝ) / 32)) := by
      refine le_trans ?_ (h1.trans (Real.exp_le_exp.2 h2'))
      push_cast; rw [pow_succ]; nlinarith
    refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h6 : Real.exp ((n : ℝ) / 16) = Real.exp ((n : ℝ) / 32) * Real.exp ((n : ℝ) / 32) := by
      rw [← Real.exp_add]; congr 1; ring
    have h7 : 2 ≤ Real.exp ((n : ℝ) / 32) := by linarith [Real.add_one_le_exp ((n : ℝ) / 32)]
    rw [h6]; nlinarith
  · filter_upwards [hreal (eventually_ge_atTop y₀)] with n hn i
    have h1 := hn.trans (lv0 n i.1)
    exact (hy₀ _ h1).1 _ ((hGs _ h1).1 _ i.2.2)

end UniverseBirth
