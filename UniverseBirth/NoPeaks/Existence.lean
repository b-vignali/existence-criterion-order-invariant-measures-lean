/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.BirthStep
public import UniverseBirth.NoPeaks.Reduction
public import UniverseBirth.Horizon.TheoremB2
public import UniverseBirth.NoPeaks.Outline
public import UniverseBirth.Threshold.BirthBlur
public import UniverseBirth.Threshold.ConformalCoordinates
public import UniverseBirth.TooSlow.Theorem

/-!
# The criterion without peaks of the density: existence

If the birth blur is finite and `ϱ ≤ V^{1+ξ}`, with a constant `ξ > 0` that depends only on `d`, then
almost surely there is a faithful order-invariant measure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

namespace NoPeaks

open Expansion Hyp

variable {E : Expansion} {d : ℕ}

/-- **Existence, without peaks of the density.** -/
theorem birth (d : ℕ) (hd : 1 ≤ d) : ∃ ξ : ℝ, 0 < ξ ∧ ∀ E : Expansion, E.FinitePasts d → E.InfiniteVolume d →
    E.LateMonotone → E.DensityLe d ξ → E.blur d < ∞ →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (X : Ω → Set (E.Spacetime d)), IsPoissonProcess (E.vol d) Pr X →
    ∀ᵐ ω ∂Pr, ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ ∧ IsFaithful μ := by
  obtain ⟨ξ, p, hB⟩ := BirthM.monBirth.{u} d
  refine ⟨ξ, p, fun E hE hV hM hD hb Ω _ Pr _ X hX => ?_⟩
  obtain ⟨t₁, ht₁, hmono⟩ := id hM
  have hm : MonoFrom E t₁ := ⟨ht₁, hmono⟩
  by_cases hH : E.Horizon
  · exact theoremB2 d hd E hE hH hV Ω Pr X hX
  by_cases hell : E.EllUnbounded d
  · exact (hb.ne (hm.blur_eq_top hE hV hell)).elim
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
  exact (RConf.transfer0 h hX).2 (hB (toMon h hm3 (ξ := ξ) fun t ht h1 => hD t ht (h30.trans h1))
    (h.blur_lt_top_iff.1 hb))

end NoPeaks

end UniverseBirth
