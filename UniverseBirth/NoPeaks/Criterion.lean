/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.Existence
public import UniverseBirth.NoPeaks.NoBirthMain
public import UniverseBirth.NoPeaks.Reduction

/-!
# The criterion without peaks of the density, when `ℓ` does not tend to zero

The existence half does not need the last condition: see `NoPeaks.birth`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

/-- `ℓ` does not tend to zero at late times. -/
def Expansion.EllNotToZero (E : Expansion) (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ t₀ ∈ E.I, ∃ t ∈ E.I, t₀ ≤ t ∧ c ≤ E.ell d t

namespace NoPeaks

open Expansion Hyp

variable {E : Expansion} {d : ℕ}

/-- **The criterion without peaks of the density, when `ℓ` does not tend to zero.** -/
theorem hasThreshold_of_ell (d : ℕ) (hd : 1 ≤ d) : ∃ ξ : ℝ, 0 < ξ ∧ ∀ E : Expansion, E.FinitePasts d →
    E.InfiniteVolume d → E.LateMonotone → E.DensityLe d ξ → E.EllNotToZero d → HasThreshold.{u} E d := by
  obtain ⟨ξ₁, p1, hB⟩ := BirthM.monBirth.{u} d
  obtain ⟨ξ₂, p2, hN⟩ := NDesc.monNoBirth_of_frequently.{u} d hd
  refine ⟨min ξ₁ ξ₂, lt_min p1 p2, fun E hE hV hM hD hE0 Ω _ Pr _ X hX => ?_⟩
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
    have hfr : ∃ G, ∃ᶠ η in atTop, U'.g η ≤ G := by
      rw [hU']
      obtain ⟨c, hc, hE0⟩ := hE0
      refine ⟨c⁻¹, frequently_atTop.2 fun η₀ => ?_⟩
      obtain ⟨s, hs, hs1, e1⟩ := h.reach (max η₀ U.η₁) (le_max_right _ _)
      obtain ⟨t, ht, hst, hct⟩ := hE0 s hs
      refine ⟨E.eta t₃ t, (le_max_left η₀ U.η₁).trans (e1 ▸ ((eta_strictMonoOn h.mem).le_iff_le hs ht).2 hst), ?_⟩
      change RConf.confG E d t₃ _ ≤ _
      rw [h.confG_eta ht (hs1.trans hst)]
      have h1 : rate E d t = (E.ell d t)⁻¹ := (inv_div _ _).symm
      rw [h1]
      exact inv_anti₀ hc hct
    have := hN U' ht hfr
    rwa [hU'] at this
  · have hb := lt_top_iff_ne_top.2 hb
    refine good hb ((RConf.transfer0 h hX).2 ?_)
    obtain ⟨U', hU'⟩ := Mon.exists_mono (min_le_left ξ₁ ξ₂) U
    have := hB U' (by rw [hU']; exact h.blur_lt_top_iff.1 hb)
    rwa [hU'] at this

end NoPeaks

end UniverseBirth
