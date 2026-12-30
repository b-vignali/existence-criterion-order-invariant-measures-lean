/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthEnd
public import UniverseBirth.Threshold.TheoremB1

/-!
# The criterion for expanding universes: all the proved cases in one statement

Let causal pasts have finite volume, let `V → ∞`, and let `a` be nondecreasing at late times. There is almost
surely an order-invariant measure if and only if the birth blur is finite, and then there is a faithful one, in
each of four cases: there is a future horizon; `ℓ` is unbounded at late times; `ϱ ≤ V^{1+ξ}` at late times, where
`ξ > 0` depends on the dimension only; or `a` is nearly linear at late times. The article proves this without
the four cases. What they leave out has no horizon, `ℓ` bounded at late times, and
`ϱ > V^{1+ξ}` at arbitrarily late times.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

universe u

namespace UniverseBirth

/-- **The criterion for expanding universes, in the cases that are proved here.** -/
def TheoremExpanding : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ ξ : ℝ, 0 < ξ ∧ ∀ E : Expansion, E.FinitePasts d → E.InfiniteVolume d →
    E.LateMonotone → (E.Horizon ∨ E.EllUnbounded d ∨ E.DensityLe d ξ ∨ E.RegularLate d) →
    HasThreshold.{u} E d

namespace NoPeaks

/-- **The criterion for expanding universes, in the cases that are proved here.** -/
theorem theoremExpanding : TheoremExpanding.{u} := by
  intro d hd
  obtain ⟨ξ, h0, hξ⟩ := theoremNoPeaks.{u} d hd
  refine ⟨ξ, h0, fun E hE hV hM hc => ?_⟩
  obtain ⟨t₁, ht₁, hmono⟩ := id hM
  have hm : MonoFrom E t₁ := ⟨ht₁, hmono⟩
  rcases hc with hH | hell | hD | hR
  · intro Ω _ Pr _ X hX
    have hb := hm.blur_lt_top hE hH
    filter_upwards [theoremB2 d hd E hE hH hV Ω Pr X hX] with ω hω
    exact ⟨⟨fun _ => hb, fun _ => hω.imp fun _ h => h.1⟩, fun _ => hω⟩
  · intro Ω _ Pr _ X hX
    have hb := hm.blur_eq_top hE hV hell
    filter_upwards [corollarySlow d hd E hE hM hell Ω Pr X hX] with ω hω
    exact ⟨⟨fun h => (hω.1 h).elim, fun h => (h.ne hb).elim⟩, fun h => (h.ne hb).elim⟩
  · exact hξ E hE hV hM hD
  · exact fun Ω _ Pr _ X hX => theoremB1 d hd E hE hR Ω Pr X hX

end NoPeaks

end UniverseBirth
