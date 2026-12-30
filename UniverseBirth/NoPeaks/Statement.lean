/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.TooSlow.Statement

/-!
# The criterion for expanding universes without peaks of the density: statements

Let causal pasts have finite volume, let `V → ∞`, and let `a` be nondecreasing at late times. If the density
`ϱ = a^{d+1}` is at most `V^{1+ξ}` at late times, for some `ξ > 0` that depends on the dimension only, then
almost surely there is an order-invariant measure if and only if the birth blur is finite, and then there is a
faithful one. The article proves this without the bound on the density; its form of the criterion as an
integral over the proper time, `∫ t / a² dt < ∞`, is not stated here.

The bound restricts the growth of `a`, not only its peaks. The theorem gives no value of `ξ`. One may take
`ξ < 1/d`, since `V ≥ 1` at late times; then `V' = a^d ≤ V^q` with `q = d(1+ξ)/(d+1) < 1`, so `V` grows at most
like a power of the time, and `a = e^{Ht}` is not covered. For no given `s > 1` does the statement tell whether
`a = t^s` is covered. The corollary covers no power `s > 1` and no exponential with `H > 0`. Under the same
hypotheses on pasts and volume, expansions with a horizon are in Theorem B (2) of the earlier article on
infinite universes.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

universe u

namespace UniverseBirth

namespace Expansion

variable (E : Expansion) (d : ℕ)

/-- `ϱ ≤ V^{1+ξ}` at late times, where `ϱ = a^{d+1}`; that is, `ℓ ≥ V^{-ξ}`. It is meant for expansions with
`FinitePasts`, which ensures that `V` is finite; if `V = ∞`, then `toReal` is zero. -/
def DensityLe (ξ : ℝ) : Prop := ∃ t₀ ∈ E.I, ∀ t ∈ E.I, t₀ ≤ t →
  E.a t ^ (d + 1) ≤ (E.V d t).toReal ^ (1 + ξ)

end Expansion

/-- The threshold for the expansion `E`: almost surely there is an order-invariant measure if and only
if the birth blur is finite, and then there is a faithful one. -/
def HasThreshold (E : Expansion) (d : ℕ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)), IsPoissonProcess (E.vol d) Pr X →
  ∀ᵐ ω ∂Pr, ((∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ↔ E.blur d < ∞) ∧
    (E.blur d < ∞ → ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ ∧ IsFaithful μ)

/-- **The criterion in terms of the birth blur, without peaks of the density.** -/
def TheoremNoPeaks : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ ξ : ℝ, 0 < ξ ∧ ∀ E : Expansion, E.FinitePasts d → E.InfiniteVolume d →
    E.LateMonotone → E.DensityLe d ξ → HasThreshold.{u} E d

/-- **The criterion in terms of the birth blur, for `ϱ ≤ V^{1+o(1)}`**: a form without a constant. -/
def CorollaryNoPeaks : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ E : Expansion, E.FinitePasts d → E.InfiniteVolume d →
    E.LateMonotone → (∀ ξ : ℝ, 0 < ξ → E.DensityLe d ξ) → HasThreshold.{u} E d

theorem corollaryNoPeaks_of_theorem (h : TheoremNoPeaks.{u}) : CorollaryNoPeaks.{u} := by
  intro d hd E hE hV hM hξ
  obtain ⟨ξ, h0, h1⟩ := h d hd
  exact h1 E hE hV hM (hξ ξ h0)

end UniverseBirth
