/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.Statements

/-!
# Universes that expand too slowly: statements

`V(t)` is the volume elapsed before `t` per unit of comoving space, and `vol (Iic x)` the volume of
the past of the event `x`. If their ratio is arbitrarily small at arbitrarily late times, then first
births escape and there is no order-invariant measure. Nothing is assumed about the scale factor beyond
the structure `Expansion` (positive and locally Lipschitz), and no monotonicity.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

universe u

namespace UniverseBirth

namespace Expansion

variable (E : Expansion) (d : ℕ)

/-- `liminf V / 𝒱 = 0` at late times, where `𝒱(t)` is the volume of the past of an event of time `t`
(it does not depend on the position). It is meant for expansions with `FinitePasts`: otherwise
`𝒱 = ∞` and it holds trivially. -/
def SmallRatio : Prop := ∀ ε : ℝ≥0∞, 0 < ε → ∀ t₀ ∈ E.I, ∃ x : E.Spacetime d,
  t₀ ≤ x.time ∧ E.V d x.time ≤ ε * E.vol d (Iic x)

/-- `a` is nondecreasing at late times. -/
def LateMonotone : Prop := ∃ t₁ ∈ E.I, MonotoneOn E.a (E.I ∩ Ici t₁)

/-- `ℓ` is unbounded at late times. It is meant for expansions with `FinitePasts`, which ensures
that `V` is finite; if `V = ∞`, then `ell` is not meaningful. -/
def EllUnbounded : Prop := ∀ M : ℝ, ∀ t₀ ∈ E.I, ∃ t ∈ E.I, t₀ ≤ t ∧ M < E.ell d t

end Expansion

/-- Almost surely there is no order-invariant measure, and the first element of a uniform linear
extension of a large down-set is unlikely to be in a given bounded set, uniformly in the down-set. -/
def NoBirth (E : Expansion) (d : ℕ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)), IsPoissonProcess (E.vol d) Pr X →
  ∀ᵐ ω ∂Pr, (¬ ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ∧
    ∀ B : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
      ∀ D : Finset (X ω), IsLowerSet (D : Set (X ω)) → K ≤ D.card → firstIn D B ≤ ε

/-- **Too slow, general form.** -/
def TheoremSlow : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (E : Expansion), E.FinitePasts d → ¬ E.Horizon → E.SmallRatio d →
    NoBirth.{u} E d

/-- **Too slow, nondecreasing scale factor.** The absence of a horizon and `SmallRatio` are proved, not
assumed. The conclusion also contains the escape of the first births, which is more than the
absence of a measure. -/
def CorollarySlow : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (E : Expansion), E.FinitePasts d → E.LateMonotone → E.EllUnbounded d →
    NoBirth.{u} E d

end UniverseBirth
