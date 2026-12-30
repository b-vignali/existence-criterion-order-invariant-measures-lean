/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth

/-!
# Proofs of the statements of `Challenge.lean`

The two theorems have the same names and the same statements as in `Challenge.lean`, and the definitions
come from the library `UniverseBirth`, where they are written in the same way. `lake comparator` checks that
they agree.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

/-- **Theorem A of the article, in four cases.** Let the causal pasts have finite volume, let `V → ∞`, and let
`a` be nondecreasing at late times. Suppose that there is a future horizon, or that `ℓ` is unbounded at late
times, or that `ϱ ≤ V^(1+ξ)` at late times, or that the expansion is nearly linear at late times. Then almost
surely the sprinkling carries an order-invariant measure if and only if the birth blur is finite, and in that case
it carries one for which every event is born. The number `ξ` depends on `d` only. -/
theorem existence_criterion (d : ℕ) (hd : 1 ≤ d) : ∃ ξ : ℝ, 0 < ξ ∧
    ∀ E : Expansion, E.FinitePasts d → E.InfiniteVolume d → E.LateMonotone →
      (E.Horizon ∨ E.EllUnbounded d ∨ E.DensityLe d ξ ∨ E.RegularLate d) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (X : Ω → Set (E.Spacetime d)), IsPoissonProcess (E.vol d) Pr X →
    ∀ᵐ ω ∂Pr, ((∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ↔ E.blur d < ∞) ∧
      (E.blur d < ∞ → ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ ∧ IsFaithful μ) :=
  let ⟨ξ, h0, h⟩ := NoPeaks.theoremExpanding.{u} d hd
  ⟨ξ, h0, fun E h1 h2 h3 h4 Ω _ Pr _ X hX => h E h1 h2 h3 h4 Ω Pr X hX⟩

/-- **Theorem 4.1 of the article, without its estimate (4.2).** Let the causal pasts have finite volume, and
let there be no future horizon. If `V(t)` divided by the volume of the past of an event of time `t` has the
lower limit zero at late times, then almost surely
* the sprinkling carries no order-invariant measure;
* the first element of a uniform linear extension of a finite down-set `D` has its position in a given
  bounded set `B` with a probability that tends to `0` when the number of elements of `D` tends to
  infinity, uniformly in `D`. -/
theorem no_list_of_outgrowing_pasts (d : ℕ) (hd : 1 ≤ d) (E : Expansion) (hpast : E.FinitePasts d)
    (hhor : ¬ E.Horizon) (hratio : E.SmallRatio d)
    (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)) (hX : IsPoissonProcess (E.vol d) Pr X) :
    ∀ᵐ ω ∂Pr, (¬ ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ∧
      ∀ B : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
        ∀ D : Finset (X ω), IsLowerSet (D : Set (X ω)) → K ≤ D.card → firstIn D B ≤ ε :=
  theoremSlow.{u} d hd E hpast hhor hratio Ω Pr X hX

end UniverseBirth
