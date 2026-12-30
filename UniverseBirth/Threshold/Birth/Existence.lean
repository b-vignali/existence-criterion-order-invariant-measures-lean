/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Horizon.TheoremB2
public import UniverseBirth.Threshold.Birth.Descent
public import UniverseBirth.Threshold.Birth.ExplicitCeilingStep
public import UniverseBirth.Threshold.Birth.HalfLaw
public import UniverseBirth.Threshold.Birth.Limit
public import UniverseBirth.Threshold.BirthBlur
public import UniverseBirth.Threshold.ConformalCoordinates
public import UniverseBirth.Threshold.LogRegularity

/-!
# Theorem B (1), existence

If the birth blur is finite, there is an order-invariant and faithful measure.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

universe u

namespace UniverseBirth

open RConf Expansion

/-- **Existence, regular expansions in conformal coordinates.** -/
theorem regBirth (d : ℕ) : RegBirth.{u} d :=
  fun _ U hT => by
    obtain ⟨c, hc, hS⟩ := Stat.staticStep U hT
    have hB : U.Bdd (U.blurB c) (c * (U.tail U.η₁).toReal) :=
      ⟨fun t => mul_nonneg hc ENNReal.toReal_nonneg,
        fun t ht => mul_le_mul_of_nonneg_left (Stat.tail_toReal_le hT ht) hc⟩
    exact Born.birthOfNear hB (Near.nearOfStep Half.halvingLaw hB hS)

/-- **Existence.** A late-time regular expansion with a finite birth blur has a faithful birth. -/
theorem birth_of_blur_lt_top (d : ℕ) (hd : 1 ≤ d) (E : Expansion) (hE : E.FinitePasts d)
    (hR : E.RegularLate d) (hb : E.blur d < ∞) (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (X : Ω → Set (E.Spacetime d)) (hX : IsPoissonProcess (E.vol d) Pr X) :
    ∀ᵐ ω ∂Pr, ∃ m : Measure (ℕ → X ω), IsOrderInvariant m ∧ IsFaithful m := by
  by_cases hH : E.Horizon
  · exact theoremB2 d hd E hE hH hR.1 Ω Pr X hX
  by_cases hell : EllBounded E d
  · obtain ⟨t₁, C, L, h⟩ := exists_start Hyp.regLog hd hE hR hH hell
    exact (transfer0 h.toStart0 hX).2 (regBirth d hd h.toRReg (h.toStart0.blur_lt_top_iff.1 hb))
  · exact (hb.ne (Hyp.unboundedBlur d hd E hE hR hell)).elim

end UniverseBirth
