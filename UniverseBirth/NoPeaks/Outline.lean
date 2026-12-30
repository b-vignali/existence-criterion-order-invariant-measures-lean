/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.CeilingRegularity
public import UniverseBirth.Threshold.Outline
public import UniverseBirth.NoPeaks.Statement

/-!
# The criterion without peaks of the density: outline

`Mon` is an expansion in conformal coordinates whose density is nondecreasing and at most `V^{1+ξ}`. The
two statements `MonBirth` and `MonNoBirth` give `TheoremNoPeaks` (`Reduction.lean`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

/-- An expansion in conformal coordinates with a nondecreasing density `g e^v` which is at most
`e^{(1+ξ) v}`, after `η₁`. -/
structure Mon (d : ℕ) (ξ : ℝ) extends Reg d where
  cont_g : Continuous g
  lip_g : ∀ T, ∃ K : ℝ≥0, LipschitzOnWith K g (Icc η₁ T)
  mono : ∀ η η', η₁ ≤ η → η ≤ η' → v η + Real.log (g η) ≤ v η' + Real.log (g η')
  g_le : ∀ η, η₁ ≤ η → g η ≤ Real.exp (ξ * v η)

/-- **Existence**, in conformal coordinates. -/
def MonBirth (d : ℕ) (ξ : ℝ) : Prop :=
  ∀ U : Mon d ξ, U.tail U.η₁ < ∞ → BirthAt.{u} U.toReg

/-- **Nonexistence**, in conformal coordinates. -/
def MonNoBirth (d : ℕ) (ξ : ℝ) : Prop :=
  ∀ U : Mon d ξ, U.tail U.η₁ = ∞ → NoBirthAt.{u} U.toReg

/-! ### A barrier at one scale, and one step under it

The barrier is `W = e^{v - T} / M`. There is one box for all the positions, and all the quantities except
`e^T` are bounded by powers of `e^λ`, where `λ` is a small multiple of `T`. -/

/-- The time where the region starts. -/
noncomputable def Reg.start {d : ℕ} (U : Reg d) (T lam : ℝ) : ℝ := U.time (T - 3 / 2 * lam)

/-- The region: an up-set. -/
def Reg.cone {d : ℕ} (U : Reg d) (T lam ρ : ℝ) : Set (Mink d) :=
  {z | U.start T lam < z.t ∧ ‖z.x‖ < ρ + (z.t - U.start T lam)}

/-- The part of the region where the barrier is used. -/
def Reg.slab {d : ℕ} (U : Reg d) (T c lam ρ : ℝ) : Set (Mink d) :=
  U.cone T lam ρ ∩ {z | U.v z.t < T + c + 1}

/-- The logarithm of the density. -/
noncomputable def Reg.logd {d : ℕ} (U : Reg d) (t : ℝ) : ℝ := U.v t + Real.log (U.g t)

/-- **A barrier** `W = e^{v - T} / M`. Here `∂_t log W = P g` and `∇ log W = -k`. -/
structure Bar {d : ℕ} (U : Reg d) (T c lam ρ : ℝ) where
  M : Mink d → ℝ
  P : Mink d → ℝ
  k : Mink d → EuclideanSpace ℝ (Fin d)
  M_ge : ∀ z ∈ U.slab T c lam ρ, Real.exp (-(lam / 16)) ≤ M z
  M_le : ∃ B, ∀ z ∈ U.slab T c lam ρ, M z ≤ B
  deriv : ∀ z ∈ U.slab T c lam ρ, HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => M z)
    (dv (M z * ((1 - P z) * U.g z.t)) (M z • k z)) z
  P_ge : ∀ z ∈ U.slab T c lam ρ, 1 / 2 ≤ P z
  P_le : ∀ z ∈ U.slab T c lam ρ, P z ≤ 2
  k_le : ∀ z ∈ U.slab T c lam ρ, ‖k z‖ ≤ U.g z.t / 4
  /-- `P` and `k` vary fast only where the density does -/
  lipP : ∀ z ∈ U.slab T c lam ρ, ∀ w ∈ U.slab T c lam ρ,
    |P z - P w| ≤ Real.exp (lam / 8) * (‖(z - w : Mink d)‖ + |U.logd z.t - U.logd w.t|)
  lipk : ∀ z ∈ U.slab T c lam ρ, ∀ w ∈ U.slab T c lam ρ,
    ‖k z - k w‖ ≤ Real.exp (lam / 8) * (‖(z - w : Mink d)‖ + |U.logd z.t - U.logd w.t|)
  /-- the barrier is small near the side of the region -/
  side : ∀ z ∈ U.slab T c lam ρ, ρ - 2 ≤ ‖z.x‖ →
    Real.exp (U.v z.t - T) / M z ≤ Real.exp (-lam) / 16
  /-- the volume decreases along the flow of the gradient -/
  div : ∀ᵐ z : Mink d, z ∈ U.slab T c lam ρ → ∃ (α : ℝ) (G₀ a₁ : EuclideanSpace ℝ (Fin d))
    (L₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
    HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      M z * P z / (P z ^ 2 - (‖k z‖ / U.g z.1) ^ 2)) (dv α G₀) z ∧
    HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      (M z / (P z ^ 2 - (‖k z‖ / U.g z.1) ^ 2) / U.g z.1) • k z) (dV a₁ L₁) z ∧
    α + tr L₁ ≤ -(Real.exp (-(lam / 4)) * (U.g z.t * M z))

namespace Bar

variable {d : ℕ} {U : Reg d} {T c lam ρ : ℝ} (S : Bar U T c lam ρ)

/-- The barrier. -/
noncomputable def W (z : Mink d) : ℝ := Real.exp (U.v z.t - T) / S.M z

/-- The points of the region under the barrier. -/
def under : Set (Mink d) := {z | z ∈ U.cone T lam ρ ∧ U.v z.t ≤ T + c ∧ S.W z ≤ 1}

end Bar

/-- **One step under a barrier**, with the same probability as in `Stat.slab_prob`. -/
def BarStep (d : ℕ) : Prop :=
  ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ξ : ℝ, 0 < ξ → 64 * ξ ≤ κ →
  ∀ (U : Mon d ξ) (c : ℝ), 0 ≤ c → ∀ᶠ y : ℝ in atTop, ∀ T ρ : ℝ, y ≤ T → T ≤ y + 1 → 2 ≤ ρ → ρ ≤ y ^ 5 →
  ∀ (S : Bar U.toReg T c (κ * y) ρ) (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
    Pr.real {ω | Real.exp (-Real.exp (y / 4)) < badProb (X ω ∩ S.under) S.W (1 / y ^ 4)} ≤
      Real.exp (-Real.exp (y / 8))

end UniverseBirth
