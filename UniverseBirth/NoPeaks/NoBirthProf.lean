/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthGrid

/-!
# Upper bounds of the profile, and the barrier used by all the levels
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth

/-- A multiple of a barrier. -/
lemma Bar.scale {d : ℕ} {U : Reg d} {T c lam ρ : ℝ} (S : Bar U T c lam ρ) {r : ℝ} (hr : 0 < r)
    (h1 : ∀ z ∈ U.slab T c lam ρ, Real.exp (-(lam / 16)) ≤ r * S.M z)
    (h2 : ∀ z ∈ U.slab T c lam ρ, ρ - 2 ≤ ‖z.x‖ → Real.exp (U.v z.t - T) / (r * S.M z) ≤ Real.exp (-lam) / 16) :
    ∃ S' : Bar U T c lam ρ, ∀ z, S'.M z = r * S.M z :=
  ⟨{ M := fun z => r * S.M z
     P := S.P
     k := S.k
     M_ge := h1
     M_le := by
      obtain ⟨B, hB⟩ := S.M_le
      exact ⟨r * B, fun z hz => mul_le_mul_of_nonneg_left (hB z hz) hr.le⟩
     deriv := fun z hz => by
      refine ((S.deriv z hz).const_mul r).congr_fderiv ?_
      ext w <;> simp [dv] <;> ring
     P_ge := S.P_ge
     P_le := S.P_le
     k_le := S.k_le
     lipP := S.lipP
     lipk := S.lipk
     side := h2
     div := by
      filter_upwards [S.div] with z h hz
      obtain ⟨α, G₀, a₁, L₁, k1, k2, k3⟩ := h hz
      refine ⟨r * α, r • G₀, r • a₁, r • L₁, ?_, ?_, ?_⟩
      · refine ((k1.const_mul r).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv ?_
        · dsimp only; ring
        · ext w <;> simp [dv]
      · refine ((k2.const_smul r).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv ?_
        · dsimp only [Pi.smul_apply]; rw [smul_smul]; congr 1; ring
        · ext w <;> simp [dV]
      · have e : tr (r • L₁) = r * tr L₁ := by simp [tr, Finset.mul_sum]
        rw [e]
        have := mul_le_mul_of_nonneg_left k3 hr.le
        linarith }, fun _ => rfl⟩

namespace Fu

open JMix Sel Hx

variable {d : ℕ} {ξ : ℝ} {U : Mon d ξ} {L E N : ℝ} {k₀ n I : ℕ}

lemma hb_le (hE : 0 < E) (X : Ctx U L E k₀ N n) (δ : ℝ) {Q : Finset (Mink d)} {m : Mink d → ℝ} (hm : ∀ q ∈ Q, 0 < m q)
    {T : ℝ} (hT : 0 < T) (x : EuclideanSpace ℝ (Fin d)) : hb U L E N n I δ Q m (T, x) ≤ δ + 4 * (∑ q ∈ Q, m q) * T ^ (-(d : ℝ) / 2) := by
  obtain ⟨g, hg⟩ : ∃ g, g = T ^ (-(d : ℝ) / 2) := ⟨_, rfl⟩
  have g0 : 0 < g := hg ▸ Real.rpow_pos_of_pos hT _
  have h1 : ∀ y : EuclideanSpace ℝ (Fin d), Jt.G1 (ww U L E N n) (ss U L N) n I T y ≤ 4 * g := fun y => by
    unfold Jt.G1
    have h2 : ∀ ν ∈ Finset.range n, ww U L E N n ν * mix (ss U L N ν) I T y ≤ ww U L E N n ν * (2 * g) := fun ν hν => by
      have hs := ss_pos X (Finset.mem_range.1 hν)
      refine mul_le_mul_of_nonneg_left ?_ ((ww_ge hE X ν).1.trans_le (ww_ge hE X ν).2).le
      unfold mix
      have h3 : ∀ i ∈ Finset.range I, (1 / 4 : ℝ) ^ i * gauss (T + 4 ^ i * ss U L N ν) y ≤ (1 / 4 : ℝ) ^ i * g := fun i _ => by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h4 : T ≤ T + 4 ^ i * ss U L N ν := by
          have : 0 < 4 ^ i * ss U L N ν := by positivity
          linarith
        have h5 : (T + 4 ^ i * ss U L N ν) ^ (-(d : ℝ) / 2) ≤ g := by
          rw [hg]; exact Real.rpow_le_rpow_of_nonpos hT h4 (by
            have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
            linarith)
        unfold gauss
        calc _ ≤ (T + 4 ^ i * ss U L N ν) ^ (-(d : ℝ) / 2) * 1 := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (by positivity)
          _ ≤ g := by rw [mul_one]; exact h5
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ g0.le
      refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ fun _ _ => by positivity).trans ?_
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right (ww_sum hE X) (show 0 ≤ 2 * g by positivity)
    linarith
  unfold hb
  have h2 : ∑ q ∈ Q, m q * Jt.G1 (ww U L E N n) (ss U L N) n I T (x - q.x) ≤ ∑ q ∈ Q, m q * (4 * g) :=
    Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (h1 _) (hm q hq).le
  rw [← Finset.sum_mul] at h2
  rw [← hg]; change δ + ∑ q ∈ Q, m q * Jt.G1 (ww U L E N n) (ss U L N) n I T (x - q.x) ≤ _; linarith

end Fu

end UniverseBirth
