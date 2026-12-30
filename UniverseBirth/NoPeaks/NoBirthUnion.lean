/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthPat
public import UniverseBirth.NoPeaks.NoBirthBigSet

/-!
# All the patterns at once
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Ce

open Sel Fu

universe u

variable {d : ℕ} {ξ : ℝ}

/-- The number of elements of the first set. -/
noncomputable def nn (A N : ℝ) : ℕ := ⌈Real.exp (N + A + 2)⌉₊

/-- What a large level satisfies. -/
structure Lg (U : Mon d ξ) (κ A K δ N : ℝ) : Prop where
  b0 : 300 ≤ N
  b1 : N ^ 2 ≤ Real.exp (N / 16)
  b3 : A + 10 ≤ κ * N / 16
  b4 : 1024 * K ≤ Real.exp (κ * N / 16)
  b5 : 2 ≤ Real.exp (κ * N) * δ
  b7 : 3 / 2 * U.g₀⁻¹ ≤ N
  b8 : U.v U.η₁ + 1 ≤ N
  bd : Real.exp ((1 - κ / 8) * N) ≤ bd U N
  cl : ((RDep.cells d (rN U N)).card : ℝ) ≤ Real.exp (N / 16)

lemma lg_ev (U : Mon d ξ) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hξ0 : 0 < ξ) (hξ : 100 * ((d : ℝ) + 1) * ξ ≤ κ) (A K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, Lg U κ A K δ N := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ex : ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∀ᶠ N : ℝ in atTop, C ≤ Real.exp (c * N) := fun c hc C =>
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (300 : ℝ), eventually_exp_big 2 (show (0 : ℝ) < 1 / 16 by norm_num),
    eventually_ge_atTop (16 * (A + 10) / κ), ex (κ / 16) (by positivity) (1024 * K), ex κ hκ0 (2 / δ),
    eventually_ge_atTop (3 / 2 * U.g₀⁻¹), eventually_ge_atTop (U.v U.η₁ + 1),
    ex (κ / 16) (by positivity) (800 * ((d : ℝ) + 1) * (12 * ((d : ℝ) + 1)) ^ d),
    eventually_exp_big 5 (show (0 : ℝ) < 1 / (100 * ((d : ℝ) + 1)) by positivity),
    eventually_ge_atTop (6200 * ((d : ℝ) + 1))] with N c0 c1 c3 c4 c5 c7 c8 c9 c10 c11
  have hh := hN_pos (U := U) (N := N)
  have hG := U.g_pos (U.time N)
  have g1 := U.g_le (U.time N) (U.le_time_iff.2 (by linarith))
  rw [U.v_time] at g1
  have hN0 : 0 < N := by linarith
  have hξN : (d : ℝ) * (ξ * N) ≤ κ * N / 100 := by
    have h1 : 0 ≤ ξ * N := by positivity
    have := mul_le_mul_of_nonneg_right hξ hN0.le
    linarith
  have hinv : (hN U N)⁻¹ ≤ 12 * ((d : ℝ) + 1) * Real.exp (ξ * N) := by
    rw [hN, inv_inv]; gcongr
  refine ⟨c0, c1.trans_eq (by congr 1; ring), ?_, c4.trans_eq (by congr 1; ring), by rwa [div_le_iff₀ hδ] at c5, c7, c8, ?_, ?_⟩
  · rw [div_le_iff₀ hκ0] at c3; linarith
  · rw [Ce.bd, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h1 : 1 ≤ hN U N ^ d * ((12 * ((d : ℝ) + 1)) ^ d * Real.exp (d * (ξ * N))) := by
      rw [Real.exp_nat_mul, ← mul_pow, ← mul_pow]
      refine one_le_pow₀ ?_
      rwa [inv_le_iff_one_le_mul₀' hh] at hinv
    have h2 : Real.exp ((1 - κ / 8) * N) * (Real.exp (κ / 16 * N) * Real.exp (d * (ξ * N))) ≤ Real.exp N := by
      simp only [← Real.exp_add]; exact Real.exp_le_exp.2 (by have : 0 < κ * N := by positivity
                                                              linarith)
    calc Real.exp ((1 - κ / 8) * N) * (800 * ((d : ℝ) + 1)) ≤ Real.exp ((1 - κ / 8) * N) * (800 * ((d : ℝ) + 1)) * (hN U N ^ d * ((12 * ((d : ℝ) + 1)) ^ d * Real.exp (d * (ξ * N)))) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = Real.exp ((1 - κ / 8) * N) * ((800 * ((d : ℝ) + 1) * (12 * ((d : ℝ) + 1)) ^ d) * Real.exp (d * (ξ * N))) * hN U N ^ d := by ring
      _ ≤ Real.exp ((1 - κ / 8) * N) * (Real.exp (κ / 16 * N) * Real.exp (d * (ξ * N))) * hN U N ^ d := by gcongr
      _ ≤ _ := by gcongr
  · rw [RDep.card_cells]
    push_cast
    have h1 : (rN U N : ℝ) ≤ (2 * (N + 2)) ^ 4 / hN U N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (2 * (N + 2)) ^ 4 ≤ 256 * N ^ 4 := by
      calc (2 * (N + 2)) ^ 4 ≤ (4 * N) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        _ = _ := by ring
    have e1 : 1 ≤ Real.exp (ξ * N) := Real.one_le_exp (by positivity)
    have h3 : 2 * (rN U N : ℝ) + 1 ≤ N ^ 5 * Real.exp (ξ * N) := by
      have h4 : (2 * (N + 2)) ^ 4 / hN U N ≤ 256 * N ^ 4 * (12 * ((d : ℝ) + 1) * Real.exp (ξ * N)) := by
        rw [div_eq_mul_inv]; gcongr
      have h5 : 1 ≤ N ^ 4 * Real.exp (ξ * N) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) e1
      have h6 : 6200 * ((d : ℝ) + 1) * (N ^ 4 * Real.exp (ξ * N)) ≤ N * (N ^ 4 * Real.exp (ξ * N)) := by gcongr
      have h7 : 0 ≤ (d : ℝ) * (N ^ 4 * Real.exp (ξ * N)) := by positivity
      calc _ ≤ 6200 * ((d : ℝ) + 1) * (N ^ 4 * Real.exp (ξ * N)) := by linarith
        _ ≤ _ := h6
        _ = _ := by ring
    have h8 : 2 * (rN U N : ℝ) + 1 ≤ Real.exp (1 / (100 * ((d : ℝ) + 1)) * N + ξ * N) := by
      rw [Real.exp_add]; exact h3.trans (by gcongr)
    refine (pow_le_pow_left₀ (by positivity) h8 d).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h9 : (d : ℝ) * (1 / (100 * ((d : ℝ) + 1)) * N) ≤ 1 / 100 * N := by
      rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hN0.le
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have : κ * N ≤ 1 / 2 * N := by gcongr
    linarith

variable {U : Mon d ξ} {κ A K δ N : ℝ}

lemma nn_bd (hA : 0 ≤ A) (hN : 0 ≤ N) : Real.exp (N + A + 2) ≤ nn A N ∧ (nn A N : ℝ) ≤ Real.exp (N + A + 3) ∧ 0 < nn A N := by
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_, Nat.ceil_pos.2 (Real.exp_pos _)⟩
  have h1 : Real.exp (N + A + 3) = Real.exp (N + A + 2) * Real.exp 1 := by rw [← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp (1 : ℝ)
  have h3 := Real.one_le_exp (show 0 ≤ N + A + 2 by linarith)
  have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (N + A + 2)).le
  linarith

lemma Lg.log (h : Lg U κ A K δ N) (hA : 0 ≤ A) (hκ : κ ≤ 1 / 2) : (Nat.log 2 (nn A N) : ℝ) + 2 ≤ 4 * N := by
  have hN := h.b0
  obtain ⟨-, h2, h3⟩ := nn_bd (N := N) hA (by linarith)
  have h4 : ((2 ^ Nat.log 2 (nn A N) : ℕ) : ℝ) ≤ nn A N := by exact_mod_cast Nat.pow_log_le_self 2 h3.ne'
  have h5 := h4.trans h2
  push_cast at h5
  have h6 : (2 : ℝ) ^ Nat.log 2 (nn A N) = Real.exp (Nat.log 2 (nn A N) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  rw [h6, Real.exp_le_exp] at h5
  have h7 := Real.log_two_gt_d9
  have h8 := mul_le_mul_of_nonneg_left h7.le (show (0 : ℝ) ≤ Nat.log 2 (nn A N) by positivity)
  have : κ * N ≤ 1 / 2 * N := by gcongr
  linarith [h.b3]

/-- The number of patterns is negligible. -/
lemma Lg.count (h : Lg U κ A K δ N) (hA : 0 ≤ A) (hκ : κ ≤ 1 / 2) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Nat.log 2 (nn A N) + 2) {c : ℕ} (hc : c ≤ (RDep.cells d (rN U N)).card) :
    x ^ c ≤ Real.exp (Real.exp (N / 8) - N) ∧ 2 * Real.exp (-Real.exp (N / 4)) * (nn A N * x ^ c) ≤ Real.exp (-N) := by
  have hN := h.b0
  have h1 := h.log hA hκ
  have hc' : (c : ℝ) ≤ Real.exp (N / 16) := le_trans (by exact_mod_cast hc) h.cl
  have h2 := h.b1
  have h3 : x ≤ Real.exp N := by
    have h4 : 4 * N ≤ N ^ 2 := by nlinarith
    exact hx.trans (h1.trans (h4.trans (h2.trans (Real.exp_le_exp.2 (by linarith)))))
  have e1 : Real.exp (N / 8) = Real.exp (N / 16) * Real.exp (N / 16) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (N / 4) = Real.exp (N / 8) * Real.exp (N / 8) := by rw [← Real.exp_add]; congr 1; ring
  have h5 : x ^ c ≤ Real.exp (N * Real.exp (N / 16)) := by
    refine (pow_le_pow_left₀ hx0 h3 c).trans ?_
    rw [← Real.exp_nat_mul, mul_comm]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hc' (by linarith))
  generalize Real.exp (N / 16) = w at *
  have h6 : 300 * N ≤ w := by nlinarith
  have h7 : N * w + N ≤ Real.exp (N / 8) := by rw [e1]; nlinarith
  refine ⟨h5.trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
  obtain ⟨-, n2, n3⟩ := nn_bd (N := N) hA (by linarith)
  have h8 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hκN : κ * N ≤ 1 / 2 * N := by gcongr
  calc 2 * Real.exp (-Real.exp (N / 4)) * (nn A N * x ^ c) ≤ Real.exp 1 * Real.exp (-Real.exp (N / 4)) * (Real.exp (N + A + 3) * Real.exp (N * w)) := by
        have : 0 ≤ x ^ c := by positivity
        gcongr
    _ = Real.exp (1 + -Real.exp (N / 4) + (N + A + 3 + N * w)) := by simp only [Real.exp_add]
    _ ≤ _ := by
      refine Real.exp_le_exp.2 ?_
      have h11 : 0 ≤ N * w := by have : 0 ≤ w := by linarith
                                 positivity
      have h9 : 3 ≤ Real.exp (N / 8) := by linarith
      have h10 : 3 * Real.exp (N / 8) ≤ Real.exp (N / 4) := by rw [e2]; gcongr
      linarith [h.b3]

variable {K₀ C₀ Cg Cp : ℝ}

set_option maxHeartbeats 800000 in
/-- **One step above all the barriers of the patterns.** -/
theorem ae_pat (hc : Cst d K₀ C₀ Cg Cp) (U : Mon d ξ) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hξ0 : 0 < ξ) (hξ : 2000 * ξ ≤ κ) (hξd : 100 * ((d : ℝ) + 1) * ξ ≤ κ)
    (hstep : ∀ᶠ y : ℝ in atTop, ∀ T ρ : ℝ, y ≤ T → T ≤ y + 1 → 2 ≤ ρ → ρ ≤ y ^ 5 →
      ∀ (S : Bar U.toReg T 0 (κ * y) ρ) (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω)
      [IsProbabilityMeasure Pr] (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
      Pr.real {ω | ∃ (Q : Set (Mink d)) (k : Mink d → ℕ) (hm : 0 < mT d (Real.exp (κ * y)))
        (hT : TopsB S (Real.exp (κ * y) * Real.exp T) (mT d (Real.exp (κ * y))) Q k),
        Real.exp (-Real.exp (y / 4)) * (topBounds hm Q k hT.mono hT.le).vol (X ω ∩ S.under ∪ Q) <
          topBad (mT d (Real.exp (κ * y))) (X ω ∩ S.under) Q k S.W (Real.exp (-(κ / 2 * y)))} ≤
        Real.exp (-Real.exp (y / 8)))
    {L E : ℝ} (hL : 3 * (d : ℝ) ≤ L) (hE : 0 < E)
    (c1 : √(110 / L) * ll E ^ 2 ≤ 1) (c2 : 40 * (110 / L) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2) (k₀ : ℕ) (c3 : 40 * (1 / (k₀ : ℝ)) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2)
    {δ A K : ℝ} (hδ : 0 < δ) (hA0 : 0 ≤ A) (hA : 2 ≤ Real.exp A * δ)
    {N : ℕ → ℝ} (hN : ∀ j : ℕ, (j : ℝ) ≤ N j) {n I : ℕ → ℕ} (hX : ∀ᶠ j in atTop, Ctx U L E k₀ (N j) (n j)) (hR : ∀ᶠ j in atTop, Rc U (N j)) (hI : ∀ j, 3 ≤ I j)
    (hfl : ∀ᶠ j in atTop, 0 ≤ Jt.fl d (ww U L E (N j) (n j)) (ss U L (N j)) (n j) (I j) ∧ Mb d L K * Jt.fl d (ww U L E (N j) (n j)) (ss U L (N j)) (n j) (I j) ≤ δ)
    {Ω : Type u} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set (Mink d)} (hP : IsPoissonProcess U.μ Pr X) :
    ∀ᵐ ω ∂Pr, ∀ᶠ j : ℕ in atTop, ∀ g, Pat U (N j) K (Nat.log 2 (nn A (N j))) g →
      ∃ S : Bar U.toReg (N j) 0 (κ * N j) (BirthM.ro (N j)), Gd U (Fq U C₀ K₀ L E (N j) k₀ (n j) (I j) δ (Qg U (N j) g) (mg U L (N j) g)) (N j) A g S ∧
        ∀ (Q : Set (Mink d)) (k : Mink d → ℕ) (hm : 0 < mT d (Real.exp (κ * N j)))
          (hT : TopsB S (Real.exp (κ * N j) * Real.exp (N j)) (mT d (Real.exp (κ * N j))) Q k),
          topBad (mT d (Real.exp (κ * N j))) (X ω ∩ S.under) Q k S.W (Real.exp (-(κ / 2 * N j))) ≤
            Real.exp (-Real.exp (N j / 4)) * (topBounds hm Q k hT.mono hT.le).vol (X ω ∩ S.under ∪ Q) := by
  classical
  have hs : Summable fun k : ℕ => Real.exp (-(k : ℝ)) := Real.summable_exp_neg_nat
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_natCast_atTop_atTop
  have key := RDep.ae_eventually_not (Pr := Pr) (S := fun j => {ω | ¬ ∀ g, Pat U (N j) K (Nat.log 2 (nn A (N j))) g →
      ∃ S : Bar U.toReg (N j) 0 (κ * N j) (BirthM.ro (N j)), Gd U (Fq U C₀ K₀ L E (N j) k₀ (n j) (I j) δ (Qg U (N j) g) (mg U L (N j) g)) (N j) A g S ∧
        ∀ (Q : Set (Mink d)) (k : Mink d → ℕ) (hm : 0 < mT d (Real.exp (κ * N j)))
          (hT : TopsB S (Real.exp (κ * N j) * Real.exp (N j)) (mT d (Real.exp (κ * N j))) Q k),
          topBad (mT d (Real.exp (κ * N j))) (X ω ∩ S.under) Q k S.W (Real.exp (-(κ / 2 * N j))) ≤
            Real.exp (-Real.exp (N j / 4)) * (topBounds hm Q k hT.mono hT.le).vol (X ω ∩ S.under ∪ Q)}) hs ?_
  · filter_upwards [key] with ω hω
    filter_upwards [hω] with j hj
    exact not_not.1 hj
  filter_upwards [hNt.eventually (lg_ev U hκ0 hκ1 hξ0 hξd A K hδ), hNt.eventually hstep, hX, hR, hfl,
    hNt.eventually (gd_ex hc U hκ0 hκ1 hξ0 hξ hL hE c1 c2 k₀ c3 hδ hA0 hA)] with j lg st hX hR hfl gd
  have hj := hN j
  have hI := hI j
  generalize N j = N at *
  generalize n j = n at *
  generalize I j = I at *
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 (nn A N) := ⟨_, rfl⟩
  let φ : (↥(RDep.cells d (rN U N)) → Fin (l + 2)) → (Fin d → ℤ) → ℕ := fun f q => if h : q ∈ RDep.cells d (rN U N) then f ⟨q, h⟩ else 0
  have hφ : ∀ g, Pat U N K l g → g ∈ Finset.univ.image φ := fun g hg => by
    refine Finset.mem_image.2 ⟨fun q => ⟨g q, Nat.lt_succ_of_le (hg.1 q)⟩, Finset.mem_univ _, ?_⟩
    funext q
    by_cases h : q ∈ RDep.cells d (rN U N)
    · simp only [φ, h, dite_true]
    · simp only [φ, h, dite_false]; exact (hg.2.1 q h).symm
  have hcard : ((Finset.univ.image φ).card : ℝ) ≤ ((l : ℝ) + 2) ^ (RDep.cells d (rN U N)).card := by
    have h1 : (Finset.univ.image φ).card ≤ (l + 2) ^ (RDep.cells d (rN U N)).card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact_mod_cast h1
  rw [← hl]
  have hN3 := lg.b0
  have hro : 2 ≤ BirthM.ro N ∧ BirthM.ro N ≤ N ^ 5 := by
    unfold BirthM.ro
    have h1 : (4 : ℝ) ≤ N ^ 2 := by nlinarith
    have h2 : N ^ 4 = N ^ 2 * N ^ 2 := by ring
    have h3 : N ^ 5 = N ^ 4 * N := by ring
    have h4 : 0 ≤ N ^ 4 := by positivity
    constructor <;> nlinarith
  have hone : ∀ g ∈ Finset.univ.image φ, Pr {ω | Pat U N K l g ∧ ¬ ∃ S : Bar U.toReg N 0 (κ * N) (BirthM.ro N), Gd U (Fq U C₀ K₀ L E N k₀ n I δ (Qg U N g) (mg U L N g)) N A g S ∧
        ∀ (Q : Set (Mink d)) (k : Mink d → ℕ) (hm : 0 < mT d (Real.exp (κ * N)))
          (hT : TopsB S (Real.exp (κ * N) * Real.exp N) (mT d (Real.exp (κ * N))) Q k),
          topBad (mT d (Real.exp (κ * N))) (X ω ∩ S.under) Q k S.W (Real.exp (-(κ / 2 * N))) ≤
            Real.exp (-Real.exp (N / 4)) * (topBounds hm Q k hT.mono hT.le).vol (X ω ∩ S.under ∪ Q)} ≤ ENNReal.ofReal (Real.exp (-Real.exp (N / 8))) := fun g _ => by
    by_cases hg : Pat U N K l g
    · obtain ⟨S, hS⟩ := gd hX hR hI (g := g) (by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (sum_mg (by linarith [hX.L0]) hR hg) hfl.1).trans hfl.2)
      have h1 := st N _ le_rfl (by linarith) hro.1 hro.2 S Ω Pr X hP
      rw [Measure.real, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le] at h1
      refine (measure_mono fun ω hω => ?_).trans h1
      obtain ⟨-, hω⟩ := hω
      push Not at hω
      obtain ⟨Q, k, hm, hT, h⟩ := hω S hS
      exact ⟨Q, k, hm, hT, h⟩
    · simp [hg]
  refine (measure_mono (t := ⋃ g ∈ Finset.univ.image φ, _) fun ω hω => ?_).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_))
  · simp only [mem_setOf_eq, not_forall] at hω
    obtain ⟨g, hg, h⟩ := hω
    exact mem_iUnion₂.2 ⟨g, hφ g hg, hg, h⟩
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hcard.trans (lg.count hA0 hκ1 (by positivity) (by rw [hl]) le_rfl).1) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)

end UniverseBirth.Ce
