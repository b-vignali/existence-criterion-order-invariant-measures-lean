/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.CeilingStep
public import UniverseBirth.NoPeaks.BarStep

/-!
# One step under points whose labels are bounded below

The region `D` of `RCeil` is completed by finitely many points `Q` above the ceiling. The labelings of
`(X ∩ D) ∪ Q` are conditioned by `k x / m ≤ f x` for `x ∈ Q`, where `k / m` dominates the ceiling. The
labels of the points of `D` are still over the ceiling, with the same probability, for all `Q` and `k` at once.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace UniverseBirth

section Compare

variable {M : Type*} [PartialOrder M] {m m' : ℕ}

lemma Zb_congr' {S : Set M} {l s l' s' : M → ℝ} (hl : ∀ x ∈ S, l x = l' x) (hs : ∀ x ∈ S, s x = s' x) :
    Zb S l s = Zb S l' s' := by
  have : between S l s = between S l' s' := by
    ext f
    simp only [between, mem_ofPred_eq]
    refine and_congr (forall_congr' fun i => ?_) Iff.rfl
    rw [hl i i.2, hs i i.2]
  rw [Zb, Zb]; simp only [this]

open Classical in
/-- The lower bounds `k / m` on `Q`, no constraint elsewhere. -/
noncomputable def topBounds (hm : 0 < m) (Q : Set M) (k : M → ℕ) (hk : Monotone k) (hkm : ∀ x, k x + 1 ≤ m) : Bounds M m where
  lo x := if ∃ q ∈ Q, q ≤ x then k x else 0
  hi _ := m
  lo_mono x y hxy := by
    dsimp only
    split_ifs with h1 h2 h2
    · exact hk hxy
    · obtain ⟨q, hq, hqx⟩ := h1; exact absurd ⟨q, hq, hqx.trans hxy⟩ h2
    · exact Nat.zero_le _
    · exact le_rfl
  hi_mono := monotone_const
  lt x := by split_ifs; exacts [hkm x, by omega]
  le _ := le_rfl

open Classical in
/-- Lower bounds of the labels: `k / m` on `Q`, those of `b` elsewhere. -/
noncomputable def mixLo (b : Bounds M m) (Q : Set M) (k : M → ℕ) (x : M) : ℝ := if x ∈ Q then (k x : ℝ) / m else b.lo x / m
open Classical in
/-- Upper bounds of the labels: `1` on `Q`, those of `b` elsewhere. -/
noncomputable def mixHi (b : Bounds M m) (Q : Set M) (x : M) : ℝ := if x ∈ Q then 1 else b.hi x / m

/-- **Comparison** with points above. -/
theorem compareTop (b : Bounds M m) (b' : Bounds M m') {S G K O Q : Set M} (hS : S.Finite) (hQ : Q.Finite)
    (hSQ : ∀ q ∈ Q, ∀ x ∈ S, ¬ q ≤ x) (hm : 0 < m) {k : M → ℕ} (hk : Monotone k) (hkm : ∀ x, k x + 1 ≤ m)
    (hGO : Disjoint G O) (hKG : K ⊆ G) (h1 : ∀ y ∈ K, (b.hi y : ℝ) / m ≤ b'.lo y / m')
    (h2 : ∀ x ∈ O, ∀ y ∈ K, y ≤ x → (b'.hi y : ℝ) / m' ≤ b.lo x / m)
    (h3 : ∀ x ∈ Q, ∀ y ∈ S ∩ K, y ≤ x → (b'.hi y : ℝ) / m' ≤ k x / m) {R : ℝ} (hR : ((S ∪ Q).ncard : ℝ) ≤ R) :
    Zb (S ∪ Q) (mixLo b Q k) (mixHi b Q) ≤ Real.exp (b.logVol (S ∩ G) - b'.logVol (S ∩ K) +
      (S \ (O ∪ K)).ncard * Real.log (m * R)) * (topBounds hm Q k hk hkm).vol (S ∪ Q) := by
  classical
  set B := topBounds hm Q k hk hkm with hBdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : ∀ {n : ℕ} (c : Bounds M n) (x : M), (0 : ℝ) ≤ c.lo x / n ∧ (c.hi x : ℝ) / n ≤ 1 :=
    fun c x => ⟨by positivity, (div_le_one (by exact_mod_cast c.m_pos x)).2 (by exact_mod_cast c.le x)⟩
  have hf : ∀ T, (S ∩ T).Finite := fun T => hS.subset inter_subset_left
  have hnQ : ∀ x ∈ S, x ∉ Q := fun x hx hq => hSQ x hq x hx le_rfl
  have hl0 : ∀ x, 0 ≤ mixLo b Q k x := fun x => by rw [mixLo]; split_ifs <;> positivity
  have hs1 : ∀ x, mixHi b Q x ≤ 1 := fun x => by rw [mixHi]; split_ifs; exacts [le_rfl, (hle b x).2]
  have hT0 : (S ∩ O ∪ Q).Finite := (hf O).union hQ
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 = Zb (S ∩ O ∪ Q) (mixLo b Q k) (mixHi b Q) := ⟨_, rfl⟩
  have a1 : Zb (S ∪ Q) (mixLo b Q k) (mixHi b Q) ≤ b.vol (S ∩ G) * v0 := by
    refine (Zb_anti (hS.union hQ) (T := S ∩ G ∪ (S ∩ O ∪ Q)) (by intro x; simp; tauto) hl0 hs1).trans ?_
    have h := Zb_le_prod_classes ((hf G).union hT0) (fun x => decide (x ∈ S ∩ G)) (mixLo b Q k) (mixHi b Q)
    rw [Fintype.prod_bool] at h
    have e1 : (S ∩ G ∪ (S ∩ O ∪ Q)) ∩ (fun x => decide (x ∈ S ∩ G)) ⁻¹' {true} = S ∩ G := by
      ext x; simp; tauto
    have e2 : (S ∩ G ∪ (S ∩ O ∪ Q)) ∩ (fun x => decide (x ∈ S ∩ G)) ⁻¹' {false} = S ∩ O ∪ Q := by
      ext x
      have h1 : x ∈ G → x ∉ O := fun h => disjoint_left.1 hGO h
      have h2 := hnQ x
      simp; tauto
    rw [e1, e2, ← hv0, Zb_congr' (S := S ∩ G) (l' := fun x => (b.lo x : ℝ) / m) (s' := fun x => (b.hi x : ℝ) / m)
      (fun x hx => by rw [mixLo, ite_eq_right (hnQ x hx.1)]) (fun x hx => by rw [mixHi, ite_eq_right (hnQ x hx.1)])] at h
    exact h
  have a2 : b'.vol (S ∩ K) * v0 ≤ B.vol (S ∩ (O ∪ K) ∪ Q) := by
    have h := prod_classes_le_Zb ((hf (O ∪ K)).union hQ) (fun x => decide (x ∈ S ∩ K))
      (l := fun x => (B.lo x : ℝ) / m) (s := fun x => (B.hi x : ℝ) / m)
      (l' := fun j x => cond j ((b'.lo x : ℝ) / m') (mixLo b Q k x))
      (s' := fun j x => cond j ((b'.hi x : ℝ) / m') (mixHi b Q x)) (fun x hx => ?_) (fun x _ => ?_) ?_
    · rw [Fintype.prod_bool] at h
      have e1 : (S ∩ (O ∪ K) ∪ Q) ∩ (fun x => decide (x ∈ S ∩ K)) ⁻¹' {true} = S ∩ K := by
        ext x; simp; tauto
      have e2 : (S ∩ (O ∪ K) ∪ Q) ∩ (fun x => decide (x ∈ S ∩ K)) ⁻¹' {false} = S ∩ O ∪ Q := by
        ext x
        have h1 : x ∈ O → x ∉ K := fun h h' => disjoint_left.1 hGO (hKG h') h
        have h2 := hnQ x
        simp; tauto
      rw [e1, e2] at h
      rw [hv0]; exact h
    · have hB0 : x ∈ S → B.lo x = 0 := fun hxS => ite_eq_right fun ⟨q, hq, hqx⟩ => hSQ q hq x hxS hqx
      by_cases hxK : x ∈ S ∩ K
      · simp only [hxK, decide_true, cond_true, hB0 hxK.1, Nat.cast_zero, zero_div]; exact (hle b' x).1
      · simp only [hxK, decide_false, cond_false]
        rcases hx with hx | hx
        · rw [hB0 hx.1]; simpa using hl0 x
        · have : B.lo x = k x := ite_eq_left ⟨x, hx, le_rfl⟩
          rw [this, mixLo, ite_eq_left hx]
    · have : (B.hi x : ℝ) / m = 1 := div_self hm0.ne'
      rw [this]
      by_cases hxK : x ∈ S ∩ K
      · simp only [hxK, decide_true, cond_true]; exact (hle b' x).2
      · simp only [hxK, decide_false, cond_false]; exact hs1 x
    · intro x hx y hy hxy hne
      by_cases hxK : x ∈ S ∩ K <;> by_cases hyK : y ∈ S ∩ K
      · exact absurd (by simp only [hxK, hyK]) hne
      · simp only [hxK, hyK, decide_true, decide_false, cond_true, cond_false]
        by_cases hyQ : y ∈ Q
        · rw [mixLo, ite_eq_left hyQ]; exact h3 y hyQ x hxK hxy
        · rw [mixLo, ite_eq_right hyQ]
          rcases hy with hy | hy
          · rcases hy.2 with h | h
            · exact h2 y h x hxK.2 hxy
            · exact absurd ⟨hy.1, h⟩ hyK
          · exact absurd hy hyQ
      · simp only [hxK, hyK, decide_true, decide_false, cond_true, cond_false]
        have hxQ : x ∉ Q := fun h => hSQ x h y hyK.1 hxy
        rw [mixHi, ite_eq_right hxQ]
        refine le_trans ?_ (h1 y hyK.2)
        gcongr; exact b.hi_mono hxy
      · exact absurd (by simp only [hxK, hyK]) hne
  have p1 := b.vol_pos (hf G)
  have p3 := b'.vol_pos (hf K)
  have hF : (S ∩ (O ∪ K) ∪ Q).Finite := (hf _).union hQ
  have hu : S ∩ (O ∪ K) ∪ Q ∪ S \ (O ∪ K) = S ∪ Q := by
    ext x; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
  have l3 := B.logVol_union hF (hS.subset sdiff_subset : (S \ (O ∪ K)).Finite) (R := R) (by rw [hu]; exact hR) hm
  rw [hu] at l3
  have p5 := B.vol_pos hF
  have p6 := B.vol_pos (hS.union hQ)
  have l4 : B.vol (S ∩ (O ∪ K) ∪ Q) ≤ Real.exp ((S \ (O ∪ K)).ncard * Real.log (m * R)) * B.vol (S ∪ Q) := by
    rw [← Real.log_le_log_iff p5 (by positivity), Real.log_mul (Real.exp_pos _).ne' p6.ne', Real.log_exp]
    change B.logVol _ ≤ _ + B.logVol _
    linarith
  have e : Real.exp (b.logVol (S ∩ G) - b'.logVol (S ∩ K) + (S \ (O ∪ K)).ncard * Real.log (m * R)) =
      b.vol (S ∩ G) / b'.vol (S ∩ K) * Real.exp ((S \ (O ∪ K)).ncard * Real.log (m * R)) := by
    rw [Real.exp_add, Real.exp_sub, Bounds.logVol, Bounds.logVol, Real.exp_log p1, Real.exp_log p3]
  rw [e, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ p3]
  calc _ ≤ b.vol (S ∩ G) * v0 * b'.vol (S ∩ K) := mul_le_mul_of_nonneg_right a1 p3.le
    _ = b.vol (S ∩ G) * (b'.vol (S ∩ K) * v0) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (a2.trans l4) p1.le

end Compare

open Mink

variable {d : ℕ}

open Classical in
/-- The volume of the labelings that are over `k / m` on `Q` and go under `U - g` somewhere in `S`. -/
noncomputable def topBad {M : Type*} [PartialOrder M] (m : ℕ) (S Q : Set M) (k : M → ℕ) (U : M → ℝ) (g : ℝ) : ℝ :=
  if h : (S ∪ Q).Finite then haveI := h.fintype
    (volume {f ∈ labelings (S ∪ Q) 0 1 | (∀ x : (S ∪ Q : Set M), x.1 ∈ Q → (k x : ℝ) / m ≤ f x) ∧ ∃ x : (S ∪ Q : Set M), x.1 ∈ S ∧ f x + g ≤ U x}).toReal else 0

namespace Setup

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {Ω' : Type*} [MeasurableSpace Ω'] {Pr' : Measure Ω'} [IsProbabilityMeasure Pr']

/-- All the errors. -/
noncomputable def errT (s : Setup d) (Rr h : ℝ) : ℝ :=
  s.errMean + 10 * h * Real.log (s.m * (2 * Rr)) + 10 * h * Real.log (s.m' * (2 * Rr)) +
    (2 * s.ϱ₁ * (s.bandVol + s.lostVol) + h) * Real.log (s.m * (3 * Rr))

/-- The points above, and their lower bounds. -/
structure Tops (s : Setup d) (Rr : ℝ) (Q : Set (Mink d)) (k : Mink d → ℕ) : Prop where
  fin : Q.Finite
  sub : Q ⊆ s.𝒯
  card : (Q.ncard : ℝ) ≤ Rr
  mono : Monotone k
  le : ∀ x, k x + 1 ≤ s.m
  dom : ∀ x ∈ Q, ∀ y ∈ s.D, y ≤ x → s.U y - s.e₀ ≤ (k x : ℝ) / s.m

/-- **One code, with a large probability**, for all the points above at once. -/
theorem Means.likelyTop {s : Setup d} [NullSingletonClass s.μ] {b : Bounds (Mink d) s.m} (hb : Fine s b)
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess s.μ Pr X) {e : ℝ} {b' : Bounds (Mink d) s.m'}
    {G K W : Set (Mink d)} (H : s.Means b Pr X e b' G K W) {Rr h : ℝ} (hm : 0 < s.m)
    (hDf : s.μ s.D < ∞) (hR : (s.μ s.D).toReal ≤ Rr) (hR2 : 2 ≤ Rr) (hh : 1 ≤ h) (hhR : h ≤ Rr)
    (hp : 4 * Real.exp (-(h ^ 2 / (4 * Rr))) * (1300 * (s.m : ℝ) ^ 2 * Rr ^ 4) ≤ 1)
    (hp' : 4 * Real.exp (-(h ^ 2 / (4 * Rr))) * (1300 * (s.m' : ℝ) ^ 2 * Rr ^ 4) ≤ 1)
    (hBV : 0 ≤ s.bandVol + s.lostVol) :
    Pr.real {ω | ∃ (Q : Set (Mink d)) (k : Mink d → ℕ) (hT : s.Tops Rr Q k),
      Real.exp (-(s.γ * ∫ v, deficit b s.U s.𝒯 e v) + s.errT Rr h) * (topBounds hm Q k hT.mono hT.le).vol (X ω ∩ s.D ∪ Q) <
      Zb (X ω ∩ s.D ∪ Q) (mixLo b Q k) (mixHi b Q)} ≤ 12 * Real.exp (-(h ^ 2 / (4 * Rr))) := by
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast b.m_pos 0
  have hm1' : (1 : ℝ) ≤ s.m' := by exact_mod_cast b'.m_pos 0
  have hϱ₁ := s.nice.ϱ₁_pos
  have hGf : s.μ G < ∞ := (measure_mono H.G_sub).trans_lt hDf
  have hKf : s.μ K < ∞ := (measure_mono H.K_sub).trans_lt hGf
  have hWD := H.W_sub.trans inter_subset_left
  have hWf : s.μ W < ∞ := (measure_mono hWD).trans_lt hDf
  have le1 : ∀ {E : Set (Mink d)}, E ⊆ s.D → (s.μ E).toReal ≤ Rr := fun h =>
    (ENNReal.toReal_mono hDf.ne (measure_mono h)).trans hR
  have c1 := ((b.slowlyVarying measurableSet_le' hb.lo_meas hb.hi_meas).concentration hm1 hX H.G_meas
    hGf (le1 H.G_sub) hR2 hh hhR hp).2
  have c2 := ((b'.slowlyVarying measurableSet_le' H.lo_meas H.hi_meas).concentration hm1' hX H.K_meas
    hKf (le1 (H.K_sub.trans H.G_sub)) hR2 hh hhR hp').2
  have c3 := count_tail hX s.measD hDf hR hR (by linarith) hhR (by linarith)
  have hWm : (s.μ W).toReal ≤ 2 * s.ϱ₁ * (s.bandVol + s.lostVol) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (s.hμA W (H.W_sub.trans inter_subset_right) H.W_meas).trans ?_
    rw [ENNReal.ofReal_mul (show 0 ≤ 2 * s.ϱ₁ by positivity)]
    exact mul_le_mul_right H.W_vol _
  have c4 := count_tail hX H.W_meas hWf hWm (le1 hWD) (by linarith : 0 ≤ h) hhR (by linarith)
  set E1 := {ω | 10 * h * Real.log (s.m * (2 * Rr)) ≤
    |b.logVol (X ω ∩ G) - ∫ ω', b.logVol (X ω' ∩ G) ∂Pr|}
  set E2 := {ω | 10 * h * Real.log (s.m' * (2 * Rr)) ≤
    |b'.logVol (X ω ∩ K) - ∫ ω', b'.logVol (X ω' ∩ K) ∂Pr|}
  set E3 := {ω | Rr + h ≤ ((X ω ∩ s.D).ncard : ℝ)}
  set E4 := {ω | 2 * s.ϱ₁ * (s.bandVol + s.lostVol) + h ≤ ((X ω ∩ W).ncard : ℝ)}
  set E5 := {ω | ¬ (X ω ∩ s.D).Finite}
  have c5 : Pr.real E5 = 0 := by
    rw [Measure.real, show Pr E5 = 0 from ae_iff.1 (hX.ae_finite s.measD hDf)]; rfl
  refine (measureReal_mono (s₂ := E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) fun ω hω => ?_).trans ?_
  · by_contra hne
    simp only [mem_union, not_or] at hne
    obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hne
    obtain ⟨Q, k, hT, hω⟩ := hω
    refine absurd hω (not_lt.2 ?_)
    have n5 : (X ω ∩ s.D).Finite := not_not.1 n5
    simp only [E1, mem_ofPred_eq, not_le] at n1
    simp only [E2, mem_ofPred_eq, not_le] at n2
    replace n1 := (abs_lt.1 n1).2
    replace n2 := (abs_lt.1 n2).1
    have n3 : ((X ω ∩ s.D ∪ Q).ncard : ℝ) ≤ 3 * Rr := by
      have h1 : ((X ω ∩ s.D).ncard : ℝ) < Rr + h := not_le.1 n3
      have h2 : ((X ω ∩ s.D ∪ Q).ncard : ℝ) ≤ (X ω ∩ s.D).ncard + Q.ncard := by exact_mod_cast ncard_union_le _ _
      linarith [hT.card]
    have n4 : ((X ω ∩ W).ncard : ℝ) ≤ 2 * s.ϱ₁ * (s.bandVol + s.lostVol) + h := (not_le.1 n4).le
    have hcmp := compareTop b b' (S := X ω ∩ s.D) (G := G) (K := K)
      (O := {v | s.U v - e ≤ b.lo v / s.m}) n5 hT.fin
      (fun q hq x hx hqx => disjoint_left.1 s.D_disj hx.2 (s.upper𝒯 hqx (hT.sub hq))) hm hT.mono hT.le
      (disjoint_left.2 fun y hy hyO => by
        have h1 := H.good y hy
        have h2 : (b.lo y : ℝ) / s.m ≤ b.hi y / s.m := by
          gcongr; exact_mod_cast (by have := b.lt y; omega)
        have h3 : s.U y - e ≤ b.lo y / s.m := hyO
        linarith [s.ω_pos])
      H.K_sub (fun y hy => (H.good y (H.K_sub hy)).le.trans (H.low y hy))
      (fun x hx y hy hyx => (H.high y hy).trans ((sub_le_sub_right (s.monoU hyx) e).trans hx))
      (fun x hx y hy hyx => (H.high y hy.2).trans (le_trans (by linarith [H.e_ge]) (hT.dom x hx y hy.1.2 hyx))) n3
    have e1 : ∀ {E : Set (Mink d)}, E ⊆ s.D → X ω ∩ s.D ∩ E = X ω ∩ E := fun h => by
      rw [inter_assoc, inter_eq_right.2 h]
    rw [e1 H.G_sub, e1 (H.K_sub.trans H.G_sub)] at hcmp
    have e2 : ((X ω ∩ s.D) \ ({v | s.U v - e ≤ b.lo v / s.m} ∪ K)).ncard ≤ (X ω ∩ W).ncard := by
      refine ncard_le_ncard ?_ (n5.subset (inter_subset_inter_right _ hWD))
      rintro v ⟨⟨hv1, hv2⟩, hv3⟩
      refine ⟨hv1, ?_⟩
      rcases H.cover v hv2 with h | h | h
      · exact h
      · exact absurd (Or.inr h) hv3
      · exact absurd (Or.inl h) hv3
    have hlog : 0 ≤ Real.log (s.m * (3 * Rr)) := Real.log_nonneg (by nlinarith)
    have e3 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ).2 e2).trans n4) hlog
    refine hcmp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Zb_nonneg _ _ _))
    rw [errT]
    have := H.mean
    linarith
  have u1 := measureReal_union_le (μ := Pr) (E1 ∪ E2 ∪ E3 ∪ E4) E5
  have u2 := measureReal_union_le (μ := Pr) (E1 ∪ E2 ∪ E3) E4
  have u3 := measureReal_union_le (μ := Pr) (E1 ∪ E2) E3
  have u4 := measureReal_union_le (μ := Pr) E1 E2
  linarith

/-- **One step, at one scale**, for all the points above at once. -/
theorem one_stepTop (s : Setup d) [NullSingletonClass s.μ] [NeZero s.m]
    {X : Ω → Set (Mink d)} (hX : IsPoissonProcess s.μ Pr X)
    {P' : Ω' → Set (Mink d)} (hP' : IsPoissonProcess volume Pr' P')
    (hLb : ∀ c ∈ s.N, -s.L ≤ Real.log (s.σ c * (dil d ((1 + s.η) * s.ϱ c) * s.T)) +
      (∫ ω, Real.log (Z (P' ω ∩ box s.T s.ℓ)) ∂Pr') / (s.T * s.ℓ ^ d))
    {Rr h : ℝ} (hDf : s.μ s.D < ∞) (hR : (s.μ s.D).toReal ≤ Rr) (hR2 : 2 ≤ Rr) (hh : 1 ≤ h)
    (hhR : h ≤ Rr)
    (hp : 4 * Real.exp (-(h ^ 2 / (4 * Rr))) * (1300 * (s.m : ℝ) ^ 2 * Rr ^ 4) ≤ 1)
    (hp' : 4 * Real.exp (-(h ^ 2 / (4 * Rr))) * (1300 * (s.m' : ℝ) ^ 2 * Rr ^ 4) ≤ 1)
    (Gd : Finset (Mink d)) (hG : ∀ z ∈ s.N, ∃ p ∈ Gd, z ≤ p ∧ p ≤ z + time s.k)
    {g₀ : ℝ} (hg₀ : s.e₀ + s.n * s.ω + s.ωβ + 1 / s.m ≤ g₀ / 2) :
    Pr.real {ω | ∃ (Q : Set (Mink d)) (k : Mink d → ℕ) (hT : s.Tops Rr Q k), (s.m : ℝ) ^ Gd.card *
        Real.exp (-(s.γ * (g₀ / 2 * s.β ^ (d + 1))) + s.errT Rr h) *
          (topBounds (NeZero.pos s.m) Q k hT.mono hT.le).vol (X ω ∩ s.D ∪ Q) < topBad s.m (X ω ∩ s.D) Q k s.U g₀} ≤
      (s.m : ℝ) ^ Gd.card * (12 * Real.exp (-(h ^ 2 / (4 * Rr)))) := by
  classical
  have hm := NeZero.pos s.m
  have hm0 : (0 : ℝ) < s.m := by exact_mod_cast hm
  have hfine : ∀ c : Code s.m Gd s.𝒯, Fine s c.bounds := fun c =>
    ⟨c.measurable_lo, c.measurable_hi, fun z hz => (c.fine (hG z hz) s.upper𝒯).1,
      fun z hz => (c.fine (hG z hz) s.upper𝒯).2⟩
  choose e b' G K W H using fun c : Code s.m Gd s.𝒯 =>
    s.exists_means c.bounds (hfine c) hX hP' hLb
  let E : Code s.m Gd s.𝒯 → Set Ω := fun c => {ω | ∃ (Q : Set (Mink d)) (k : Mink d → ℕ) (hT : s.Tops Rr Q k),
      Real.exp (-(s.γ * ∫ v, deficit c.bounds s.U s.𝒯 (e c) v) + s.errT Rr h) *
        (topBounds hm Q k hT.mono hT.le).vol (X ω ∩ s.D ∪ Q) <
      Zb (X ω ∩ s.D ∪ Q) (mixLo c.bounds Q k) (mixHi c.bounds Q)}
  have hE : ∀ c, Pr.real (E c) ≤ 12 * Real.exp (-(h ^ 2 / (4 * Rr))) := fun c =>
    (H c).likelyTop (hfine c) hX hm hDf hR hR2 hh hhR hp hp'
      (add_nonneg s.bandVol_nonneg s.lostVol_nonneg)
  refine (measureReal_mono (s₂ := ⋃ c, E c) fun ω hω => ?_).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun c _ => hE c).trans ?_))
  · by_contra hne
    simp only [mem_iUnion, not_exists] at hne
    obtain ⟨Q, k, hT, hω⟩ := hω
    refine absurd hω (not_lt.2 ?_)
    set q := Real.exp (-(s.γ * (g₀ / 2 * s.β ^ (d + 1))) + s.errT Rr h)
    set S := X ω ∩ s.D with hS
    set v := (topBounds hm Q k hT.mono hT.le).vol (S ∪ Q)
    have hv : 0 ≤ v := (Zb_nonneg _ _ _)
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    rw [topBad]
    split_ifs with hSf
    swap; · positivity
    letI := hSf.fintype
    have hSf' : S.Finite := hSf.subset subset_union_left
    have hq : ∀ c : Code s.m Gd s.𝒯, (∃ x ∈ S, (c.bounds.lo x : ℝ) / s.m + g₀ ≤ s.U x) →
        volume (between (S ∪ Q) (mixLo c.bounds Q k) (mixHi c.bounds Q)) ≤ ENNReal.ofReal (q * v) := by
      rintro c ⟨x, hx, hbx⟩
      rw [← ofReal_Zb]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hne c
      simp only [E, mem_ofPred_eq, not_exists, not_lt] at h1
      have h2 := s.deficit_ge (hfine c) hx.2 hbx (H c).e_ge (by linarith [(H c).e_le])
      have h3 := mul_le_mul_of_nonneg_left h2 s.γ_nonneg
      exact (h1 Q k hT).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hv)
    have hcov : {f ∈ labelings (S ∪ Q) 0 1 | (∀ x : (S ∪ Q : Set (Mink d)), x.1 ∈ Q → (k x : ℝ) / s.m ≤ f x) ∧ ∃ x : (S ∪ Q : Set (Mink d)), x.1 ∈ S ∧ f x + g₀ ≤ s.U x} ⊆
        ⋃ c ∈ Finset.univ.filter fun c : Code s.m Gd s.𝒯 => ∃ x ∈ S, (c.bounds.lo x : ℝ) / s.m + g₀ ≤ s.U x,
        between (S ∪ Q) (mixLo c.bounds Q k) (mixHi c.bounds Q) := by
      rintro f ⟨hf, hfQ, x, hxS, hx⟩
      obtain ⟨c, hc⟩ := exists_code (m := s.m) Gd s.upper𝒯 hSf'
        (fun x hx => disjoint_left.1 s.D_disj hx.2) (f := fun x => f ⟨x, Or.inl x.2⟩)
        ⟨fun i => hf.1 _, fun i j hij => hf.2 _ _ hij⟩
      refine mem_iUnion₂.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hxS, ?_⟩, fun i => ?_, hf.2⟩
      · have := (hc.1 ⟨x, hxS⟩).1
        have e : f ⟨x, Or.inl hxS⟩ = f x := rfl
        simp only at this
        linarith
      · by_cases hi : i.1 ∈ Q
        · rw [mixLo, mixHi, ite_eq_left hi, ite_eq_left hi]
          exact ⟨hfQ i hi, by simpa using (hf.1 i).2⟩
        · rw [mixLo, mixHi, ite_eq_right hi, ite_eq_right hi]
          exact hc.1 ⟨i, i.2.resolve_right hi⟩
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun c hc => hq c (Finset.mem_filter.1 hc).2).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_code_le Gd s.𝒯)
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast card_code_le Gd s.𝒯

end Setup

namespace RCeil

variable {C Λ n : ℝ} {c : ℤ}

/-- The conclusion, with twice the errors. -/
lemma final_leT {q E Nc : ℝ} {F : ℤ} (H : Num d C Λ n c) (hq4 : q ^ 4 = n) (hq1 : 2000 ≤ q)
    (hqb : ∀ b : ℤ, b ≤ F + 4 → Λ ^ b ≤ q) (hF1 : 6 * (d : ℤ) + 100 ≤ F) (hc : c = 6 * d + 31)
    (hN : Nc ≤ Real.exp q) (herr : E ≤ 2 * (n * Λ ^ (18 - c) + q ^ 3 * Λ ^ (3 : ℤ))) (hq2 : q ^ 2 = √n) :
    Nc * Real.exp (-(n * Λ ^ (-3 : ℤ) * (1 / Λ / 2 * (Λ ^ (-6 : ℤ)) ^ (d + 1))) + E) ≤
      Real.exp (-√n) := by
  have hP := H.P_pos
  have hn0 := H.n_pos
  have hq0 : 0 ≤ q := by linarith
  have e1 : n * Λ ^ (-3 : ℤ) * (1 / Λ / 2 * (Λ ^ (-6 : ℤ)) ^ (d + 1)) = n * Λ ^ (-10 - 6 * (d : ℤ)) / 2 := by
    have : (Λ ^ (-6 : ℤ)) ^ (d + 1) = Λ ^ (-6 * ((d : ℤ) + 1)) := by
      rw [← zpow_natCast, ← zpow_mul]; push_cast; rfl
    rw [this, one_div, ← zpow_neg_one]
    calc _ = n * (Λ ^ (-3 : ℤ) * Λ ^ (-1 : ℤ) * Λ ^ (-6 * ((d : ℤ) + 1))) / 2 := by ring
      _ = _ := by rw [H.mul, H.mul]; congr 3; ring
  have e2 : n * Λ ^ (18 - c) ≤ n * Λ ^ (-12 - 6 * (d : ℤ)) := by
    gcongr ?_ * ?_; exact H.le (by omega)
  have e3 : q ^ 3 * Λ ^ (3 : ℤ) ≤ n * Λ ^ (-12 - 6 * (d : ℤ)) := by
    have h1 := hqb (15 + 6 * d) (by omega)
    have h2 : q * Λ ^ (-12 - 6 * (d : ℤ)) ≥ Λ ^ (3 : ℤ) := by
      calc Λ ^ (3 : ℤ) = Λ ^ (15 + 6 * (d : ℤ)) * Λ ^ (-12 - 6 * (d : ℤ)) := by
            rw [H.mul]; congr 1; ring
        _ ≤ _ := by gcongr; exact (hP _).le
    calc _ ≤ q ^ 3 * (q * Λ ^ (-12 - 6 * (d : ℤ))) := by gcongr
      _ = q ^ 4 * Λ ^ (-12 - 6 * (d : ℤ)) := by ring
      _ = _ := by rw [hq4]
  have e4 : 16 * (n * Λ ^ (-12 - 6 * (d : ℤ))) ≤ n * Λ ^ (-10 - 6 * (d : ℤ)) := by
    have := mul_le_mul_of_nonneg_left (H.const2 (k := 16) (by norm_num)
      (show -12 - 6 * (d : ℤ) + 1 ≤ -10 - 6 * d by omega)) hn0.le
    linarith
  have e5 : q ^ 3 ≤ n * Λ ^ (-12 - 6 * (d : ℤ)) := by
    refine le_trans ?_ e3
    have : (1 : ℝ) ≤ Λ ^ (3 : ℤ) := by simpa using H.le (show (0 : ℤ) ≤ 3 by norm_num)
    exact le_mul_of_one_le_right (by positivity) this
  have e6 : q + q ^ 2 ≤ q ^ 3 := by nlinarith [sq_nonneg q]
  rw [e1]
  calc _ ≤ Real.exp q * Real.exp (-(n * Λ ^ (-10 - 6 * (d : ℤ)) / 2) + E) := by
        gcongr
    _ = Real.exp (q + (-(n * Λ ^ (-10 - 6 * (d : ℤ)) / 2) + E)) := by
        rw [Real.exp_add q]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [← hq2]
        have hA : 0 < n * Λ ^ (-12 - 6 * (d : ℤ)) := mul_pos hn0 (hP _)
        linarith

/-- **All the errors.** -/
lemma errT_le (S : RCeil d Λ n) (H : Num d C Λ n c) {χ : Mink d → ℝ} {χ' : Mink d → Mink d →L[ℝ] ℝ}
  (hχ : Template (Λ ^ (-4 * c)) (Λ ^ (-5 * c)) (Λ ^ (1 + 10 * c)) χ χ')
  (hm : (1 - Λ ^ (1 - c)) * (Λ ^ (-4 * c)) ^ (d + 1) ≤ ∫ v, χ v) {h : ℝ} (hh : 0 ≤ h) (hlog : (14 * c + 5) * Real.log Λ ≤ Λ)
    (hlogn : Real.log n ≤ Λ) (hn1 : 1 ≤ n) :
    (S.setup H hχ hm).errT (Λ * n) h ≤ 2 * (n * Λ ^ (18 - c) + h * Λ ^ (3 : ℤ)) := by
  have h0 := S.err_le H hχ hm hh hlog hlogn hn1
  have hc := H.hc
  have hΛ := H.pos
  have hn := H.n_pos
  have hP := H.P_pos
  have hΛ1 : 1 ≤ Λ := by linarith [H.hΛ]
  have hl0 : 0 ≤ Real.log Λ := Real.log_nonneg hΛ1
  have hmb := m_bounds H
  have hm0 : (0 : ℝ) < ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.ceil_pos.2 (hP _)
  have hb0 := (S.setup H hχ hm).bandVol_nonneg
  have hl0' := (S.setup H hχ hm).lostVol_nonneg
  have hb := S.bandVol_le H hχ hm
  have hl := S.lostVol_le H hχ hm
  have e : Real.log (((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) * (3 * (Λ * n))) =
      Real.log (((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) * (3 / 2)) + Real.log (2 * (Λ * n)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
  have k1 : Real.log (((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) * (3 / 2)) ≤ Λ ^ (1 : ℤ) := by
    have h1 : ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) * (3 / 2) ≤ Λ ^ (14 * c + 2) := by
      have h2 := H.const2 (k := 2) (by norm_num) (show 14 * c + 1 + 1 ≤ 14 * c + 2 by omega)
      have := hmb.2
      have := hP (14 * c + 1)
      linarith
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_zpow, zpow_one]; push_cast
    exact le_trans (by gcongr; norm_num) hlog
  have t : 2 * (Λ * n) * ((S.setup H hχ hm).bandVol + (S.setup H hχ hm).lostVol) * Λ ^ (1 : ℤ) ≤ n * Λ ^ (18 - c) := by
    have u1 : Λ ^ (8 - 4 * c) ≤ Λ ^ (2 - c) := H.le (by omega)
    calc _ ≤ 2 * (Λ * n) * (2 * Λ ^ (2 - c)) * Λ ^ (1 : ℤ) := by gcongr; linarith
      _ = n * (4 * (Λ ^ (1 : ℤ) * Λ ^ (2 - c) * Λ ^ (1 : ℤ))) := by rw [zpow_one]; ring
      _ = n * (4 * Λ ^ (4 - c)) := by rw [H.mul, H.mul]; congr 3; ring
      _ ≤ _ := by gcongr; exact H.const2 (by norm_num) (by omega)
  have t2 := mul_le_mul_of_nonneg_left (H.le (show (1 : ℤ) ≤ 3 by norm_num)) hh
  have t3 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 2 * (Λ * n) * ((S.setup H hχ hm).bandVol + (S.setup H hχ hm).lostVol) + h)
  have e2 : (S.setup H hχ hm).errT (Λ * n) h = (S.setup H hχ hm).err (Λ * n) h +
      (2 * (Λ * n) * ((S.setup H hχ hm).bandVol + (S.setup H hχ hm).lostVol) + h) * Real.log (((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) * (3 / 2)) := by
    change (S.setup H hχ hm).errMean + 10 * h * Real.log (((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) * (2 * (Λ * n))) +
      10 * h * Real.log (((⌈8 / Λ ^ (4 - 4 * c)⌉₊ : ℕ) : ℝ) * (2 * (Λ * n))) +
      (2 * (Λ * n) * ((S.setup H hχ hm).bandVol + (S.setup H hχ hm).lostVol) + h) * Real.log (((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) * (3 * (Λ * n))) =
      ((S.setup H hχ hm).errMean + 10 * h * Real.log (((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) * (2 * (Λ * n))) +
      10 * h * Real.log (((⌈8 / Λ ^ (4 - 4 * c)⌉₊ : ℕ) : ℝ) * (2 * (Λ * n))) +
      (2 * (Λ * n) * ((S.setup H hχ hm).bandVol + (S.setup H hχ hm).lostVol) + h) * Real.log (2 * (Λ * n))) + _
    rw [e]; ring
  rw [e2]
  linarith

end RCeil

/-- The common denominator of the lower bounds. -/
noncomputable def mT (d : ℕ) (Λ : ℝ) : ℕ := ⌈Λ ^ (14 * (6 * (d : ℤ) + 31))⌉₊

/-- The points above a ceiling, and their lower bounds. -/
structure TopsC {Λ n : ℝ} (S : RCeil d Λ n) (m : ℕ) (Q : Set (Mink d)) (k : Mink d → ℕ) : Prop where
  fin : Q.Finite
  sub : Q ⊆ S.𝒯
  card : (Q.ncard : ℝ) ≤ Λ * n
  mono : Monotone k
  le : ∀ x, k x + 1 ≤ m
  dom : ∀ x ∈ Q, ∀ y ∈ S.D, y ≤ x → S.U y ≤ (k x : ℝ) / m

open RCeil in
/-- **One step, rough form**, for all the points above at once. -/
theorem rceil_stepTop (d : ℕ) : ∃ (Λ₀ : ℝ) (a : ℕ), ∀ Λ n : ℝ, Λ₀ ≤ Λ → Λ ^ a ≤ n → Real.log n ≤ Λ →
    ∀ (S : RCeil d Λ n) (Ω : Type*) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
      (X : Ω → Set (Mink d)) [NullSingletonClass S.μ], IsPoissonProcess S.μ Pr X →
      Pr.real {ω | ∃ (Q : Set (Mink d)) (k : Mink d → ℕ) (hm : 0 < mT d Λ) (hT : TopsC S (mT d Λ) Q k),
        Real.exp (-√n) * (topBounds hm Q k hT.mono hT.le).vol (X ω ∩ S.D ∪ Q) < topBad (mT d Λ) (X ω ∩ S.D) Q k S.U (1 / Λ)} ≤
          Real.exp (-√√n) := by
  obtain ⟨C, hC, hT⟩ := exists_template' d
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = 6 * d + 31 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℤ, F = (14 * c + 4) * (d + 1) + 1 := ⟨_, rfl⟩
  have hd0 : (0 : ℤ) ≤ d := by positivity
  have hF1 : 6 * (d : ℤ) + 100 ≤ F := by
    have h1 := mul_nonneg hd0 hd0
    have h2 : F = 84 * (d * d) + 522 * d + 439 := by rw [hF, hc]; ring
    omega
  have hF2 : 13 * c * (d + 1) ≤ F := by
    have h1 := mul_nonneg hd0 hd0
    have h2 : F - 13 * c * (d + 1) = 6 * (d * d) + 41 * d + 36 := by rw [hF, hc]; ring
    omega
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℕ, (a₀ : ℤ) = F + 4 := ⟨(F + 4).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hlim : ∀ᶠ Λ : ℝ in atTop, (14 * (c : ℝ) + 5) * Real.log Λ ≤ Λ := by
    have h1 := (Real.isLittleO_log_id_atTop.const_mul_left (14 * (c : ℝ) + 5)).bound one_pos
    filter_upwards [h1, eventually_ge_atTop 0] with x hx hx0
    simpa [abs_of_nonneg hx0] using (le_abs_self _).trans hx
  obtain ⟨Λ₁, hΛ₁⟩ := eventually_atTop.1 hlim
  refine ⟨max (max Λ₁ 2000) (max C (max (8 * (d + 2)) ((4 * (d + 2)) ^ (d + 1)))), 4 * a₀, ?_⟩
  intro Λ n hΛ hn hlogn S Ω _ Pr _ X _ hX
  simp only [max_le_iff] at hΛ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hΛ
  have hlog := hΛ₁ Λ b1
  have hΛ0 : 0 < Λ := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have H : Num d C Λ n c := ⟨hn0, by omega, b2, b4, hC, b3, b5⟩
  -- the fourth root of `n`
  set q := √√n with hq
  have hq2 : q ^ 2 = √n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = n := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = n := by rw [hq2, Real.sq_sqrt hn0.le]
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqΛ : Λ ^ (F + 4) ≤ q := by
    rw [← ha₀, zpow_natCast]
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq0 ?_
    rw [hq4, ← pow_mul, mul_comm]; exact hn
  have hqb : ∀ b : ℤ, b ≤ F + 4 → Λ ^ b ≤ q := fun b hb => (H.le hb).trans hqΛ
  have hq1 : 2000 ≤ q := b2.trans (by simpa using hqb 1 (by omega))
  have hnq : q ≤ n := by
    rw [← hq4]; exact le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨χ, χ', hχ, hm⟩ := hT Λ n c H
  let s := S.setup H hχ hm
  have hP := H.P_pos
  have : NullSingletonClass s.μ := ‹NullSingletonClass S.μ›
  have : NeZero s.m := ⟨(Nat.ceil_pos.2 (hP (14 * c))).ne'⟩
  obtain ⟨Ω', i1, Pr', i2, P', hP'⟩ := exists_poisson (volume : Measure (Mink d))
  have hLb := fun z hz => S.hL H hP' hlog hlogn ((hqb _ (by omega)).trans hnq) (z := z) hz
  -- the finite set
  obtain ⟨Gd, hG, hGc⟩ := exists_grid d (r := S.rA + 1) (k := Λ ^ (-14 * c))
    (by linarith [S.rA_nonneg]) (hP _)
  have hmb := m_bounds H
  have hmb' := m'_bounds H
  have hc0 : 31 ≤ c := by omega
  have hm0 : (0 : ℝ) < ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.ceil_pos.2 (hP _)
  have hexp : ∀ y : ℝ, 0 < y → y ≤ Real.exp y := fun y _ => by linarith [Real.add_one_le_exp y]
  -- the number of codes
  have hN := codes_le S H hqb hF hlog hGc
  -- the exponent of the probabilities
  have hy := exponent_ge H hq4 hq0 hqb (by omega)
  have hsmall := prob_small H hq4 hq1 hqb (by omega)
  have hΛn : 0 < Λ * n := by positivity
  have hDf : s.μ s.D < ∞ := S.μD.trans_lt ENNReal.ofReal_lt_top
  have hg₀ : s.e₀ + s.n * s.ω + s.ωβ + 1 / s.m ≤ 1 / Λ / 2 := level_ok H
  have main := s.one_stepTop hX hP' hLb (Rr := Λ * n) (h := q ^ 3) hDf
    (ENNReal.toReal_le_of_le_ofReal hΛn.le S.μD) (by nlinarith) (one_le_pow₀ (by linarith))
    (by
      rw [← hq4]
      calc q ^ 3 = 1 * q ^ 3 := by ring
        _ ≤ (Λ * q) * q ^ 3 := by gcongr; nlinarith
        _ = _ := by ring)
    (hsmall _ hm0.le (hmb.2.trans (hqb _ (by nlinarith))))
    (hsmall _ (Nat.cast_nonneg _) (hmb'.2.trans (hqb _ (by nlinarith))))
    Gd (fun z hz => hG z (S.N_bdd z hz)) hg₀
  have herr := errT_le S H hχ hm (h := q ^ 3) (by positivity) hlog hlogn (by linarith)
  refine (measureReal_mono fun ω hω => ?_).trans (main.trans ?_)
  · subst hc
    obtain ⟨Q, k, h0, hT, hω⟩ := hω
    have hT' : s.Tops (Λ * n) Q k := ⟨hT.fin, hT.sub, hT.card, hT.mono, hT.le, fun x hx y hy hyx =>
      le_trans (by
                          have : 0 ≤ s.e₀ := by linarith [s.he₀, s.ωβ_nonneg, s.ε₁_nonneg, s.ω_pos]
                          exact sub_le_self _ this) (hT.dom x hx y hy hyx)⟩
    refine ⟨Q, k, hT', lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Zb_nonneg _ _ _)) hω⟩
    exact final_leT H hq4 hq1 hqb hF1 rfl hN herr hq2
  · change ((⌈Λ ^ (14 * c)⌉₊ : ℕ) : ℝ) ^ Gd.card * _ ≤ _
    have h4 : (12 : ℝ) ≤ Real.exp q := by linarith [hexp q (by linarith)]
    calc _ ≤ Real.exp q * (Real.exp q * Real.exp (-(1000 * q))) := by gcongr
      _ = Real.exp (-(998 * q)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

universe u

/-- The points above the level `T + c`, and their lower bounds. -/
structure TopsB {ξ T c lam ρ : ℝ} {U : Mon d ξ} (S : Bar U.toReg T c lam ρ) (N : ℝ) (m : ℕ) (Q : Set (Mink d)) (k : Mink d → ℕ) : Prop where
  fin : Q.Finite
  sub : ∀ q ∈ Q, T + c < U.v q.t
  card : (Q.ncard : ℝ) ≤ N
  mono : Monotone k
  le : ∀ x, k x + 1 ≤ m
  dom : ∀ x ∈ Q, ∀ y ∈ S.under, y ≤ x → S.W y ≤ (k x : ℝ) / m

/-- **One step under a barrier and under points with large labels.** -/
def BarStepTop (d : ℕ) : Prop :=
  ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ξ : ℝ, 0 < ξ → 64 * ξ ≤ κ →
  ∀ (U : Mon d ξ) (c : ℝ), 0 ≤ c → ∀ᶠ y : ℝ in atTop, ∀ T ρ : ℝ, y ≤ T → T ≤ y + 1 → 2 ≤ ρ → ρ ≤ y ^ 5 →
  ∀ (S : Bar U.toReg T c (κ * y) ρ) (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (X : Ω → Set (Mink d)), IsPoissonProcess U.μ Pr X →
    Pr.real {ω | ∃ (Q : Set (Mink d)) (k : Mink d → ℕ) (hm : 0 < mT d (Real.exp (κ * y)))
      (hT : TopsB S (Real.exp (κ * y) * Real.exp T) (mT d (Real.exp (κ * y))) Q k),
      Real.exp (-Real.exp (y / 4)) * (topBounds hm Q k hT.mono hT.le).vol (X ω ∩ S.under ∪ Q) <
        topBad (mT d (Real.exp (κ * y))) (X ω ∩ S.under) Q k S.W (Real.exp (-(κ / 2 * y)))} ≤
      Real.exp (-Real.exp (y / 8))

lemma topBad_mono {M : Type*} [PartialOrder M] {m : ℕ} {S Q : Set M} {k : M → ℕ} {W V : M → ℝ} {g g' : ℝ}
    (h : ∀ z ∈ S, W z - g ≤ V z - g') : topBad m S Q k W g ≤ topBad m S Q k V g' := by
  unfold topBad
  split_ifs with hS
  · letI := hS.fintype
    have : Finite (S ∪ Q : Set M) := hS
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [volume_labelings_one]; exact ENNReal.ofReal_ne_top)
      (measure_mono (t := labelings (S ∪ Q) 0 1) fun f hf => And.left hf)) (measure_mono ?_)
    rintro f ⟨h1, h2, x, hx, h3⟩
    exact ⟨h1, h2, x, hx, by linarith [h x hx]⟩
  · exact le_rfl

theorem barStepTop (d : ℕ) : BarStepTop.{u} d := by
  obtain ⟨Λ₀, a, hstep⟩ := rceil_stepTop d
  refine ⟨min (1 / 2) (1 / (a + 1)), by positivity, fun κ hκ0 hκ ξ hξ0 hξ U c hc => ?_⟩
  have hκ1 := hκ.trans (min_le_left _ _)
  have hκ2 : κ * a ≤ 1 := by
    have h := hκ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  filter_upwards [eventually_bigLam hκ0 hκ1 hξ0 hξ U hc, eventually_ge_atTop (max 2 Λ₀),
    eventually_exp_big 2 hκ0, eventually_exp_big 4 (show 0 < κ / 2 by positivity)]
    with y hbig h1 h2 h3 T ρ hT hT' hρ hρ' S Ω _ Pr _ X hX
  have hB := (hbig T ρ hT hT' hρ hρ').1
  have hy2 : 2 ≤ y := (le_max_left _ _).trans h1
  have hy0 : 0 < y := by linarith
  have hx := Bar.x_pos (κ * y)
  have hX2 := Bar.x_big hB
  have hΛ : Bar.x (κ * y) ^ 16 = Real.exp (κ * y) := by
    rw [Bar.x, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hx8 : Bar.x (κ * y) ^ 8 = Real.exp (κ / 2 * y) := by
    rw [Bar.x, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have : NullSingletonClass (S.ceil hB).μ := ⟨fun x => (S.ceil hB).hμ (measure_singleton x)⟩
  have h4 := hstep _ _ (by
      rw [hΛ]; exact (le_max_right _ _).trans (h1.trans ((by nlinarith : y ≤ y ^ 2).trans h2))) (by
      rw [hΛ, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hκ2 hy0.le
      linarith) (by
      rw [hΛ, Real.log_exp]; nlinarith) (S.ceil hB) Ω Pr X hX
  have hq : Real.exp (y / 4) ≤ √(Real.exp T) := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq (Real.exp_nat_mul _ _).symm) (Real.exp_le_exp.2 ?_))
    push_cast; linarith
  have hq' : Real.exp (y / 8) ≤ √√(Real.exp T) := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hq)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine (measureReal_mono fun ω hω => ?_).trans (h4.trans (Real.exp_le_exp.2 (neg_le_neg hq')))
  obtain ⟨Λ, hΛ'⟩ : ∃ Λ, Λ = Real.exp (κ * y) := ⟨_, rfl⟩
  have hω : ω ∈ {ω | ∃ (Q : Set (Mink d)) (k : Mink d → ℕ) (hm : 0 < mT d Λ) (hT : TopsB S (Λ * Real.exp T) (mT d Λ) Q k),
      Real.exp (-Real.exp (y / 4)) * (topBounds hm Q k hT.mono hT.le).vol (X ω ∩ S.under ∪ Q) <
        topBad (mT d Λ) (X ω ∩ S.under) Q k S.W (Real.exp (-(κ / 2 * y)))} := by rw [hΛ']; exact hω
  obtain rfl : Bar.x (κ * y) ^ 16 = Λ := hΛ.trans hΛ'.symm
  obtain ⟨Q, k, hm, hT, hω⟩ := hω
  refine ⟨Q, k, hm, ⟨hT.fin, fun q hq => Or.inr (hT.sub q hq), hT.card, hT.mono, hT.le, fun x hx z hz hzx => ?_⟩, ?_⟩
  · refine le_trans ?_ (hT.dom x hx z hz hzx)
    change S.V z ≤ _
    rw [S.V_eq (S.under_sub hz)]
    have : 0 < (Bar.x (κ * y) ^ 8)⁻¹ := by positivity
    linarith
  change Real.exp (-√(Real.exp T)) * _ < topBad _ (X ω ∩ S.under) Q k S.V (1 / Bar.x (κ * y) ^ 16)
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hq)) (Zb_nonneg _ _ _)).trans_lt
    (lt_of_lt_of_le hω (topBad_mono fun z hz => ?_))
  rw [S.V_eq (S.under_sub hz.2)]
  rw [← hx8] at h3
  have h5 : (Bar.x (κ * y) ^ 8)⁻¹ = Real.exp (-(κ / 2 * y)) := by rw [hx8, Real.exp_neg]
  have h6 : 1 / Bar.x (κ * y) ^ 16 ≤ (Bar.x (κ * y) ^ 8)⁻¹ / 2 := by
    have a1 : 1 ≤ Bar.x (κ * y) ^ 7 := one_le_pow₀ (by linarith)
    have a2 : 2 * Bar.x (κ * y) ^ 8 ≤ Bar.x (κ * y) ^ 16 := by
      have e : Bar.x (κ * y) ^ 16 = Bar.x (κ * y) ^ 7 * Bar.x (κ * y) * Bar.x (κ * y) ^ 8 := by ring
      rw [e]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith
    calc _ ≤ 1 / (2 * Bar.x (κ * y) ^ 8) := one_div_le_one_div_of_le (by positivity) a2
      _ = _ := by field_simp
  linarith


end UniverseBirth
