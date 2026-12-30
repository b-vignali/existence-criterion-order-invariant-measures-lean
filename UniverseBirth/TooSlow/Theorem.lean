/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.TooSlow.Average
public import UniverseBirth.Threshold.ConformalTime
public import UniverseBirth.Threshold.LogRegularity

/-!
# Universes that expand too slowly: proofs
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

open Classical Expansion Hyp

variable {E : Expansion} {d : ℕ}

/-- The volume elapsed before `t` tends to zero at early times. -/
lemma exists_V_lt' (hE : E.FinitePasts d) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ t ∈ E.I, E.V d t < δ := by
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (E.a s ^ d)
  let ν := (volume.restrict E.I).withDensity f
  have hν : ∀ t, ν (Iic t) = E.V d t := fun t => by
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Expansion.V]
  obtain ⟨t₀, h₀⟩ := E.nonempty
  have h₀ : t₀ ∈ E.I := h₀
  obtain ⟨q₀, hq₀, -⟩ := exists_earlier h₀
  let ι := {q : ℚ // (q : ℝ) ∈ E.I}
  have h1 : ν (⋂ q : ι, Iic ((q : ℚ) : ℝ)) = ⨅ q : ι, ν (Iic ((q : ℚ) : ℝ)) := by
    refine Directed.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet)
      (fun p q => ?_) ⟨⟨q₀, hq₀⟩, ?_⟩
    · rcases le_total (p : ℚ) q with h | h
      · exact ⟨p, le_rfl, Iic_subset_Iic.2 (by exact_mod_cast h)⟩
      · exact ⟨q, Iic_subset_Iic.2 (by exact_mod_cast h), le_rfl⟩
    · rw [hν]; exact (V_lt_top hE hq₀).ne
  have h2 : ν (⋂ q : ι, Iic ((q : ℚ) : ℝ)) = 0 := by
    have h3 : ν E.Iᶜ = 0 := (withDensity_absolutelyContinuous _ _) (by
      rw [Measure.restrict_apply measurableSet_I.compl, compl_inter_self, measure_empty])
    refine measure_mono_null (t := E.Iᶜ) (fun t ht => ?_) h3
    rw [mem_compl_iff]
    intro hI
    obtain ⟨q, hq, hqt⟩ := exists_earlier hI
    exact absurd (mem_iInter.1 ht ⟨q, hq⟩) (not_le.2 hqt)
  rw [h2] at h1
  obtain ⟨q, hq⟩ := iInf_lt_iff.1 (h1.symm.trans_lt hδ)
  exact ⟨q.1, q.2, by rwa [hν] at hq⟩

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {X : Ω → Set (E.Spacetime d)}

/-- It is enough to bound the probability of `Bad` for one `K` at a time. -/
theorem escapes_of_prob (hE : E.FinitePasts d) (hX : IsPoissonProcess (E.vol d) Pr X)
    (h : ∀ s : ℕ, 0 < s → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, 0 < K ∧
      Pr {ω | Bad (X ω) univ (overCube E d s) K ε} ≤ ENNReal.ofReal δ) :
    ∀ᵐ ω ∂Pr, (¬ ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ∧ Escapes (X ω) := by
  have h1 : ∀ᵐ ω ∂Pr, ∀ s : ℕ, 0 < s → ∀ j : ℕ, ∃ K, ∃ _ : 0 < K,
      ¬ Bad (X ω) univ (overCube E d s) K (1 / (j + 1)) := by
    refine ae_all_iff.2 fun s => ?_
    by_cases hs : 0 < s
    swap; · exact Eventually.of_forall fun ω h => absurd h hs
    have : ∀ᵐ ω ∂Pr, ∀ j : ℕ, ∃ K, ∃ _ : 0 < K,
        ¬ Bad (X ω) univ (overCube E d s) K (1 / (j + 1)) := by
      refine ae_all_iff.2 fun j => ?_
      rw [ae_iff]
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
      obtain ⟨K, hK, hb⟩ := h s hs (1 / (j + 1)) (by positivity) δ hδ
      rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
      refine (measure_mono fun ω hω => ?_).trans hb
      simp only [not_exists, not_not, mem_ofPred_eq] at hω
      exact hω K hK
    filter_upwards [this] with ω hω _ using hω
  filter_upwards [h1, ae_finite_past hE hX] with ω hω h2
  have hesc : Escapes (X ω) := by
    intro B hB ε hε
    obtain ⟨s, hs, hsB⟩ := exists_cube hB
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK, hm⟩ := hω s hs j
    refine ⟨K, fun D hD hKD => ?_⟩
    by_contra hc
    push Not at hc
    rw [firstIn_eq] at hc
    obtain ⟨A, -, hA2, hA3, hA4⟩ := exists_card_eq hD hK hKD (hj.trans hc)
    let i : X ω ↪o E.Spacetime d := OrderEmbedding.subtype _
    refine hm ⟨A.map i.toEmbedding, ?_, ?_, by rw [Finset.card_map, hA3], ?_⟩
    · intro x hx
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
      exact ⟨x.2, mem_univ _⟩
    · intro x hx z hz hzx
      obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_map.2 ⟨⟨z, hz⟩, hA2 (show (⟨z, hz⟩ : X ω) ≤ x from hzx) hx', rfl⟩
    · rw [massIn_map]
      exact hA4.trans_le (massIn_mono A fun x hx => hsB _ hx)
  exact ⟨hesc.no_measure h2.1, hesc⟩

/-- Points over the cube before `τ` are unlikely; the others are in `slowCube`. -/
lemma prob_bad_split (hE : E.FinitePasts d) (hX : IsPoissonProcess (E.vol d) Pr X) {τ : ℝ}
    (hτ : τ ∈ E.I) {s : ℝ} (hs : 0 < s) {K : ℕ} {ε : ℝ} {c : ℝ≥0∞}
    (h : ∀ T ∈ E.I, ∀ Λ : ℝ, Pr {ω | Bad (X ω) (window E d T Λ) (slowCube E d τ s) K ε} ≤ c) :
    Pr {ω | Bad (X ω) univ (overCube E d s) K ε} ≤ E.V d τ * ENNReal.ofReal (2 * s) ^ d + c := by
  let Q : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Icc (-s) s}
  have hQ : MeasurableSet Q := by
    have : Q = ⋂ i, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Icc (-s) s := by
      ext p; simp [Q]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    have h : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i := by fun_prop
    exact h measurableSet_Icc
  let W : Set (E.Spacetime d) := {p | p.time ∈ Iic τ ∧ p.position ∈ Q}
  have hW : MeasurableSet W := (measurable_time measurableSet_Iic).inter (measurable_position hQ)
  have hvW : E.vol d W = E.V d τ * ENNReal.ofReal (2 * s) ^ d := by
    refine (vol_prod measurableSet_Iic hQ).trans ?_
    rw [volume_cube, V]; congr 3; ring
  have hW1 : Pr {ω | 1 ≤ ((X ω ∩ W).encard : ℝ≥0∞)} ≤ E.V d τ * ENNReal.ofReal (2 * s) ^ d := by
    have := mul_meas_ge_le_lintegral (μ := Pr) (measurable_encard hX hW) 1
    rwa [one_mul, lintegral_encard hX hW (by
      rw [hvW]; exact ENNReal.mul_lt_top (V_lt_top hE hτ)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)), hvW] at this
  have huniv : Pr {ω | Bad (X ω) univ (slowCube E d τ s) K ε} ≤ c := by
    obtain ⟨T, hT1, hT2, hT3⟩ := E.exists_times
    have h1 : {ω | Bad (X ω) univ (slowCube E d τ s) K ε}
        ⊆ ⋃ j : ℕ, {ω | Bad (X ω) (window E d (T j) j) (slowCube E d τ s) K ε} := by
      rintro ω ⟨D, h1, h2, h3, h4⟩
      have h5 : ∀ᶠ j : ℕ in atTop, ∀ x ∈ D, x ∈ window E d (T j) j := by
        refine (Finset.eventually_all D).2 fun x _ => ?_
        obtain ⟨n, hn⟩ := hT3 x.time x.time_mem
        obtain ⟨k, hk⟩ := exists_nat_ge ‖x.position‖
        filter_upwards [eventually_ge_atTop n, eventually_ge_atTop k] with j hj hj'
        exact ⟨hn.le.trans (hT1 hj), mem_closedBall_zero_iff.2 (hk.trans (by exact_mod_cast hj'))⟩
      obtain ⟨j, hj⟩ := h5.exists
      exact mem_iUnion.2 ⟨j, D, fun x hx => ⟨(h1 hx).1, hj x hx⟩, h2, h3, h4⟩
    refine (measure_mono h1).trans ?_
    rw [Monotone.measure_iUnion]
    · exact iSup_le fun j => h _ (hT2 j) _
    · rintro i j hij ω ⟨D, h1, h2, h3, h4⟩
      refine ⟨D, fun x hx => ⟨(h1 hx).1, ?_⟩, h2, h3, h4⟩
      exact ⟨le_trans (h1 hx).2.1 (hT1 hij), Metric.closedBall_subset_closedBall
        (by exact_mod_cast hij) (h1 hx).2.2⟩
  have hsub : {ω | Bad (X ω) univ (overCube E d s) K ε} ⊆ {ω | 1 ≤ ((X ω ∩ W).encard : ℝ≥0∞)} ∪
      {ω | Bad (X ω) univ (slowCube E d τ s) K ε} := by
    intro ω hω
    by_cases h0 : (X ω ∩ W).Nonempty
    · left
      have : (1 : ℕ∞) ≤ (X ω ∩ W).encard := one_le_encard_iff_nonempty.2 h0
      change (1 : ℝ≥0∞) ≤ _
      exact_mod_cast this
    · right
      obtain ⟨D, h1, h2, h3, h4⟩ := hω
      refine ⟨D, h1, h2, h3, h4.trans_eq ?_⟩
      unfold massIn
      refine Finset.sum_congr (Finset.filter_congr fun x hx => ?_) fun _ _ => rfl
      constructor
      · intro hxB
        refine ⟨?_, hxB⟩
        by_contra hc
        exact h0 ⟨x, (h1 hx).1, (not_le.1 hc).le, fun i => ⟨(hxB i).1, (hxB i).2.le⟩⟩
      · exact fun hxB => hxB.2
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hW1 huniv))

/-- The numerical part: along a good sequence of late times, everything is small. -/
lemma exists_good_time (hd : 1 ≤ d) (hE : E.FinitePasts d) (hH : ¬ E.Horizon)
    (hr : E.SmallRatio d) {τ : ℝ} (hτ : τ ∈ E.I) {s ε δ : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hδ : 0 < δ) : ∃ (t' t : ℝ) (ht' : t' ∈ E.I) (_ : t ∈ E.I) (n K R : ℕ), τ ≤ t ∧ t' ≤ t ∧
      E.eta t' t = 1 ∧ 1 ≤ n ∧ E.eta τ t ≤ s * n ∧ 0 < K ∧
      2 * (K : ℝ) ≤ (E.vol d (Iic (at' E d ht' 0))).toReal ∧ 4 * d ^ 2 * (s * n) ≤ R ∧
      E.v d t * (5 * s) ^ d / (ε * K) + (2 * R + 1) ^ d *
        Real.exp (-((E.vol d (Iic (at' E d ht' 0))).toReal / 8)) ≤ δ := by
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set ω := unitVol d
  have hω : 0 < ω := unitVol_pos d
  have hvτ : 0 < E.v d τ := v_pos hE hτ
  set c₂ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)).toReal
  have hc₂ : 0 ≤ c₂ := ENNReal.toReal_nonneg
  set c := E.v d τ * ω / 2 ^ (d + 1)
  have hc : 0 < c := by positivity
  set C₃ := 8 * (d : ℝ) ^ 2 * (1 + s) + 3
  have hC₃ : 0 < C₃ := by positivity
  -- how late
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → 1 ≤ H ∧ 4 ≤ c * H ^ d ∧
      C₃ ^ d * (H ^ d * Real.exp (-(c * H ^ d / 8))) ≤ δ / 2 := by
    have h1 : Tendsto (fun H : ℝ => H ^ d) atTop atTop := tendsto_pow_atTop (by omega)
    have h2 : Tendsto (fun u : ℝ => C₃ ^ d * (u * Real.exp (-(c * u / 8)))) atTop (𝓝 0) := by
      have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop (show 0 < c / 8 by positivity))
      have h4 := h3.const_mul (C₃ ^ d * (8 / c))
      rw [mul_zero] at h4
      refine h4.congr fun u => ?_
      simp only [Function.comp, id, pow_one]
      have : c / 8 * u = c * u / 8 := by ring
      rw [this]; field_simp
    have h5 := (h2.comp h1).eventually (gt_mem_nhds (half_pos hδ))
    have h6 := h1.eventually (eventually_ge_atTop (4 / c))
    obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 (h5.and (h6.and (eventually_ge_atTop 1)))
    refine ⟨H₀, fun H hH => ?_⟩
    obtain ⟨a1, a2, a3⟩ := hH₀ H hH
    refine ⟨a3, ?_, le_of_lt a1⟩
    have a2 := (div_le_iff₀ hc).1 a2
    linarith
  obtain ⟨t₀, ht₀, hτ0, he0⟩ := RConf.exists_eta hH hτ (zero_le_one.trans (le_max_right H₀ 1))
  -- how small the ratio
  set ρ := min (1 / (2 * (c₂ + 1))) (δ * ε / (2 * (5 * s) ^ d * 2 ^ (d + 4)))
  have hρ : 0 < ρ := by positivity
  obtain ⟨x, hx1, hx2⟩ := hr (ENNReal.ofReal ρ) (ENNReal.ofReal_pos.2 hρ) t₀ ht₀
  set t := x.time
  have ht : t ∈ E.I := x.time_mem
  set H := E.eta τ t
  have hHH : max H₀ 1 ≤ H := he0 ▸ eta_mono hτ hτ ht₀ ht le_rfl hx1
  obtain ⟨b1, b2, b3⟩ := hH₀ H ((le_max_left _ _).trans hHH)
  have hτt : τ ≤ t := hτ0.trans hx1
  obtain ⟨t', ⟨hτt', htt⟩, hη⟩ : ∃ t' ∈ Icc τ t, E.eta t' t = 1 := by
    obtain ⟨u, hu, h1⟩ := exists_eta_eq hτ ht hτt (R := H - 1) (by linarith) (by linarith)
    refine ⟨u, hu, ?_⟩
    have := eta_add hτ (I_ordConnected.out hτ ht hu) ht
    change _ = H at this
    linarith
  have ht' : t' ∈ E.I := I_ordConnected.out hτ ht ⟨hτt', htt⟩
  set m := (E.vol d (Iic (at' E d ht' 0))).toReal
  set vx := (E.vol d (Iic x)).toReal
  have hvx : 0 ≤ vx := ENNReal.toReal_nonneg
  have hv0 : 0 ≤ E.v d t := ENNReal.toReal_nonneg
  have h1 : E.v d t ≤ ρ * vx := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hE x).ne) hx2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.le] at this
  have h2 : vx ≤ E.v d t * c₂ + 2 ^ d * m := by
    have h3 := past_le (x := x) (x' := at' E d ht' 0) hη htt
    have h4 : E.V d t * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) ≠ ∞ :=
      ENNReal.mul_ne_top (V_lt_top hE ht).ne measure_closedBall_lt_top.ne
    have h5 : 2 ^ d * E.vol d (Iic (at' E d ht' 0)) ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) (hE _).ne
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h4, h5⟩) h3
    rw [ENNReal.toReal_add h4 h5, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat] at this
    exact this
  have h3 : vx ≤ 2 ^ (d + 1) * m := by
    have h4 : ρ * c₂ ≤ 1 / 2 := by
      calc ρ * c₂ ≤ 1 / (2 * (c₂ + 1)) * c₂ := mul_le_mul_of_nonneg_right (min_le_left _ _) hc₂
        _ ≤ 1 / 2 := by rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
    have h5 : E.v d t * c₂ ≤ vx / 2 := by nlinarith [mul_le_mul_of_nonneg_right h1 hc₂]
    rw [pow_succ]; linarith
  have h4 : c * H ^ d ≤ m := by
    have h5 := le_past hτ hE (x := x) hτt
    rw [ENNReal.ofReal_le_iff_le_toReal (hE x).ne] at h5
    have h6 := h5.trans h3
    simp only [c]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    change E.v d τ * (ω * H ^ d) ≤ _ at h6
    linarith
  have hm4 : 4 ≤ m := b2.trans h4
  set K := ⌊m / 2⌋₊
  have hK1 : (K : ℝ) ≤ m / 2 := Nat.floor_le (by linarith)
  have hK2 : m / 4 ≤ K := by
    have := Nat.lt_floor_add_one (m / 2)
    change _ < (K : ℝ) + 1 at this
    linarith
  have hK0 : (0 : ℝ) < K := by linarith
  set n := ⌈H / s⌉₊
  have hn1 : H / s ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < H / s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsn : H ≤ s * n := by rw [div_le_iff₀ hs] at hn1; linarith
  have hsn2 : s * n ≤ (1 + s) * H := by
    have : s * n ≤ s * (H / s + 1) := mul_le_mul_of_nonneg_left hn2.le hs.le
    have h7 : s * (H / s + 1) = H + s := by field_simp
    nlinarith
  set R := ⌈4 * (d : ℝ) ^ 2 * (s * n)⌉₊
  have hR1 : 4 * (d : ℝ) ^ 2 * (s * n) ≤ R := Nat.le_ceil _
  have hR2 : (R : ℝ) < 4 * (d : ℝ) ^ 2 * (s * n) + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨t', t, ht', ht, n, K, R, hτt, htt, hη, ?_, hsn, by exact_mod_cast hK0, by linarith, hR1, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have h5 : E.v d t * (5 * s) ^ d / (ε * K) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h6 : E.v d t ≤ δ * ε / (2 * (5 * s) ^ d * 2 ^ (d + 4)) * (2 ^ (d + 1) * m) :=
      h1.trans (mul_le_mul (min_le_right _ _) h3 hvx (by positivity))
    calc E.v d t * (5 * s) ^ d
        ≤ δ * ε / (2 * (5 * s) ^ d * 2 ^ (d + 4)) * (2 ^ (d + 1) * m) * (5 * s) ^ d :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = δ / 2 * (ε * (m / 8)) := by
          have : (2 : ℝ) ^ (d + 4) = 8 * 2 ^ (d + 1) := by ring
          rw [this]; field_simp
      _ ≤ δ / 2 * (ε * K) := by gcongr; linarith
  have h6 : (2 * (R : ℝ) + 1) ^ d * Real.exp (-(m / 8)) ≤ δ / 2 := by
    refine le_trans ?_ b3
    rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ d) (Real.exp_le_exp.2 (by linarith))
      (Real.exp_pos _).le (by positivity)
    have h7 : 4 * (d : ℝ) ^ 2 * (s * n) ≤ 4 * (d : ℝ) ^ 2 * ((1 + s) * H) :=
      mul_le_mul_of_nonneg_left hsn2 (by positivity)
    simp only [C₃]
    nlinarith
  linarith

/-- **Too slow, general form.** -/
theorem theoremSlow : TheoremSlow.{u} := by
  intro d hd E hE hH hr Ω _ Pr _ X hX
  refine escapes_of_prob hE hX fun s hs ε hε δ hδ => ?_
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hpow : ENNReal.ofReal (2 * (s : ℝ)) ^ d ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hpow0 : ENNReal.ofReal (2 * (s : ℝ)) ^ d ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨τ, hτ, hVτ⟩ := exists_V_lt' hE (δ := ENNReal.ofReal (δ / 2) / ENNReal.ofReal (2 * (s : ℝ)) ^ d)
    (ENNReal.div_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hpow)
  obtain ⟨t', t, ht', ht, n, K, R, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_good_time hd hE hH hr hτ hs' hε (half_pos hδ)
  refine ⟨K, h6, (prob_bad_split hE hX hτ hs' fun T hT Λ =>
    prob_bad_late hd hE hX hτ ht' ht h1 h2 h3 hs' h4 h5 h6 h7 h8 hε hT Λ).trans ?_⟩
  calc _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        add_le_add ((ENNReal.lt_div_iff_mul_lt (Or.inl hpow0) (Or.inl hpow)).1 hVτ).le
          (ENNReal.ofReal_le_ofReal h9)
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Too slow, nondecreasing scale factor.** -/
theorem corollarySlow : CorollarySlow.{u} := by
  intro d hd E hE ⟨t₁, ht₁, hmono⟩ hell
  have ha : ∀ {t}, t ∈ E.I → 0 < E.a t := fun ht => E.pos _ ht.1 ht.2
  have hv : ∀ {s t}, s ∈ E.I → t ∈ E.I → t₁ ≤ s → s ≤ t →
      E.v d t ≤ E.v d s + E.a t ^ (d + 1) * E.eta s t := by
    intro s t hs ht h1 h2
    have := integral_pow_le (d := d) hs ht h2 (M := E.a t) fun u hu =>
      hmono ⟨I_ordConnected.out hs ht hu, h1.trans hu.1⟩ ⟨ht, h1.trans h2⟩ hu.2
    linarith [v_sub hE hs ht h2]
  have hl : ∀ {s t}, s ∈ E.I → t ∈ E.I → t₁ ≤ s → s ≤ t → E.ell d t ≤ E.ell d s + E.eta s t := by
    intro s t hs ht h1 h2
    have h3 := pow_pos (ha hs) (d + 1)
    have h4 := pow_pos (ha ht) (d + 1)
    have h5 : E.a s ^ (d + 1) ≤ E.a t ^ (d + 1) :=
      pow_le_pow_left₀ (ha hs).le (hmono ⟨hs, h1⟩ ⟨ht, h1.trans h2⟩ h2) _
    have h6 : 0 ≤ E.v d s := ENNReal.toReal_nonneg
    change E.v d t / _ ≤ E.v d s / _ + _
    rw [div_le_iff₀ h4, add_mul]
    have h7 : E.v d s ≤ E.v d s / E.a s ^ (d + 1) * E.a t ^ (d + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h3]; exact mul_le_mul_of_nonneg_left h5 h6
    linarith [hv hs ht h1 h2]
  refine theoremSlow d hd E hE ?_ ?_
  · rintro ⟨t₀, ht₀, hint⟩
    set t₂ := max t₁ t₀
    have ht₂ : t₂ ∈ E.I := by rcases max_choice t₁ t₀ with h | h <;> simp only [t₂, h] <;> assumption
    obtain ⟨t, ht, h1, h2⟩ := hell (E.ell d t₂ + ∫ u in E.I ∩ Ici t₀, (E.a u)⁻¹) t₂ ht₂
    have h3 := hl ht₂ ht (le_max_left _ _) h1
    have h4 : E.eta t₂ t ≤ ∫ u in E.I ∩ Ici t₀, (E.a u)⁻¹ := by
      rw [eta, intervalIntegral.integral_of_le h1]
      refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun u hu => ?_)
      · exact (ae_restrict_iff' (measurableSet_I.inter measurableSet_Ici)).2
          (Eventually.of_forall fun u hu => (inv_pos.2 (ha hu.1)).le)
      · exact ⟨I_ordConnected.out ht₂ ht (Ioc_subset_Icc_self hu),
          (le_max_right t₁ t₀).trans hu.1.le⟩
    linarith
  · intro ε hε t₀ ht₀
    set t₂ := max t₁ t₀
    have ht₂ : t₂ ∈ E.I := by rcases max_choice t₁ t₀ with h | h <;> simp only [t₂, h] <;> assumption
    set e := (min ε 1).toReal
    have hmin : min ε 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    have he : 0 < e := ENNReal.toReal_pos (lt_min hε one_pos).ne' hmin
    have heε : ENNReal.ofReal e ≤ ε := by
      rw [ENNReal.ofReal_toReal hmin]; exact min_le_left _ _
    have hω := unitVol_pos d
    obtain ⟨t, ht, h1, h2⟩ := hell (max (max 2 (2 * E.ell d t₂)) (4 / (e * unitVol d))) t₂ ht₂
    obtain ⟨⟨h2, h3⟩, h4⟩ := (max_lt_iff.1 h2).imp_left max_lt_iff.1
    set L := E.ell d t
    have h5 := hl ht₂ ht (le_max_left _ _) h1
    obtain ⟨u, hu, h6⟩ := exists_eta_eq ht₂ ht h1 (R := E.eta t₂ t - L / 2) (by linarith) (by linarith)
    have huI := I_ordConnected.out ht₂ ht hu
    have h7 : E.eta u t = L / 2 := by linarith [eta_add ht₂ huI ht]
    have h8 : E.v d t / 2 ≤ E.v d u := by
      have h9 := hv huI ht ((le_max_left _ _).trans hu.1) hu.2
      have h10 : E.a t ^ (d + 1) * L = E.v d t := mul_div_cancel₀ _ (pow_pos (ha ht) _).ne'
      rw [h7] at h9
      linarith
    have hv0 : 0 ≤ E.v d t := ENNReal.toReal_nonneg
    refine ⟨at' E d ht 0, (le_max_right _ _).trans h1, ?_⟩
    have h9 := le_past huI hE (x := at' E d ht 0) hu.2
    refine le_trans ?_ (mul_le_mul' heε h9)
    change E.V d t ≤ _
    rw [← ENNReal.ofReal_toReal (V_lt_top hE ht).ne, ← ENNReal.ofReal_mul he.le]
    refine ENNReal.ofReal_le_ofReal ?_
    change E.v d t ≤ e * (E.v d u * (unitVol d * E.eta u t ^ d))
    rw [h7]
    have h10 : L / 2 ≤ (L / 2) ^ d := le_self_pow₀ (by linarith) (by omega)
    rw [div_lt_iff₀ (by positivity)] at h4
    calc E.v d t ≤ E.v d t / 2 * (L / 2 * (e * unitVol d)) := by nlinarith
      _ ≤ E.v d u * ((L / 2) ^ d * (e * unitVol d)) :=
        mul_le_mul h8 (mul_le_mul_of_nonneg_right h10 (by positivity)) (by positivity)
          ENNReal.toReal_nonneg
      _ = _ := by ring

end UniverseBirth
