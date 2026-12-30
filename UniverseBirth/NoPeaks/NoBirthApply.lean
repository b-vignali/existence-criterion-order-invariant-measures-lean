/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthUnion

/-!
# The big step in the sprinkling
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Ce

open Sel Fu

variable {d : ℕ} {ξ : ℝ}

/-- The future of the level inside a large cell. -/
def fu (U : Mon d ξ) (N : ℝ) (q : Fin d → ℤ) : Set (Mink d) := {z | ∃ p : Mink d, p.t = U.time N ∧ qx (hN U N) p.x = q ∧ p ≤ z}

/-- The number of small labels allowed. -/
noncomputable def cj (m n : ℕ) (j : ℕ) : ℕ := min ⌊(m : ℝ) * (2 ^ j - 1) / (2 * n)⌋₊ (m - 1)

lemma cj_lt {m n : ℕ} (hm : 2 ≤ m) (j : ℕ) : cj m n j + 1 ≤ m := by
  have := min_le_right ⌊(m : ℝ) * (2 ^ j - 1) / (2 * n)⌋₊ (m - 1)
  unfold cj; omega

lemma cj_up {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℕ) : (n : ℝ) * (cj m n j / m) ≤ ((2 ^ j - 1 : ℕ) : ℝ) / 2 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ 2 ^ j - 1 := by linarith [one_le_pow₀ (n := j) (show (1 : ℝ) ≤ 2 by norm_num)]
  have h1 : (cj m n j : ℝ) ≤ (m : ℝ) * (2 ^ j - 1) / (2 * n) :=
    le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le (by positivity))
  have e : ((2 ^ j - 1 : ℕ) : ℝ) = 2 ^ j - 1 := by rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [e]
  calc (n : ℝ) * (cj m n j / m) ≤ n * ((m : ℝ) * (2 ^ j - 1) / (2 * n) / m) := by gcongr
    _ = _ := by field_simp

lemma cj_dn {m n j : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (h1 : 1 ≤ j) (h2 : (2 : ℝ) ^ j ≤ n) (h3 : 16 * (n : ℝ) ≤ 3 * (m * 2 ^ j)) :
    (2 : ℝ) ^ j / (16 * n) ≤ cj m n j / m := by
  have m0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : (2 : ℝ) ≤ 2 ^ j := by simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (cj m n j : ℝ) = min (⌊(m : ℝ) * (2 ^ j - 1) / (2 * n)⌋₊ : ℝ) (m - 1) := by
    rw [cj, Nat.cast_min, Nat.cast_sub (by omega)]; norm_num
  rcases min_choice (⌊(m : ℝ) * (2 ^ j - 1) / (2 * n)⌋₊ : ℝ) (m - 1) with h | h <;> rw [h5, h]
  · have h6 := (Nat.lt_floor_add_one ((m : ℝ) * (2 ^ j - 1) / (2 * n))).le
    rw [div_le_iff₀ (by positivity)] at h6
    have h7 : (m : ℝ) * 2 ≤ m * 2 ^ j := by gcongr
    linarith
  · have h7 : (2 : ℝ) ^ j * m ≤ n * m := by gcongr
    have h8 : (n : ℝ) * 2 ≤ n * m := by gcongr
    linarith

variable {U : Mon d ξ} {κ A K δ N : ℝ}

lemma cone_up {T lam ρ : ℝ} {x y : Mink d} (hx : x ∈ U.cone T lam ρ) (h : x ≤ y) : y ∈ U.cone T lam ρ := by
  have h1 : ‖y.x - x.x‖ ≤ y.t - x.t := h
  have h2 : ‖y.x‖ ≤ ‖y.x - x.x‖ + ‖x.x‖ := norm_le_norm_sub_add _ _
  have h3 := norm_nonneg (y.x - x.x)
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma Lg.ro (h : Lg U κ A K δ N) : (N - 1 / 2) ^ 4 ≤ BirthM.ro N := by
  have := h.b0
  unfold BirthM.ro
  have h1 : 0 ≤ N ^ 2 * (N - 3) := by have : 0 ≤ N - 3 := by linarith
                                      positivity
  have e : (N - 1 / 2) ^ 4 = N ^ 4 - 2 * N ^ 3 + 3 / 2 * N ^ 2 - 1 / 2 * N + 1 / 16 := by ring
  have e2 : N ^ 2 * (N - 3) = N ^ 3 - 3 * N ^ 2 := by ring
  have h3 : 0 ≤ N ^ 2 := by positivity
  rw [e]; linarith

lemma Lg.cell (h : Lg U κ A K δ N) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) {p : Mink d} (hp : p.t = U.time N) (hx : ‖p.x‖ ≤ BirthM.ro N + (U.time N - U.start N (κ * N))) :
    qx (hN U N) p.x ∈ RDep.cells d (rN U N) := by
  have hh := hN_pos (U := U) (N := N)
  have h0 := h.b0
  have hκN : κ * N ≤ 1 / 2 * N := by gcongr
  have hκN0 : 0 ≤ κ * N := by positivity
  have h1 := v_low U (U.time_strictMono.monotone (show N - 3 / 2 * (κ * N) ≤ N by linarith))
  rw [U.v_time, U.v_time] at h1
  have h2 : U.time N - U.start N (κ * N) ≤ N ^ 2 := by
    refine h1.trans ?_
    have h3 := inv_pos.2 U.g₀_pos
    calc (N - (N - 3 / 2 * (κ * N))) * U.g₀⁻¹ ≤ N * (3 / 2 * U.g₀⁻¹) := by nlinarith
      _ ≤ N * N := by have := h.b7; gcongr
      _ = _ := by ring
  refine RDep.mem_cells (h := 2 * hN U N) (by positivity) (R := rN U N) ?_
  refine le_trans ?_ (Nat.le_ceil _)
  have h3 : ‖p.x‖ ≤ N ^ 4 := by unfold BirthM.ro at hx; linarith
  have h4 : N ^ 4 ≤ (2 * (N + 2)) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h5 : ‖p.x‖ / (2 * hN U N) ≤ ‖p.x‖ / hN U N := div_le_div_of_nonneg_left (norm_nonneg _) hh (by linarith)
  exact h5.trans (div_le_div_of_nonneg_right (h3.trans h4) hh.le)

/-- Below a point of the region, there is a point of the level in the region. -/
lemma back {T lam ρ t : ℝ} {z : Mink d} (hz : z ∈ U.cone T lam ρ) (hρ : 0 ≤ ρ) (h1 : U.start T lam ≤ t) (h2 : t ≤ z.t) :
    ∃ p : Mink d, p.t = t ∧ p ≤ z ∧ ‖p.x‖ ≤ ρ + (t - U.start T lam) := by
  have h3 := hz.1; have h4 := hz.2.le
  have h5 : 0 < ρ + (z.t - U.start T lam) := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (z.t - t) / (ρ + (z.t - U.start T lam)) := ⟨_, rfl⟩
  have t0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by linarith) h5.le
  have t1 : θ ≤ 1 := by rw [hθ, div_le_one h5]; linarith
  have e : θ * (ρ + (z.t - U.start T lam)) = z.t - t := by rw [hθ]; field_simp
  refine ⟨(t, (1 - θ) • z.x), rfl, ?_, ?_⟩
  · change ‖z.x - (1 - θ) • z.x‖ ≤ z.t - t
    have : z.x - (1 - θ) • z.x = θ • z.x := by rw [sub_smul, one_smul]; abel
    rw [this, norm_smul, Real.norm_of_nonneg t0, ← e]; gcongr
  · change ‖(1 - θ) • z.x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - θ by linarith)
    linarith

set_option maxHeartbeats 2000000 in
/-- **The big step.** -/
theorem big (lg : Lg U κ A K δ N) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hA : 0 ≤ A) (hK : 8 ≤ K) (hδ : 0 < δ) {F : ((Fin d → ℤ) → ℕ) → Mink d → ℝ}
    (hF : ∀ g, Pat U N K (Nat.log 2 (nn A N)) g → ∀ p, δ / 2 ≤ F g p) {X : Set (Mink d)}
    (hfin : (X ∩ (U.cone N (κ * N) (BirthM.ro N) ∩ {z | U.v z.t ≤ N})).Finite)
    (hcell : ∀ q ∈ RDep.cells d (rN U N), ∀ n : ℕ, (X ∩ Bq U N q).encard ≤ n → bd U N < n)
    (hpat : ∀ g, Pat U N K (Nat.log 2 (nn A N)) g →
      ∃ S : Bar U.toReg N 0 (κ * N) (BirthM.ro N), Gd U (F g) N A g S ∧
        ∀ (Q : Set (Mink d)) (k : Mink d → ℕ) (hm : 0 < mT d (Real.exp (κ * N)))
          (hT : TopsB S (Real.exp (κ * N) * Real.exp N) (mT d (Real.exp (κ * N))) Q k),
          topBad (mT d (Real.exp (κ * N))) (X ∩ S.under) Q k S.W (Real.exp (-(κ / 2 * N))) ≤
            Real.exp (-Real.exp (N / 4)) * (topBounds hm Q k hT.mono hT.le).vol (X ∩ S.under ∪ Q))
    {y : ℝ} (hy1 : N + A - κ * N / 2 + 4 ≤ y) (hy2 : y ≤ N + A - κ * N / 2 + 5)
    {D : Finset X} (hD : IsLowerSet (D : Set X)) (hDn : D.card = nn A N) (Y : Set X) :
    ∃ A' ⊆ D, IsLowerSet (A' : Set X) ∧ A'.card = ⌊Real.exp y⌋₊ ∧ massIn D Y ≤ massIn A' Y + (2 / K + 2 * Real.exp (-N)) ∧
      ∃ g, Pat U N K (Nat.log 2 (nn A N)) g ∧ ∀ x ∈ A', ‖(x : Mink d).x‖ ≤ y ^ 4 → Real.exp (U.v (x : Mink d).t) ≤ Real.exp y * F g x := by
  classical
  have hNb := lg.b0
  have hκN : 0 < κ * N := by positivity
  have hκN2 : κ * N ≤ 1 / 2 * N := by gcongr
  have b3 := lg.b3
  obtain ⟨n1, n2, n3⟩ := nn_bd (N := N) hA (by linarith)
  have hlog := lg.log hA hκ1
  obtain ⟨n, hn⟩ : ∃ n, n = nn A N := ⟨_, rfl⟩
  rw [← hn] at n1 n2 n3 hlog hpat hF hDn ⊢
  have n0 : (0 : ℝ) < n := by exact_mod_cast n3
  obtain ⟨m, hm⟩ : ∃ m, m = mT d (Real.exp (κ * N)) := ⟨_, rfl⟩
  have m1 : Real.exp (κ * N) ≤ m := by
    rw [hm]; refine le_trans ?_ (Nat.le_ceil _)
    have h := zpow_le_zpow_right₀ (Real.one_le_exp hκN.le) (show (1 : ℤ) ≤ 14 * (6 * (d : ℤ) + 31) by omega)
    rwa [zpow_one] at h
  have m3 : (2 : ℝ) ≤ m := by linarith [Real.add_one_le_exp (κ * N)]
  have m4 : 2 ≤ m := by exact_mod_cast m3
  have m0 : 0 < m := by omega
  have m0' : (0 : ℝ) < m := by linarith
  have hyN : y ≤ N - 1 / 2 := by linarith
  have hybd : Real.exp y ≤ bd U N := (Real.exp_le_exp.2 (by linarith)).trans lg.bd
  have hbK : 4 * K < bd U N := by
    have h1 : Real.exp (κ * N / 16) ≤ Real.exp ((1 - κ / 8) * N) := Real.exp_le_exp.2 (by linarith)
    linarith [lg.b4, lg.bd]
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊Real.exp y⌋₊ := ⟨_, rfl⟩
  have k1 : (k : ℝ) ≤ Real.exp y := by rw [hk]; exact Nat.floor_le (Real.exp_pos _).le
  have k2 : Real.exp y < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  have k3 : 64 * (Nat.log 2 n + 2) ≤ k := by
    have h1 : N ^ 2 ≤ Real.exp y := lg.b1.trans (Real.exp_le_exp.2 (by linarith))
    have h2 : 300 * N ≤ N ^ 2 := by nlinarith
    have h3 : (64 * ((Nat.log 2 n : ℕ) + 2) : ℝ) ≤ k := by linarith
    exact_mod_cast h3
  have hyn : 2 * Real.exp y ≤ n := by
    refine le_trans ?_ n1
    have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc 2 * Real.exp y ≤ Real.exp 1 * Real.exp y := by gcongr
      _ = Real.exp (1 + y) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = ⌈2 * (k : ℝ) * m / n⌉₊ := ⟨_, rfl⟩
  have a1 : 2 * (k : ℝ) * m / n ≤ a := by rw [ha]; exact Nat.le_ceil _
  have a2 : (a : ℝ) ≤ 2 * (k : ℝ) * m / n + 1 := by rw [ha]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have a3 : a ≤ m := by
    rw [ha]; refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ n0, mul_comm]; gcongr; linarith
  -- the sets
  set H := U.cone N (κ * N) (BirthM.ro N) with hH
  obtain ⟨R, hR⟩ : ∃ R, R = X ∩ (H ∩ {z | U.v z.t ≤ N}) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (Mink d), Q = {x | (∃ h : x ∈ X, (⟨x, h⟩ : X) ∈ D) ∧ x ∈ H ∧ N < U.v x.t} := ⟨_, rfl⟩
  have mQ : ∀ x, x ∈ Q ↔ (∃ h : x ∈ X, (⟨x, h⟩ : X) ∈ D) ∧ x ∈ H ∧ N < U.v x.t := fun x => by rw [hQ]; rfl
  have mR : ∀ x, x ∈ R ↔ x ∈ X ∧ x ∈ H ∧ U.v x.t ≤ N := fun x => by rw [hR]; rfl
  have hQn : Q.Finite ∧ Q.ncard ≤ n := by
    have h1 : Q ⊆ ((D.map (Function.Embedding.subtype _) : Finset (Mink d)) : Set (Mink d)) := fun x hx => by
      obtain ⟨⟨h1, h2⟩, -⟩ := (mQ x).1 hx
      exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨⟨x, h1⟩, h2, rfl⟩)
    refine ⟨(Finset.finite_toSet _).subset h1, (Set.ncard_le_ncard h1 (Finset.finite_toSet _)).trans ?_⟩
    rw [Set.ncard_coe_finset, Finset.card_map, hDn]
  have hρ : 0 ≤ BirthM.ro N := le_trans (by positivity) lg.ro
  have hst : U.start N (κ * N) ≤ U.time N := U.time_strictMono.monotone (by linarith)
  have htN : ∀ x : Mink d, N < U.v x.t → U.time N < x.t := fun x hx => U.v_strictMono.lt_iff_lt.1 (by rwa [U.v_time])
  have hcov : ∀ z ∈ Q, ∃ q, q ∈ RDep.cells d (rN U N) ∧ z ∈ fu U N q := fun z hz => by
    obtain ⟨-, h2, h3⟩ := (mQ z).1 hz
    obtain ⟨p, p1, p2, p3⟩ := back h2 hρ hst (htN z h3).le
    exact ⟨_, lg.cell hκ0.le hκ1 p1 p3, p, p1, rfl, p2⟩
  let ι := {q : Fin d → ℤ // q ∈ RDep.cells d (rN U N) ∧ (Q ∩ fu U N q).Nonempty}
  haveI : Fintype ι := Fintype.ofInjective (fun q : ι => (⟨q.1, q.2.1⟩ : ↥(RDep.cells d (rN U N)))) fun q q' h => Subtype.ext (congrArg (fun z : ↥(RDep.cells d (rN U N)) => z.1) h)
  have hιc : Fintype.card ι ≤ (RDep.cells d (rN U N)).card := by
    have := Fintype.card_le_of_injective (fun q : ι => (⟨q.1, q.2.1⟩ : ↥(RDep.cells d (rN U N)))) fun q q' h => Subtype.ext (congrArg (fun z : ↥(RDep.cells d (rN U N)) => z.1) h)
    rwa [Fintype.card_coe] at this
  let B : ι → Set (Mink d) := fun q => X ∩ Bq U N q.1
  let C : ι → Set (Mink d) := fun q => Q ∩ fu U N q.1
  have hBC : ∀ q, ∀ b ∈ B q, ∀ c ∈ C q, b < c := by
    rintro q b hb c ⟨-, p, p1, p2, p3⟩
    obtain ⟨h1, h2⟩ := bq_le hb.2 p1 p2
    have h3 : ‖c.x - p.x‖ ≤ c.t - p.t := p3
    refine lt_of_le_of_ne (h1.trans p3) fun h => ?_
    rw [← h] at h3; linarith [norm_nonneg (b.x - p.x)]
  have hBf : ∀ q, (B q).Finite := fun q => by
    obtain ⟨c, hc⟩ := q.2.2
    obtain ⟨⟨h1, h2⟩, -⟩ := (mQ c).1 hc.1
    refine (D.map (Function.Embedding.subtype _)).finite_toSet.subset fun b hb => ?_
    exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨⟨b, hb.1⟩, hD (show (⟨b, hb.1⟩ : X) ≤ ⟨c, h1⟩ from (hBC q b hb c hc).le) h2, rfl⟩)
  have hBb : ∀ q, bd U N < (B q).ncard := fun q => hcell q.1 q.2.1 _ (by rw [(hBf q).cast_ncard_eq])
  let κf : (ι → ℕ) → Mink d → ℕ := fun lam z => Finset.univ.sup fun q : ι => if z ∈ fu U N q.1 then cj m n (lam q) else 0
  have hκ1' : ∀ lam, Monotone (κf lam) := fun lam z w hzw => Finset.sup_mono_fun fun q _ => by
    by_cases h : z ∈ fu U N q.1
    · have h' : w ∈ fu U N q.1 := by obtain ⟨p, p1, p2, p3⟩ := h; exact ⟨p, p1, p2, p3.trans hzw⟩
      rw [ite_eq_left h, ite_eq_left h']
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have hκm : ∀ lam z, κf lam z + 1 ≤ m := fun lam z => by
    have : κf lam z ≤ m - 1 := Finset.sup_le fun q _ => by
      split_ifs
      · have := cj_lt (n := n) m4 (lam q); omega
      · exact Nat.zero_le _
    omega
  have hle : ∀ lam z (q : ι), z ∈ fu U N q.1 → cj m n (lam q) ≤ κf lam z := fun lam z q h => by
    have := Finset.le_sup (f := fun q : ι => if z ∈ fu U N q.1 then cj m n (lam q) else 0) (Finset.mem_univ q)
    rwa [ite_eq_left h] at this
  -- the pattern of the ranks
  let gl : (ι → ℕ) → (Fin d → ℤ) → ℕ := fun lam q => if h : q ∈ RDep.cells d (rN U N) ∧ (Q ∩ fu U N q).Nonempty then lam ⟨q, h⟩ + 1 else 0
  have hgl : ∀ lam (q : ι), gl lam q.1 = lam q + 1 := fun lam q => by simp only [gl]; rw [dite_eq_left q.2]
  have hPat : ∀ lam, Big.AdmX B n K lam → Pat U N K (Nat.log 2 n) (gl lam) := fun lam hl => by
    refine ⟨fun q => ?_, fun q hq => dite_eq_right fun h => hq h.1, ?_⟩
    · by_cases h : q ∈ RDep.cells d (rN U N) ∧ (Q ∩ fu U N q).Nonempty
      · rw [hgl lam ⟨q, h⟩]; exact Nat.succ_le_succ (hl.1 _)
      · simp only [gl]; rw [dite_eq_right h]; exact Nat.zero_le _
    · rw [Finset.sum_subtype (act U N (gl lam)) (p := fun q => q ∈ RDep.cells d (rN U N) ∧ (Q ∩ fu U N q).Nonempty) (fun q => by
        rw [act, Finset.mem_filter]
        constructor
        · rintro ⟨-, h⟩; by_contra hc; exact h (dite_eq_right hc)
        · intro h; exact ⟨h.1, by rw [hgl lam ⟨q, h⟩]; exact Nat.succ_ne_zero _⟩)]
      refine le_trans (Finset.sum_le_sum fun q _ => ?_) hl.2
      rw [hgl lam q, Nat.add_sub_cancel]
      exact div_le_div_of_nonneg_right (hBb q).le (by positivity)
  let Sf : ∀ lam, Big.AdmX B n K lam → Bar U.toReg N 0 (κ * N) (BirthM.ro N) := fun lam hl => (hpat _ (hPat lam hl)).choose
  have hSf : ∀ lam hl, _ := fun lam hl => (hpat _ (hPat lam hl)).choose_spec
  let Wf : (ι → ℕ) → Mink d → ℝ := fun lam => if hl : Big.AdmX B n K lam then (Sf lam hl).W else 0
  have hcnt := lg.count hA hκ1 (x := (Nat.log 2 n : ℝ) + 1) (by positivity) (by rw [← hn]; linarith) hιc
  rw [← hn] at hcnt
  have hK0 : 0 < K := by linarith
  have hKi : 1 / K ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hK
  have hNs : Real.exp (-N) ≤ 1 / 8 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp N])
  have hund : ∀ lam hl, X ∩ (Sf lam hl).under = R := fun lam hl => by
    ext z
    rw [mR]
    constructor
    · rintro ⟨h1, h2, h3, -⟩; exact ⟨h1, h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by linarith, (hSf lam hl).1.one z h2 h3⟩
  have key := Big.bigStepX (X := X) (D := D) hD hDn (k := k) (m := m) (a := a) (by
      have : (k : ℝ) ≤ n := by linarith [Real.exp_pos y]
      exact_mod_cast this) m0 (R := R) (Q := Q) (fun z hz => ((mR z).1 hz).1) (by rw [hR]; exact hfin) (fun z hz => ((mQ z).1 hz).1)
    (fun x hx z hz hxz => by
      have hxH : x ∈ H := by
        rcases hx with h | h
        · exact ((mR x).1 h).2.1
        · exact ((mQ x).1 h).2.1
      have hzH := cone_up hxH hxz
      rcases le_or_gt (U.v (z : Mink d).t) N with h | h
      · exact Or.inl ((mR _).2 ⟨z.2, hzH, h⟩)
      · exact Or.inr ((mQ _).2 ⟨⟨z.2, hz⟩, hzH, h⟩))
    (B := B) (C := C) (fun q => q.2.2) (fun q => inter_subset_left)
    (fun z hz => by
      obtain ⟨q, h1, h2⟩ := hcov z hz
      exact ⟨⟨q, h1, z, hz, h2⟩, hz, h2⟩)
    (fun q => inter_subset_left)
    (fun q _ => by
      have : (k : ℝ) ≤ (B q).ncard := k1.trans (hybd.trans (hBb q).le)
      exact_mod_cast this) hBC
    (fun q q' hq b hb b' hb' => bq_inc (fun h => hq (Subtype.ext h)) hb.2 hb'.2)
    hK0 (c := cj m n) k3 a3 (by
      have h1 : (2 * k : ℝ) = n * (2 * (k : ℝ) * m / n / m) := by field_simp
      rw [h1]; gcongr)
    (fun j _ _ => ⟨(Nat.le_succ _).trans (cj_lt m4 j), cj_up m0 n3 j⟩)
    (κ := κf) hκ1' hκm
    (fun lam _ z hz => by
      obtain ⟨q₀, h1, h2⟩ := hcov z hz
      have hne : (Finset.univ : Finset ι).Nonempty := ⟨⟨q₀, h1, z, hz, h2⟩, Finset.mem_univ _⟩
      obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup _ hne fun q : ι => if z ∈ fu U N q.1 then cj m n (lam q) else 0
      by_cases h : z ∈ fu U N q.1
      · rw [ite_eq_left h] at hq; exact ⟨q, ⟨hz, h⟩, hq⟩
      · rw [ite_eq_right h] at hq
        have h3 := hle lam z ⟨q₀, h1, z, hz, h2⟩ h2
        refine ⟨⟨q₀, h1, z, hz, h2⟩, ⟨hz, h2⟩, ?_⟩
        change κf lam z = 0 at hq
        omega)
    (W := Wf) (g := Real.exp (-(κ / 2 * N))) (ε := Real.exp (-Real.exp (N / 4))) (Real.exp_pos _).le
    (fun lam hl => by
      have hW : Wf lam = (Sf lam hl).W := dite_eq_left hl
      have hT : TopsB (Sf lam hl) (Real.exp (κ * N) * Real.exp N) m Q (κf lam) := by
        refine ⟨hQn.1, fun q hq => by linarith [((mQ q).1 hq).2.2], ?_, hκ1' lam, hκm lam, fun x hx z hz hzx => ?_⟩
        · refine le_trans (by exact_mod_cast hQn.2) (n2.trans ?_)
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        · obtain ⟨z1, z2, -⟩ := hz
          have hxN := htN x ((mQ x).1 hx).2.2
          obtain ⟨p, p1, p2, p3, -⟩ := cross (t := U.time N) hzx (U.le_time_iff.2 (by linarith)) hxN
          have hpc := cone_up z1 p2
          have hq1 := lg.cell hκ0.le hκ1 p1 (by have := hpc.2.le; rwa [p1] at this)
          have hxf : x ∈ fu U N (qx (hN U N) p.x) := ⟨p, p1, rfl, p3⟩
          let q : ι := ⟨qx (hN U N) p.x, hq1, x, hx, hxf⟩
          have hgq : gl lam (qx (hN U N) p.x) = lam q + 1 := hgl lam q
          have h1 := (hSf lam hl).1.dom z z1 p p1 p2 (by rw [hgq]; exact Nat.succ_ne_zero _) hq1 n n3 n2
          rw [hgq, Nat.add_sub_cancel] at h1
          have h2 : bd U N / 2 ^ lam q ≤ 2 * K := by
            have h3 := Finset.single_le_sum (f := fun q : ι => ((B q).ncard : ℝ) / 2 ^ lam q) (fun q _ => by positivity) (Finset.mem_univ q)
            exact (div_le_div_of_nonneg_right (hBb q).le (by positivity)).trans (h3.trans hl.2)
          rw [div_le_iff₀ (by positivity)] at h2
          have h4 : 1 ≤ lam q := by
            by_contra hc
            rw [show lam q = 0 by omega, pow_zero] at h2; linarith
          have h5 : (2 : ℝ) ^ lam q ≤ n := by
            have := (Nat.pow_le_pow_right two_pos (hl.1 q)).trans (Nat.pow_log_le_self 2 n3.ne')
            exact_mod_cast this
          have h6 : 16 * (n : ℝ) ≤ 3 * (m * 2 ^ lam q) := by
            have g1 : (11 * K) * n ≤ m * bd U N := by
              have g2 : 11 * K * Real.exp (N + A + 3) ≤ Real.exp (κ * N) * Real.exp ((1 - κ / 8) * N) := by
                calc 11 * K * Real.exp (N + A + 3) ≤ Real.exp (κ * N / 16) * Real.exp (N + A + 3) := by
                      have := lg.b4; gcongr; linarith
                  _ ≤ _ := by simp only [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
              calc (11 * K) * n ≤ 11 * K * Real.exp (N + A + 3) := by gcongr
                _ ≤ _ := g2
                _ ≤ _ := by have := lg.bd; gcongr
            have g3 : m * bd U N ≤ m * (2 * K * 2 ^ lam q) := by gcongr
            have g4 : K * (16 * (n : ℝ)) ≤ K * (3 * (m * 2 ^ lam q)) := by
              have : 0 ≤ K * n := by positivity
              linarith
            exact le_of_mul_le_mul_left g4 hK0
          refine h1.trans ((cj_dn m4 n3 h4 h5 h6).trans ?_)
          have := hle lam x q hxf
          gcongr
      subst hm
      have h1 := (hSf lam hl).2 Q (κf lam) m0 hT
      have h2 : X ∩ (Sf lam hl).under = R := hund lam hl
      change topBad (mT d (Real.exp (κ * N))) (X ∩ (Sf lam hl).under) Q (κf lam) (Sf lam hl).W _ ≤ _ * (topBounds _ Q (κf lam) _ _).vol (X ∩ (Sf lam hl).under ∪ Q) at h1
      rw [h2] at h1
      rw [hW]
      exact h1)
    (by have := hcnt.2; linarith) Y
  obtain ⟨A', h1, h2, h3, h4, ⟨lam, hl, h5⟩, h6⟩ := key
  refine ⟨A', h1, h2, by rw [h3, hk], h6.trans ?_, gl lam, hPat lam hl, fun x hx hxy => ?_⟩
  · have := hcnt.2
    have e : 2 / K = 2 * (1 / K) := by ring
    rw [e]; linarith
  have hFx := hF _ (hPat lam hl) x
  have hro : ‖(x : Mink d).x‖ ≤ (N - 1 / 2) ^ 4 := hxy.trans (pow_le_pow_left₀ (by linarith) hyN 4)
  rcases le_or_gt (x : Mink d).t (U.start N (κ * N)) with h | h
  · have h7 : U.v (x : Mink d).t ≤ N - 3 / 2 * (κ * N) := U.le_time_iff.1 h
    calc Real.exp (U.v (x : Mink d).t) ≤ Real.exp y * Real.exp (-(κ * N)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hFx) (Real.exp_pos _).le
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]; linarith [lg.b5]
  have hxH : (x : Mink d) ∈ H := ⟨h, by linarith [lg.ro]⟩
  have hvN : U.v (x : Mink d).t ≤ N := by
    by_contra hc
    exact h4 x hx ((mQ _).2 ⟨⟨x.2, h1 hx⟩, hxH, not_le.1 hc⟩)
  have h7 := h5 x hx ((mR _).2 ⟨x.2, hxH, hvN⟩)
  have h8 : Wf lam = (Sf lam hl).W := dite_eq_left hl
  rw [h8] at h7
  refine ((hSf lam hl).1.le x hxH hvN hro).trans ?_
  have hF0 : 0 < F (gl lam) x := by linarith
  have h9 : 3 / 2 * Real.exp (N + A) * (a / m + Real.exp (-(κ / 2 * N))) ≤ Real.exp y := by
    have g1 : (a : ℝ) / m ≤ 2 * Real.exp y / n + Real.exp (-(κ * N)) := by
      rw [div_le_iff₀ m0', add_mul]
      have g2 : 2 * (k : ℝ) * m / n ≤ 2 * Real.exp y / n * m := by
        rw [div_mul_eq_mul_div]; gcongr
      have g3 : 1 ≤ Real.exp (-(κ * N)) * m := by
        rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]; linarith
      linarith
    have e2 : 7 ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have := Real.exp_one_gt_d9
      nlinarith
    have g4 : Real.exp (N + A) * (2 * Real.exp y / n) ≤ 2 / 7 * Real.exp y := by
      rw [mul_div_assoc', div_le_iff₀ n0]
      have g5 : Real.exp (N + A) * 7 ≤ n := by
        refine le_trans ?_ n1
        rw [show N + A + 2 = (N + A) + 2 by ring, Real.exp_add (N + A) 2]; gcongr
      have := mul_le_mul_of_nonneg_left g5 (Real.exp_pos y).le
      linarith
    have g6 : Real.exp (N + A) * Real.exp (-(κ / 2 * N)) ≤ 1 / 7 * Real.exp y := by
      have : 7 * (Real.exp (N + A) * Real.exp (-(κ / 2 * N))) ≤ Real.exp y := by
        calc _ ≤ Real.exp 2 * (Real.exp (N + A) * Real.exp (-(κ / 2 * N))) := by gcongr
          _ = Real.exp (2 + (N + A + -(κ / 2 * N))) := by simp only [Real.exp_add]
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      linarith
    have g7 : Real.exp (-(κ * N)) ≤ Real.exp (-(κ / 2 * N)) := Real.exp_le_exp.2 (by linarith)
    have g8 := mul_le_mul_of_nonneg_left g1 (Real.exp_pos (N + A)).le
    have g9 := mul_le_mul_of_nonneg_left g7 (Real.exp_pos (N + A)).le
    linarith [Real.exp_pos y]
  calc 3 / 2 * Real.exp (N + A) * F (gl lam) x * (Sf lam hl).W x ≤ 3 / 2 * Real.exp (N + A) * F (gl lam) x * (a / m + Real.exp (-(κ / 2 * N))) := by gcongr
    _ = (3 / 2 * Real.exp (N + A) * (a / m + Real.exp (-(κ / 2 * N)))) * F (gl lam) x := by ring
    _ ≤ _ := by gcongr

end UniverseBirth.Ce
