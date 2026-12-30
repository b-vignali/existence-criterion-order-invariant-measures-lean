/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthApply
public import UniverseBirth.NoPeaks.NoBirthMain
public import UniverseBirth.NoPeaks.Reduction

/-!
# The criterion, without peaks of the density
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Ce

open Sel Fu

universe u

variable {d : ℕ} {ξ : ℝ}

/-- If `ℓ` tends to zero, so does `La`. -/
lemma la_small {U : Mon d ξ} (hg : ∀ G, ∀ᶠ η in atTop, G ≤ U.g η) : ∃ k : ℝ, ∀ t, k ≤ U.v t → U.La t ≤ 1 := by
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hg 2)
  obtain ⟨s, hs⟩ : ∃ s, s = max s₀ U.η₁ := ⟨_, rfl⟩
  have hs1 : U.η₁ ≤ s := hs ▸ le_max_right _ _
  have hel : ∀ t, s ≤ t → U.el t ≤ 1 / 4 := fun t ht => by
    have h1 := hs₀ t ((hs ▸ le_max_left _ _ : s₀ ≤ s).trans ht)
    have h2 : (U.g t)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos h1
    have h3 := inv_pos.2 (U.g_pos t)
    rw [Mon.el]; nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = U.g₀⁻¹ ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨U.v s + 2 * M + 1, fun t ht => ?_⟩
  have hst : s ≤ t := (U.v_strictMono.lt_iff_lt.1 (by linarith)).le
  have hd := fun x => ((U.deriv_La x).fun_mul (U.deriv_v x).exp).fun_sub ((U.deriv_v x).exp.const_mul (1 / 4))
  have h1 : AntitoneOn (fun x => U.La x * Real.exp (U.v x) - 1 / 4 * Real.exp (U.v x)) (Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x).deriv]
    have h2 := hel x (interior_subset hx).1
    have h3 : 0 ≤ U.g x * Real.exp (U.v x) * (1 / 4 - U.el x) := mul_nonneg (by have := U.g_pos x; positivity) (by linarith)
    linarith
  have h2 := h1 (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  dsimp only at h2
  have h3 : U.La s ≤ M := hM ▸ U.La_le hs1
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (U.v s)).le
  have h5 : Real.exp (U.v s) * (2 * M + 2) ≤ Real.exp (U.v t) := by
    calc Real.exp (U.v s) * (2 * M + 2) ≤ Real.exp (U.v s) * Real.exp (2 * M + 1) := by
          gcongr; linarith [Real.add_one_le_exp (2 * M + 1)]
      _ = Real.exp (U.v s + (2 * M + 1)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h6 := Real.exp_pos (U.v s)
  have h7 : U.La t * Real.exp (U.v t) ≤ 1 * Real.exp (U.v t) := by linarith [Real.exp_pos (U.v t)]
  exact le_of_mul_le_mul_right h7 (Real.exp_pos _)

/-- The last scale of the tails. -/
lemma exists_I (d : ℕ) (w s : ℕ → ℝ) (n : ℕ) (hw : ∀ ν, 0 ≤ w ν) (hs : ∀ ν < n, 0 < s ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ I, 3 ≤ I ∧ 0 ≤ Jt.fl d w s n I ∧ Jt.fl d w s n I ≤ ε := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ ν ∈ Finset.range n, w ν * s ν ^ (-(d : ℝ) / 2) := ⟨_, rfl⟩
  have h1 : Tendsto (fun I : ℕ => W * 16 * ((I : ℝ) * (1 / 4) ^ I)) atTop (𝓝 (W * 16 * 0)) :=
    (tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h1
  obtain ⟨I, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 3)).exists
  refine ⟨I, h3, Finset.sum_nonneg fun ν hν => mul_nonneg (hw ν) (Finset.sum_nonneg fun i _ => ?_), le_trans ?_ h2.le⟩
  · have := hs ν (Finset.mem_range.1 hν)
    split_ifs <;> positivity
  rw [Jt.fl, hW, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun ν hν => ?_
  have hsν := hs ν (Finset.mem_range.1 hν)
  have h4 : ∀ i ∈ Finset.range I, (if I ≤ i + 2 then (1 / 4 : ℝ) ^ i * (4 ^ i * s ν) ^ (-(d : ℝ) / 2) else 0) ≤ 16 * (1 / 4) ^ I * s ν ^ (-(d : ℝ) / 2) := fun i _ => by
    split_ifs with h
    · have h5 : (1 / 4 : ℝ) ^ i ≤ 16 * (1 / 4) ^ I := by
        have : (1 / 4 : ℝ) ^ (i + 2) ≤ (1 / 4) ^ I := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
        rw [pow_add] at this; linarith
      have h6 : (4 ^ i * s ν) ^ (-(d : ℝ) / 2) ≤ s ν ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hsν (le_mul_of_one_le_left hsν.le (one_le_pow₀ (by norm_num))) (by linarith)
      gcongr
    · positivity
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ h4) (hw ν)).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul]; ring

/-- The constant `L`. -/
lemma exists_L (d : ℕ) {A C₀ : ℝ} (hA : 1 ≤ A) : ∃ L : ℝ, 1760 ≤ L ∧ 3 * (d : ℝ) ≤ L ∧ √(110 / L) * ll (A * L) ^ 2 ≤ 1 ∧
    40 * (110 / L) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2 := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).bound one_pos
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).eventually_ge_atTop (max 7 (5 + Real.log (40 * (A + 2))))
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := (h1.and (h2.and ((eventually_ge_atTop (1760 : ℝ)).and ((eventually_ge_atTop (3 * (d : ℝ))).and
    (eventually_ge_atTop (2 * (40 * 110 * (10 ^ 38 * C₀ ^ 2)))))))).exists
  have L0 : 0 < L := by linarith
  refine ⟨L, h3, h4, ?_, ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, u = L ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
    rw [← hu] at h1 h2
    have u7 : 7 ≤ u := (le_max_left _ _).trans h2
    have u8 := (le_max_right _ _).trans h2
    have e : L = u ^ 8 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
    rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)] at h1
    have l1 := (le_abs_self _).trans h1
    have l2 : ll (A * L) ≤ 2 * u := by
      have : Real.log (40 * (A * L + 2)) ≤ Real.log (40 * (A + 2)) + Real.log L := by
        rw [← Real.log_mul (by positivity) L0.ne']
        exact Real.log_le_log (by positivity) (by linarith)
      unfold ll; linarith
    have l0 : 0 ≤ ll (A * L) := by
      have := Real.log_nonneg (show 1 ≤ 40 * (A * L + 2) by have : 0 ≤ A * L := by positivity
                                                            linarith)
      unfold ll; linarith
    have l3 : √(110 / L) ≤ 11 / u ^ 4 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_pow, ← pow_mul, ← e]; gcongr; norm_num
    calc √(110 / L) * ll (A * L) ^ 2 ≤ 11 / u ^ 4 * (2 * u) ^ 2 := by gcongr
      _ = 44 / u ^ 2 := by field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  · rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ L0]; linarith

variable {U : Mon d ξ} {κ L E N : ℝ} {k₀ n I : ℕ} {δ K v W₀ : ℝ} {P : ℕ} {K₀ C₀ Cg Cp : ℝ}

/-- The data of a pattern. -/
lemma cf_mk (hC₀ : 1 ≤ C₀) (hκ : 0 < κ) (hξ : (d : ℝ) * ξ ≤ κ / 2000) (X : Ctx U L E k₀ N n) (hR : Rc U N) (E0 : 0 < E) (c1 : √(110 / L) * ll E ^ 2 ≤ 1) (c2 : 40 * (110 / L) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2)
    (c3 : 40 * (1 / (k₀ : ℝ)) * (10 ^ 38 * C₀ ^ 2) ≤ 1 / 2) (δ0 : 0 < δ) (δ1 : 2 * (v ^ P)⁻¹ ≤ δ) (hI : 3 ≤ I)
    (hfl : 0 ≤ Jt.fl d (ww U L E N n) (ss U L N) n I ∧ Mb d L K * Jt.fl d (ww U L E N n) (ss U L N) n I ≤ δ)
    (hδ : 4 * La' C₀ E * δ ≤ 1) (hv : (k₀ : ℝ) ≤ v)
    (hlo : ∀ t, (k₀ : ℝ) ≤ U.v t → U.v t ≤ W₀ → 4 * Mb d L K * TT U (KN U L N) t ^ (-(d : ℝ) / 2) ≤ δ)
    (hhi : (4 * Mb d L K * 3 ^ ((d : ℝ) / 2) + 1) * (2 * La' C₀ E) ≤ Real.exp (κ * W₀ / 2000)) {l : ℕ} {g : (Fin d → ℤ) → ℕ} (hg : Pat U N K l g) :
    Cf U C₀ κ L E N k₀ n I δ (Qg U N g) (mg U L N g) v P := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hL0 := X.L0
  have hs := sum_mg (L := L) (by linarith) hR hg
  have hΛ : 1 ≤ La' C₀ E := Real.one_le_exp (by positivity)
  refine ⟨X, E0, c1, c2, c3, δ0, δ1, fun q _ => mg_pos (by linarith) hR g q, hI, ?_, fun t t1 t2 => ?_⟩
  · rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right hs hfl.1).trans hfl.2
  have hvt := hv.trans t1
  obtain ⟨T0, T1, -⟩ := X.clock hvt t2
  have hp : 0 ≤ TT U (KN U L N) t ^ (-(d : ℝ) / 2) := by positivity
  have h1 : 4 * (∑ q ∈ Qg U N g, mg U L N g q) * TT U (KN U L N) t ^ (-(d : ℝ) / 2) ≤ 4 * Mb d L K * TT U (KN U L N) t ^ (-(d : ℝ) / 2) := by gcongr
  have hvt0 : 0 ≤ U.v t := le_trans (Nat.cast_nonneg _) hvt
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt (U.v t) W₀ with h | h
  · have h2 := hlo t hvt h
    have h3 : 1 ≤ Real.exp (κ * U.v t / 1000) := Real.one_le_exp (by positivity)
    have h4 := mul_le_mul_of_nonneg_right (show δ + 4 * (∑ q ∈ Qg U N g, mg U L N g q) * TT U (KN U L N) t ^ (-(d : ℝ) / 2) ≤ 2 * δ by linarith) (show 0 ≤ 2 * La' C₀ E by positivity)
    linarith
  · have hη := X.after hvt
    have hG := U.g_pos t
    have h2 := U.el_le_La hη
    have h3 : U.La t ≤ TT U (KN U L N) t := by
      have := U.La_pos hη
      have : 110 * U.La t ≤ L * U.La t := by gcongr; linarith
      linarith
    have h4 : Real.exp (-(2 * (ξ * U.v t))) / 3 ≤ TT U (KN U L N) t := by
      have h5 : Real.exp (-(2 * (ξ * U.v t))) ≤ U.el t := by
        rw [Mon.el, show -(2 * (ξ * U.v t)) = -(ξ * U.v t) + -(ξ * U.v t) by ring, Real.exp_add, ← sq, Real.exp_neg]
        have := U.g_le t hη
        gcongr
      linarith
    have h5 : TT U (KN U L N) t ^ (-(d : ℝ) / 2) ≤ 3 ^ ((d : ℝ) / 2) * Real.exp (κ * U.v t / 2000) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)).trans ?_
      rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
      gcongr
      have := mul_le_mul_of_nonneg_right hξ hvt0
      linarith
    have hM : 0 ≤ Mb d L K := (Finset.sum_nonneg fun q _ => (mg_pos (L := L) (by linarith) hR g q).le).trans hs
    have h6 : 1 ≤ Real.exp (κ * U.v t / 2000) := Real.one_le_exp (by positivity)
    have h7 : δ ≤ 1 := by
      have : 1 * δ ≤ 4 * La' C₀ E * δ := by gcongr; linarith
      linarith
    have h8 : Real.exp (κ * W₀ / 2000) ≤ Real.exp (κ * U.v t / 2000) := by gcongr
    calc (δ + 4 * (∑ q ∈ Qg U N g, mg U L N g q) * TT U (KN U L N) t ^ (-(d : ℝ) / 2)) * (2 * La' C₀ E)
        ≤ (1 * Real.exp (κ * U.v t / 2000) + 4 * Mb d L K * (3 ^ ((d : ℝ) / 2) * Real.exp (κ * U.v t / 2000))) * (2 * La' C₀ E) := by
          refine mul_le_mul_of_nonneg_right (add_le_add (by linarith) (h1.trans (by gcongr))) (by positivity)
      _ = (4 * Mb d L K * 3 ^ ((d : ℝ) / 2) + 1) * (2 * La' C₀ E) * Real.exp (κ * U.v t / 2000) := by ring
      _ ≤ Real.exp (κ * U.v t / 2000) * Real.exp (κ * U.v t / 2000) := by gcongr; exact hhi.trans h8
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

variable (hc : Cst d K₀ C₀ Cg Cp) {Q : Finset (Mink d)} {m : Mink d → ℝ} (h : Cf U C₀ κ L E N k₀ n I δ Q m v P)
include hc h

lemma f_ge (hδ : δ ≤ 1) (p : Mink d) : δ / 2 ≤ Fq U C₀ K₀ L E N k₀ n I δ Q m p := by
  unfold Fq
  split_ifs with hp
  · have h1 := ((hc.bar h.E0 h.c1 h.c2 h.c3 h.X h.δ0 h.m0 h.I3 h.fl).1 p.t p.x hp.1 hp.2).1
    have h2 := hb_ge h.E0 h.X δ h.m0 (I := I) (p := (TT U (KN U L N) p.t, p.x)) (h.nu hc hp.1 hp.2).T0
    have h3 := (h.nu hc hp.1 hp.2).Θ1
    exact (div_le_div_of_nonneg_right (h2.trans (le_mul_of_one_le_left (h.δ0.le.trans h2) h3)) two_pos.le).trans h1
  · linarith [h.δ0]

lemma f_le {p : Mink d} (h1 : (k₀ : ℝ) + 1 ≤ U.v p.t) (h2 : U.v p.t ≤ N + 2)
    (h3 : 4 * (∑ q ∈ Q, m q) * TT U (KN U L N) p.t ^ (-(d : ℝ) / 2) ≤ δ) : Fq U C₀ K₀ L E N k₀ n I δ Q m p ≤ 4 * La' C₀ E * δ := by
  unfold Fq
  rw [ite_eq_left ⟨h1, h2⟩]
  have h4 := ((hc.bar h.E0 h.c1 h.c2 h.c3 h.X h.δ0 h.m0 h.I3 h.fl).1 p.t p.x h1 h2).2
  have h0 := h.nu hc h1 h2
  have h5 := hb_le h.E0 h.X (I := I) δ h.m0 h0.T0 p.x
  have h6 : 0 ≤ hb U L E N n I δ Q m (TT U (KN U L N) p.t, p.x) := h.δ0.le.trans (hb_ge h.E0 h.X δ h.m0 (I := I) (p := (TT U (KN U L N) p.t, p.x)) h0.T0)
  have h7 := mul_le_mul h0.ΘΛ (h5.trans (show _ ≤ 2 * δ by linarith)) h6 (Real.exp_pos _).le
  change _ ≤ La' C₀ E * (2 * δ) at h7
  refine h4.trans ((mul_le_mul_of_nonneg_left h7 two_pos.le).trans_eq (by ring))

end UniverseBirth.Ce
