/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthCell
public import UniverseBirth.NoPeaks.NoBirthDesc

/-!
# The masses dominate the past of the points above the level
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace UniverseBirth.Ce

open Sel Fu

variable {d : ℕ} {ξ : ℝ}

lemma norm_le_coord {x : EuclideanSpace ℝ (Fin d)} {c : ℝ} (h : ∀ i, |x i| ≤ c) (hc : 0 ≤ c) : ‖x‖ ≤ d * c := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, c ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = d * c ^ 2 := by simp
    _ ≤ (d * c) ^ 2 := by
      rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
      rcases Nat.eq_zero_or_pos d with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ d := by exact_mod_cast h
        nlinarith

/-- The large cell of a point. -/
noncomputable def qx (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ := fun i => ⌊x i / (2 * h)⌋

/-- The mass point of a large cell. -/
noncomputable def cq (U : Mon d ξ) (N : ℝ) (q : Fin d → ℤ) : Mink d := (U.time N, WithLp.toLp 2 fun i => 2 * hN U N * q i)

lemma cq_x (U : Mon d ξ) (N : ℝ) (q : Fin d → ℤ) (i) : (cq U N q).x i = 2 * hN U N * q i := rfl

lemma qx_cq (U : Mon d ξ) (N : ℝ) (q : Fin d → ℤ) : qx (hN U N) (cq U N q).x = q := by
  have := hN_pos (U := U) (N := N)
  funext i
  rw [qx, cq_x, mul_div_cancel_left₀ _ (by positivity)]; exact Int.floor_intCast _

variable {U : Mon d ξ} {N : ℝ}

lemma cell_bd {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) (i) : 2 * h * qx h x i ≤ x i ∧ x i ≤ 2 * h * qx h x i + 2 * h := by
  have h1 := Int.floor_le (x i / (2 * h))
  have h2 := (Int.lt_floor_add_one (x i / (2 * h))).le
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  unfold qx; constructor <;> linarith

lemma bq_bd {q : Fin d → ℤ} {b : Mink d} (hb : b ∈ Bq U N q) (i) : 2 * hN U N * q i ≤ b.x i ∧ b.x i < 2 * hN U N * q i + hN U N := by
  have hh := hN_pos (U := U) (N := N)
  have h0 : ⌊b.x i / hN U N⌋ = 2 * q i := hb.2.2 i
  have h1 := Int.floor_le (b.x i / hN U N)
  have h2 := Int.lt_floor_add_one (b.x i / hN U N)
  rw [h0] at h1 h2
  push_cast at h1 h2
  rw [le_div_iff₀ hh] at h1
  rw [div_lt_iff₀ hh] at h2
  constructor <;> linarith

/-- The points of a thin cell are below the points of the level in the large cell. -/
lemma bq_le {q : Fin d → ℤ} {b p : Mink d} (hb : b ∈ Bq U N q) (hp : p.t = U.time N) (hq : qx (hN U N) p.x = q) : b ≤ p ∧ b.t < p.t := by
  have hh := hN_pos (U := U) (N := N)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h1 : ‖p.x - b.x‖ ≤ d * (2 * hN U N) := norm_le_coord (fun i => by
    have h2 := cell_bd hh p.x i
    have h3 := bq_bd hb i
    rw [hq] at h2
    change |p.x i - b.x i| ≤ _
    rw [abs_le]; constructor <;> linarith) (by positivity)
  have h2 := hb.2.1
  have h3 : 0 ≤ d * hN U N := by positivity
  refine ⟨show ‖p.x - b.x‖ ≤ p.t - b.t from ?_, ?_⟩ <;> rw [hp] <;> linarith

/-- Points of different thin cells are not comparable. -/
lemma bq_inc {q q' : Fin d → ℤ} (hq : q ≠ q') {b b' : Mink d} (hb : b ∈ Bq U N q) (hb' : b' ∈ Bq U N q') : ¬ b ≤ b' := fun h => by
  have hh := hN_pos (U := U) (N := N)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
  have h1 : ‖b'.x - b.x‖ ≤ b'.t - b.t := h
  have h2 : |b'.x i - b.x i| ≤ ‖b'.x - b.x‖ := by simpa using PiLp.norm_apply_le (b'.x - b.x) i
  have h3 := hb.1; have h4 := hb'.2.1
  have h5 := bq_bd hb i; have h6 := bq_bd hb' i
  have h7 : b'.t - b.t < hN U N / 2 := by linarith
  obtain ⟨h8, h9⟩ := abs_le.1 (h2.trans h1)
  rcases lt_or_gt_of_ne hi with h | h
  · have : (q i : ℝ) + 1 ≤ q' i := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * hN U N by positivity)
    linarith
  · have : (q' i : ℝ) + 1 ≤ q i := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * hN U N by positivity)
    linarith

/-- A point of the level between two points. -/
lemma cross {t : ℝ} {y z : Mink d} (h : y ≤ z) (h1 : y.t ≤ t) (h2 : t < z.t) :
    ∃ p : Mink d, p.t = t ∧ y ≤ p ∧ p ≤ z ∧ ‖p.x - y.x‖ ≤ t - y.t := by
  have h0 : ‖z.x - y.x‖ ≤ z.t - y.t := h
  have h3 : 0 < z.t - y.t := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (t - y.t) / (z.t - y.t) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) h3.le
  have s1 : s ≤ 1 := by rw [hs, div_le_one h3]; linarith
  have e : s * (z.t - y.t) = t - y.t := by rw [hs]; field_simp
  have k1 : ‖(y.x + s • (z.x - y.x)) - y.x‖ ≤ t - y.t := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg s0, ← e]; gcongr
  refine ⟨(t, y.x + s • (z.x - y.x)), rfl, k1, ?_, k1⟩
  change ‖z.x - (y.x + s • (z.x - y.x))‖ ≤ z.t - t
  have e2 : z.x - (y.x + s • (z.x - y.x)) = (1 - s) • (z.x - y.x) := by rw [sub_smul, one_smul]; abel
  rw [e2, norm_smul, Real.norm_of_nonneg (by linarith)]
  have := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1 - s by linarith)
  linarith

/-- **Cauchy–Schwarz for the light rays.** -/
lemma ray {s t : ℝ} (hs : U.η₁ ≤ s) (hst : s ≤ t) : (t - s) ^ 2 ≤ 3 * (U.v t - U.v s) * (U.si t - U.si s) := by
  have hv := U.v_strictMono.monotone hst
  have key : ∀ c : ℝ, 0 < c → 2 * (t - s) ≤ c * (U.v t - U.v s) + 3 / c * (U.si t - U.si s) := fun c hc => by
    have hd := fun x => (((U.deriv_v x).const_mul c).fun_add ((U.deriv_si x).const_mul (3 / c))).fun_sub ((hasDerivAt_id' x).const_mul 2)
    have h1 : MonotoneOn (fun x => c * U.v x + 3 / c * U.si x - 2 * x) (Icc s t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hd x).deriv]
      have hx := interior_subset hx
      have h2 := U.el_le_La (hs.trans hx.1)
      have hg := U.g_pos x
      have h3 : U.el x = (U.g x)⁻¹ ^ 2 := rfl
      have h4 : (U.g x)⁻¹ ≤ 3 * (U.g x * U.La x) := by
        have := mul_le_mul_of_nonneg_left h2 hg.le
        rw [h3] at this
        have e : U.g x * (U.g x)⁻¹ ^ 2 = (U.g x)⁻¹ := by field_simp
        rw [e] at this; linarith
      have h5 : 2 ≤ c * U.g x + (U.g x)⁻¹ / c := by
        have e : c * U.g x + (U.g x)⁻¹ / c - 2 = (c * U.g x - 1) ^ 2 / (c * U.g x) := by field_simp; ring
        have : 0 ≤ (c * U.g x - 1) ^ 2 / (c * U.g x) := by positivity
        linarith
      have h6 : (U.g x)⁻¹ / c ≤ 3 / c * (U.g x * U.La x) := by
        rw [div_mul_eq_mul_div]; gcongr
      linarith
    have h2 := h1 (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
    dsimp only at h2; linarith
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have hv' := U.v_strictMono hlt
  have hR : 0 < t - s := by linarith
  have h1 := key ((t - s) / (U.v t - U.v s)) (div_pos hR (by linarith))
  have e : (t - s) / (U.v t - U.v s) * (U.v t - U.v s) = t - s := div_mul_cancel₀ _ (by linarith)
  have e2 : 3 / ((t - s) / (U.v t - U.v s)) = 3 * (U.v t - U.v s) / (t - s) := by field_simp
  rw [e, e2, div_mul_eq_mul_div] at h1
  have h2 : t - s ≤ 3 * (U.v t - U.v s) * (U.si t - U.si s) / (t - s) := by linarith
  rw [le_div_iff₀ hR] at h2
  linarith

variable {L E : ℝ} {k₀ n I : ℕ}

/-- **Domination**: one mass is felt in the whole past of its cell. -/
theorem G1_ge (hE : 0 < E) (X : Ctx U L E k₀ N n) (hR : Rc U N) (hL : 3 * (d : ℝ) ≤ L) (hI : 3 ≤ I) {y p : Mink d} (hp : p.t = U.time N) (hyp : ‖p.x - y.x‖ ≤ p.t - y.t)
    (hy : (k₀ : ℝ) ≤ U.v y.t) : (2 * (L * U.La (U.time N))) ^ (-(d : ℝ) / 2) * Real.exp (U.v y.t - N - 1) ≤
      Jt.G1 (ww U L E N n) (ss U L N) n I (TT U (KN U L N) y.t) (y.x - (cq U N (qx (hN U N) p.x)).x) := by
  have hh := hN_pos (U := U) (N := N)
  have hL0 := X.L0
  have hyη := X.after hy
  have hyt : y.t ≤ U.time N := by have := norm_nonneg (p.x - y.x); rw [← hp]; linarith
  have hyN : U.v y.t ≤ N := by have := U.v_strictMono.monotone hyt; rwa [U.v_time] at this
  have hLN := U.La_pos (hyη.trans hyt)
  obtain ⟨τN, hτN⟩ : ∃ τN, τN = L * U.La (U.time N) := ⟨_, rfl⟩
  have eN : TT U (KN U L N) (U.time N) = τN := by rw [X.TT_N, hτN]
  have τ0 : 0 < τN := by rw [hτN]; positivity
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = TT U (KN U L N) y.t := ⟨_, rfl⟩
  have eτ : τ - τN = U.si (U.time N) - U.si y.t := by rw [hτ, ← eN, TT, TT]; ring
  have hτge : τN ≤ τ := by rw [hτ, ← eN]; exact TT_mono U _ hyη hyt
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = N - U.v y.t := ⟨_, rfl⟩
  have Δ0 : 0 ≤ Δ := by rw [hΔ]; linarith
  have r1 := ray hyη hyt
  rw [U.v_time, ← hΔ, ← eτ] at r1
  -- the time grows slowly
  have g1 : τ ≤ Real.exp (Δ / L) * τN := by
    have hd := fun x => ((U.deriv_v x).div_const L).exp.fun_mul (d_TT (U := U) (K := KN U L N) x)
    have h1 : MonotoneOn (fun x => Real.exp (U.v x / L) * TT U (KN U L N) x) (Icc y.t (U.time N)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hd x).deriv]
      have hx := interior_subset hx
      have h2 := X.lev.rc x (hy.trans (U.v_strictMono.monotone hx.1)) (by have := U.v_strictMono.monotone hx.2; rwa [U.v_time] at this)
      have hg := U.g_pos x
      change _ ≤ TT U (KN U L N) x at h2
      have h3 : U.La x ≤ TT U (KN U L N) x / L := by rw [le_div_iff₀ (by linarith)]; linarith
      have h4 : 0 ≤ Real.exp (U.v x / L) * U.g x * (TT U (KN U L N) x / L - U.La x) := mul_nonneg (by positivity) (by linarith)
      have e : Real.exp (U.v x / L) * (U.g x / L) * TT U (KN U L N) x + Real.exp (U.v x / L) * -(U.g x * U.La x) =
        Real.exp (U.v x / L) * U.g x * (TT U (KN U L N) x / L - U.La x) := by ring
      rw [e]; exact h4
    have h2 := h1 (left_mem_Icc.2 hyt) (right_mem_Icc.2 hyt) hyt
    dsimp only at h2
    rw [U.v_time, eN, ← hτ] at h2
    have e : Real.exp (N / L) = Real.exp (U.v y.t / L) * Real.exp (Δ / L) := by rw [← Real.exp_add, hΔ]; congr 1; ring
    rw [e, mul_assoc] at h2
    exact le_of_mul_le_mul_left h2 (Real.exp_pos _)
  obtain ⟨x, hx⟩ : ∃ x, x = y.x - (cq U N (qx (hN U N) p.x)).x := ⟨_, rfl⟩
  rw [← hx, ← hτ, ← hτN]
  -- the distance
  have hdist : ‖x‖ ≤ (U.time N - y.t) + d * (2 * hN U N) := by
    have h1 : ‖p.x - (cq U N (qx (hN U N) p.x)).x‖ ≤ d * (2 * hN U N) := norm_le_coord (fun i => by
      have h2 := cell_bd hh p.x i
      change |p.x i - 2 * hN U N * qx (hN U N) p.x i| ≤ _
      rw [abs_le]; constructor <;> linarith) (by positivity)
    have e : x = (p.x - (cq U N (qx (hN U N) p.x)).x) - (p.x - y.x) := by rw [hx]; abel
    rw [e]; refine (norm_sub_le _ _).trans ?_
    rw [hp] at hyp; linarith
  have hcell : 10 * (d * (2 * hN U N)) ^ 2 ≤ τN := by
    have hG := U.g_pos (U.time N)
    have h1 := U.el_le_La (hyη.trans hyt)
    have h2 : (d : ℝ) * (2 * hN U N) ≤ 1 / 6 * (U.g (U.time N))⁻¹ := by
      have : (d : ℝ) * (2 * hN U N) = d / (d + 1) * (1 / 6 * (U.g (U.time N))⁻¹) := by unfold hN; field_simp; ring
      rw [this]
      refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    calc 10 * (d * (2 * hN U N)) ^ 2 ≤ 10 * (1 / 6 * (U.g (U.time N))⁻¹) ^ 2 := by gcongr
      _ = 10 / 36 * U.el (U.time N) := by rw [Mon.el]; ring
      _ ≤ 1 * U.La (U.time N) := by linarith
      _ ≤ _ := by rw [hτN]; gcongr; linarith
  have hsq : ‖x‖ ^ 2 ≤ 10 / 3 * Δ * (τ - τN) + τN := by
    have h1 := pow_le_pow_left₀ (norm_nonneg x) hdist 2
    have h2 : ((U.time N - y.t) + d * (2 * hN U N)) ^ 2 ≤ 10 / 9 * (U.time N - y.t) ^ 2 + 10 * (d * (2 * hN U N)) ^ 2 := by
      have := sq_nonneg ((U.time N - y.t) / 3 - 3 * (d * (2 * hN U N)))
      linarith
    linarith
  have τp : 0 < τ := by linarith
  have hexp : ‖x‖ ^ 2 / (4 * (τ + τN)) ≤ 5 / 6 * Δ + 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ Δ * τN := by positivity
    linarith
  -- the Gaussian function
  have hg : (2 * τN) ^ (-(d : ℝ) / 2) * Real.exp (U.v y.t - N - 1) ≤ gauss (τ + τN) x := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have h1 : (Real.exp (Δ / L) * (2 * τN)) ^ (-(d : ℝ) / 2) ≤ (τ + τN) ^ (-(d : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have : 1 ≤ Real.exp (Δ / L) := Real.one_le_exp (by positivity)
      have := mul_le_mul_of_nonneg_right this τ0.le
      linarith
    rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul] at h1
    have h2 : Δ / L * d ≤ 1 / 3 * Δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hL Δ0
      linarith
    unfold gauss
    calc _ ≤ (2 * τN) ^ (-(d : ℝ) / 2) * (Real.exp (Δ / L * (-(d : ℝ) / 2)) * Real.exp (-(‖x‖ ^ 2 / (4 * (τ + τN))))) := by
          rw [← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          rw [hΔ] at *; linarith
      _ = (Real.exp (Δ / L * (-(d : ℝ) / 2)) * (2 * τN) ^ (-(d : ℝ) / 2)) * Real.exp (-(‖x‖ ^ 2 / (4 * (τ + τN)))) := by ring
      _ ≤ _ := by gcongr
  refine hg.trans ?_
  have hs : ∀ ν < n, 0 < ss U L N ν := fun ν hν => ss_pos X hν
  have e0 : ss U L N 0 = τN := by rw [ss, Nat.cast_zero, sub_zero, eN]
  have pos : ∀ ν < n, ∀ i, 0 ≤ (1 / 4 : ℝ) ^ i * gauss (τ + 4 ^ i * ss U L N ν) x := fun ν hν i => by
    have := hs ν hν
    unfold gauss; positivity
  have w0 : 1 ≤ ww U L E N n 0 := by
    have := (ww_ge hE X 0).1
    unfold ww; rw [if_pos rfl]; linarith
  have h1 : gauss (τ + τN) x ≤ mix (ss U L N 0) I τ x := by
    have := Finset.single_le_sum (f := fun i => (1 / 4 : ℝ) ^ i * gauss (τ + 4 ^ i * ss U L N 0) x) (fun i _ => pos 0 X.n0 i) (Finset.mem_range.2 (show 0 < I by omega))
    simp only [pow_zero, one_mul, e0] at this
    rw [e0]; exact this
  have h2 : ww U L E N n 0 * mix (ss U L N 0) I τ x ≤ Jt.G1 (ww U L E N n) (ss U L N) n I τ x :=
    Finset.single_le_sum (f := fun ν => ww U L E N n ν * mix (ss U L N ν) I τ x)
      (fun ν hν => mul_nonneg ((ww_ge hE X ν).1.trans_le (ww_ge hE X ν).2).le (Finset.sum_nonneg fun i _ => pos ν (Finset.mem_range.1 hν) i)) (Finset.mem_range.2 X.n0)
  have h3 : 0 ≤ mix (ss U L N 0) I τ x := Finset.sum_nonneg fun i _ => pos 0 X.n0 i
  have := mul_le_mul_of_nonneg_right w0 h3
  linarith

end UniverseBirth.Ce
