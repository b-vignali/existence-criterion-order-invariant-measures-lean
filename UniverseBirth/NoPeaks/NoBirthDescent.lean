/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthBlocks
public import UniverseBirth.NoPeaks.NoBirthStart
public import UniverseBirth.Threshold.NoBirth.LowSets

/-!
# The descent, and the absence of a list

The barrier is a capped sum of kernels, one for each of the highest elements at the start.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

variable {d : ℕ} {ξ : ℝ}

namespace NDesc

open LowB (exp_num exp_num2)

variable {S : Set (Mink d)}

section Steps

variable {U : Reg d}

/-- The state at the level `y`: a down-set of about `e^y` elements under the barrier `f`. -/
structure St' (U : Reg d) (f : Mink d → ℝ) (y : ℝ) (D : Finset S) : Prop where
  lower : IsLowerSet (D : Set S)
  far : U.Far y D
  under : ∀ z ∈ D, ‖(z : Mink d).x‖ ≤ y ^ 4 → WPar.Und U f y (z : Mink d)
  card : |(D.card : ℝ) - Real.exp y| ≤ Real.exp (7 / 8 * y)

/-- **One step.** -/
lemma step' {f : Mink d → ℝ} {y : ℝ} (hy : 300 ≤ y) {D : Finset S} (hD : St' U f y D)
    (hB : Blocks S y D {z | ‖z.x‖ ≤ (y - Real.log 2) ^ 4 ∧ ¬ WPar.Und U f (y - Real.log 2) z})
    (hf : ∀ z, WPar.Und U f y z → U.v z.t ≤ (y - Real.log 2) ^ (4 / 3 : ℝ)) (B : Set S) :
    ∃ A ⊆ D, St' U f (y - Real.log 2) A ∧ massIn D B ≤ massIn A B + Real.exp (-(y / 2)) := by
  obtain ⟨H, R, W, hH, hRH, hfin, hcard, hDR, hbad, hab⟩ := hB
  obtain ⟨n1, n2⟩ := exp_num hy
  obtain ⟨-, n4, n5⟩ := exp_num2 y
  have hl := Real.log_two_lt_d9
  have p1 := Real.exp_pos y
  have p2 := Real.exp_pos (3 / 4 * y)
  have hc := abs_le.1 hD.card
  have herr : ((S ∩ R).ncard : ℝ) * Real.exp (-(4 * y)) + D.card / (4 * Real.exp (3 / 4 * y) ^ 2) ≤
      Real.exp (-(y / 2)) := by
    have h1 : ((S ∩ R).ncard : ℝ) * Real.exp (-(4 * y)) ≤ Real.exp (-(y / 2)) / 4 := by
      refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_
      have h4 : 4 ≤ Real.exp (3 / 2 * y) := by linarith [Real.add_one_le_exp (3 / 2 * y)]
      rw [← Real.exp_add, show -(y / 2) = 2 * y + -(4 * y) + 3 / 2 * y by ring, Real.exp_add _ (3 / 2 * y)]
      nlinarith [Real.exp_pos (2 * y + -(4 * y))]
    have h2 : (D.card : ℝ) / (4 * Real.exp (3 / 4 * y) ^ 2) ≤ Real.exp (-(y / 2)) / 2 := by
      have e : Real.exp (-(y / 2)) / 2 * (4 * Real.exp (3 / 4 * y) ^ 2) = 2 * Real.exp y := by
        have : Real.exp (-(y / 2)) * Real.exp (3 / 4 * y) ^ 2 = Real.exp y := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        linear_combination 2 * this
      rw [div_le_iff₀ (by positivity), e]; linarith
    linarith [Real.exp_pos (-(y / 2))]
  have hlt : Real.exp (-(y / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨A, hAD, hA, hAc, hAW, hAm⟩ := descentStep (Mink d) S H R D W (1 / y ^ 4) (Real.exp (-(4 * y)))
    (Real.exp (3 / 4 * y)) hD.lower hH hRH hfin hDR hbad p2 (by linarith) (herr.trans_lt hlt) B
  have hy' : 0 ≤ y - Real.log 2 := by linarith
  refine ⟨A, hAD, ⟨hA, fun z hz hzx => ?_, fun z hz hzx => ?_, ?_⟩, hAm.trans (by linarith)⟩
  · by_cases h : ‖(z : Mink d).x‖ ≤ y ^ 4
    · have h1 := hf _ (hD.under z (hAD hz) h)
      refine h1.trans ?_
      have h2 := Real.rpow_le_rpow (by positivity) hzx.le (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      refine le_trans (le_of_eq ?_) h2
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy']; norm_num
    · exact hD.far z (hAD hz) (not_le.1 h)
  · by_contra hcon
    obtain ⟨h1, h2⟩ := hab (z : Mink d) ⟨hzx, hcon⟩
    exact absurd (hAW z hz h1) (not_lt.2 h2)
  · rw [n5]
    have h1 := abs_le.1 hAc
    rw [abs_le]; constructor <;> linarith

/-- **The descent**, `n` steps from the level `v + n log 2` to the level `v`. -/
lemma steps' {f : Mink d → ℝ} {v : ℝ} (hv : 300 ≤ v) (n : ℕ) {D : Finset S}
    (hD : St' U f (v + n * Real.log 2) D)
    (hB : ∀ y, v ≤ y → y ≤ v + n * Real.log 2 → ∀ D : Finset S, St' U f y D →
      Blocks S y D {z | ‖z.x‖ ≤ (y - Real.log 2) ^ 4 ∧ ¬ WPar.Und U f (y - Real.log 2) z})
    (hf : ∀ y, v ≤ y → y ≤ v + n * Real.log 2 → ∀ z,
      WPar.Und U f y z → U.v z.t ≤ (y - Real.log 2) ^ (4 / 3 : ℝ)) (B : Set S) :
    ∃ A ⊆ D, St' U f v A ∧ massIn D B ≤ massIn A B + 3 * Real.exp (-(v / 2)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ i ≤ n, ∃ A ⊆ D, St' U f (v + ((n - i : ℕ) : ℝ) * Real.log 2) A ∧
      massIn D B ≤ massIn A B + 3 * Real.exp (-((v + ((n - i : ℕ) : ℝ) * Real.log 2) / 2)) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨D, subset_rfl, hD, by have := Real.exp_pos (-((v + ((n - 0 : ℕ) : ℝ) * Real.log 2) / 2)); linarith⟩
    | succ i ih =>
      intro hi
      obtain ⟨A, hAD, hA, hAm⟩ := ih (by omega)
      have e : ((n - i : ℕ) : ℝ) = ((n - (i + 1) : ℕ) : ℝ) + 1 := by
        rw [show n - i = n - (i + 1) + 1 by omega]; push_cast; ring
      have h0 : (0 : ℝ) ≤ ((n - (i + 1) : ℕ) : ℝ) := by positivity
      have h1 : v ≤ v + ((n - i : ℕ) : ℝ) * Real.log 2 := by rw [e]; nlinarith
      have h2 : v + ((n - i : ℕ) : ℝ) * Real.log 2 ≤ v + n * Real.log 2 := by
        have : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
        nlinarith
      obtain ⟨A', h3, h4, h5⟩   := step' (hv.trans h1) hA (hB _ h1 h2 A hA) (hf _ h1 h2) B
      have e2 : v + ((n - i : ℕ) : ℝ) * Real.log 2 - Real.log 2 = v + ((n - (i + 1) : ℕ) : ℝ) * Real.log 2 := by
        rw [e]; ring
      have h6 := (exp_num2 (v + ((n - i : ℕ) : ℝ) * Real.log 2)).1
      rw [e2] at h4 h6
      exact ⟨A', h3.trans hAD, h4, by linarith⟩
  obtain ⟨A, h1, h2, h3⟩ := key n le_rfl
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at h2 h3
  exact ⟨A, h1, h2, h3⟩

end Steps

/-! ### The barrier -/

/-- The sum before the cap. -/
noncomputable def Sm₀ (U : Mon d ξ) (K₀ δ : ℝ) (F : Finset (Mink d)) (m : Mink d → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  δ + ∑ x ∈ F, m x * Real.exp (kn U K₀ x.x p)

/-- The barrier. -/
noncomputable def Fb (U : Mon d ξ) (K₀ δ CF : ℝ) (F : Finset (Mink d)) (m : Mink d → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Sm₀ U K₀ δ F m p * (1 + CF⁻¹ * Sm₀ U K₀ δ F m p)⁻¹

variable {U : Mon d ξ} {K₀ δ CF T₀ e₀ : ℝ} {F : Finset (Mink d)} {m : Mink d → ℝ}

lemma cap_ge {M a CF : ℝ} (hCF : 0 < CF) (ha0 : 0 ≤ a) (hM : 2 * a ≤ M) (ha : 2 * a ≤ CF) : a ≤ M * (1 + CF⁻¹ * M)⁻¹ := by
  have hM0 : 0 ≤ M := by linarith
  have h1 : 0 ≤ CF⁻¹ * M := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
  have h2 : a * CF⁻¹ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hCF]; linarith
  have := mul_le_mul_of_nonneg_right h2 hM0
  linarith

lemma cap_le {M CF : ℝ} (hCF : 0 < CF) (hM : 0 ≤ M) : M * (1 + CF⁻¹ * M)⁻¹ ≤ CF ∧ M * (1 + CF⁻¹ * M)⁻¹ ≤ M := by
  have h1 : 0 ≤ CF⁻¹ * M := by positivity
  have h3 : CF * (CF⁻¹ * M) = M := by field_simp
  refine ⟨?_, mul_le_of_le_one_right hM (inv_le_one_of_one_le₀ (by linarith))⟩
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith

lemma le_Sm₀ (hm : ∀ x ∈ F, 0 < m x) (p) : δ ≤ Sm₀ U K₀ δ F m p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun x hx => (mul_pos (hm x hx) (Real.exp_pos _)).le)

/-- The barrier is a term. -/
lemma Fb_tm (hd : 1 ≤ d) (hδ : 0 < δ) (hCF : 0 < CF) (hm : ∀ x ∈ F, 0 < m x) (he : 400000 * e₀ ≤ 1)
    (hT : 0 < T₀) (hTe : 3 * U.g₀⁻¹ ^ 2 ≤ e₀ * T₀) {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hΩ : ∀ p ∈ Ω, U.η₁ ≤ p.1 ∧ T₀ ≤ ta U K₀ p.1) :
    ∃ s, IsTm U (3 * 200 ^ 2) (18 * 200 ^ 3 * (4000 * e₀)) (1 / 3072) Ω (Fb U K₀ δ CF F m) s := by
  have hH : 0 ≤ U.g₀⁻¹ ^ 2 := by positivity
  have he0 : 0 ≤ e₀ := by
    by_contra h
    have : e₀ * T₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le hT.le
    have := pow_pos (inv_pos.2 U.g₀_pos) 2
    linarith
  have hη : ∀ p ∈ Ω, U.η₁ ≤ p.1 := fun p hp => (hΩ p hp).1
  have hk : ∀ x : Mink d, IsTm U 200 (4000 * e₀) (1 / 3072) Ω (fun p => Real.exp (kn U K₀ x.x p))
      (fun p => Real.exp (kn U K₀ x.x p) * (lam₁ U K₀ p.1 + jj U K₀ p.1)) := fun x => by
    refine IsTm.of_pt (fun p => Real.exp (kn U K₀ x.x p) * knv U K₀ x.x p)
      (fun p => Real.exp (kn U K₀ x.x p) • (-(2 * (1 / 48 / ta U K₀ p.1) * kw U K₀ x.x p)) • (p.2 - x.x)) fun p hp => ?_
    obtain ⟨h1, h2⟩ := hΩ p hp
    have hτ : 0 < ta U K₀ p.1 := hT.trans_le h2
    refine kn_act (t := p.1) (x := p.2) hτ hd h1 he ?_
    rw [lam₁, jj, ← add_div, div_le_iff₀ hτ]
    have h3 := Mon.La_le h1
    have h4 := (Mon.Ja_bd h1).2
    have h5 := mul_le_mul_of_nonneg_left h2 he0
    linarith
  have h1 := IsTm.sum (Ω := Ω) F (by norm_num) (by positivity : 0 ≤ 4000 * e₀) hη
    (IsTm.const (U := U) (C := 200) (c := 1 / 3072) hδ (by positivity)) (fun x hx => (hk x).smul (hm x hx))
  exact ⟨_, h1.cap (inv_pos.2 hCF).le (by norm_num) (by positivity) (by linarith) hη⟩

/-- Bounds of the kernel. -/
lemma kn_le {x₀ : EuclideanSpace ℝ (Fin d)} {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : U.η₁ ≤ p.1) {Θ : ℝ} (hΘ : 0 < Θ)
    (h2 : 2 * U.g₀⁻¹ ^ 2 ≤ Θ) (h : Θ ≤ ta U K₀ p.1) : kn U K₀ x₀ p ≤ 1 - Real.log Θ / 64 := by
  have hτ := hΘ.trans_le h
  have h3 := Real.log_le_log hΘ h
  have h4 : jj U K₀ p.1 ≤ 1 := by rw [jj, div_le_one hτ]; linarith [(Mon.Ja_bd hp).2]
  obtain ⟨w0, w1, -⟩ := kw_bd (x₀ := x₀) (x := p.2) hτ
  have h5 : Real.log (kw U K₀ x₀ p) ≤ 0 := Real.log_nonpos w0.le w1
  rw [kn]; linarith

lemma le_kn {x₀ : EuclideanSpace ℝ (Fin d)} {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : U.η₁ ≤ p.1) {Θ : ℝ}
    (h1 : 1 ≤ ta U K₀ p.1) (h : ta U K₀ p.1 ≤ Θ) (hx : ‖p.2 - x₀‖ ≤ 1) : -(Real.log Θ / 64) - 1 ≤ kn U K₀ x₀ p := by
  have hτ : 0 < ta U K₀ p.1 := by linarith
  have h3 := Real.log_le_log hτ h
  have h4 : 0 ≤ jj U K₀ p.1 := div_nonneg (Mon.Ja_bd hp).1 hτ.le
  have h5 : -1 ≤ Real.log (kw U K₀ x₀ p) := by
    have h6 : 1 / 48 / ta U K₀ p.1 * ‖p.2 - x₀‖ ^ 2 ≤ 1 := by
      have h7 : 1 / 48 / ta U K₀ p.1 ≤ 1 := by rw [div_le_one hτ]; linarith
      exact (mul_le_of_le_one_left (sq_nonneg _) h7).trans (pow_le_one₀ (norm_nonneg _) hx)
    have h8 : 0 ≤ 1 / 48 / ta U K₀ p.1 * ‖p.2 - x₀‖ ^ 2 := by positivity
    rw [kw, Real.log_inv]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / 48 / ta U K₀ p.1 * ‖p.2 - x₀‖ ^ 2 by linarith)
    linarith
  rw [kn]; linarith

/-- An element under the barrier is not too late. -/
lemma und_le {f : Mink d → ℝ} {y c₀ : ℝ} (hy : 1 ≤ y) (hc : 0 ≤ c₀) (hη : U.v U.η₁ ≤ y) (hf : ∀ p, f p ≤ Real.exp c₀) {z : Mink d}
    (hz : WPar.Und U.toReg f y z) : U.v z.t ≤ y + 1 + c₀ := by
  rcases lt_or_ge (U.v z.t) (U.v U.η₁) with h | h
  · linarith
  have h1 := (hz h).trans (mul_le_mul_of_nonneg_left (hf z) (Real.exp_pos _).le)
  rw [← Real.exp_add] at h1
  have h2 := Real.exp_le_exp.1 h1
  have : 1 / y ≤ 1 := (div_le_one (by linarith)).2 hy
  linarith

/-- The constants of the barrier exist. -/
lemma exists_sm (d : ℕ) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) : ∃ e, 0 < e ∧ Sm d C e c := by
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * ((d : ℝ) + 1) * C := ⟨_, rfl⟩
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hKC : C ≤ K := by rw [hK]; nlinarith
  have hK1 : 1 ≤ K := hC.trans hKC
  obtain ⟨x, hx⟩ : ∃ x, x = c / 12000 := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hKK : K ≤ K ^ 2 := by nlinarith
  refine ⟨x ^ 2 / K ^ 2, by positivity, hC, by positivity, hc, hc1, ?_⟩
  have h1 : √(C * (x ^ 2 / K ^ 2)) ≤ x := by
    refine Real.sqrt_le_iff.2 ⟨hx0.le, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (hKC.trans hKK) (sq_nonneg x)
  have h2 : K ^ 2 * (x ^ 2 / K ^ 2) = x ^ 2 := by field_simp
  have h3 : x ^ 2 ≤ x := by nlinarith
  rw [← hK, h2]
  linarith

open NStart in
/-- The start is under the barrier: the elements that are not low. -/
lemma start_und {h J Θ : ℝ} (hh : 0 < h) (hh1 : √d * h ≤ 1) (hδ : 0 < δ) (hCF : 0 < CF) {F₀ Dn : Finset S}
    (hF₀ : ∀ x ∈ Dn, ∃ y ∈ F₀, ix h (y : Mink d) = ix h (x : Mink d) ∧ U.v (x : Mink d).t ≤ U.v (y : Mink d).t)
    (hτ : ∀ x ∈ Dn, U.η₁ ≤ (x : Mink d).t ∧ 1 ≤ ta U K₀ (x : Mink d).t ∧ ta U K₀ (x : Mink d).t ≤ Θ)
    {x : S} (hx : x ∈ Dn) (hxC : 2 * Real.exp (U.v (x : Mink d).t - J) ≤ CF) :
    Real.exp (U.v (x : Mink d).t - J) ≤ Fb U K₀ δ CF (F₀.map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun p => 2 * Real.exp (Real.log Θ / 64 + 1) * Real.exp (U.v p.t - J)) (x : Mink d) := by
  obtain ⟨y, hy, hc, hv⟩ := hF₀ x hx
  obtain ⟨t1, t2, t3⟩ := hτ x hx
  refine cap_ge hCF (Real.exp_pos _).le ?_ hxC
  have hd1 : ‖(x : Mink d).x - (y : Mink d).x‖ ≤ 1 :=
    (RDep.norm_sub_le_of_cell (j := ix h (x : Mink d)) hh (fun i => rfl) (fun i => congrFun hc i)).trans hh1
  have h1 := le_kn (x₀ := (y : Mink d).x) (p := (x : Mink d)) t1 t2 t3 hd1
  unfold Sm₀
  rw [Finset.sum_map]
  have h2 := Finset.single_le_sum (f := fun q : S => 2 * Real.exp (Real.log Θ / 64 + 1) * Real.exp (U.v (q : Mink d).t - J) *
    Real.exp (kn U K₀ (q : Mink d).x (x : Mink d))) (fun q _ => by positivity) hy
  refine le_trans ?_ (h2.trans (le_add_of_nonneg_left hδ.le))
  have h3 : Real.exp (U.v (x : Mink d).t - J) ≤ Real.exp (Real.log Θ / 64 + 1) * Real.exp (U.v (y : Mink d).t - J) *
      Real.exp (kn U K₀ (y : Mink d).x (x : Mink d)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc _ ≤ 2 * _ := mul_le_mul_of_nonneg_left h3 zero_le_two
    _ = _ := by ring

/-- The barrier is low at the end. -/
lemma Fb_low {J Θ Θ' M : ℝ} (hδ : 0 < δ) (hCF : 0 < CF) {F₀ : Finset S}
    (hM : ∑ x ∈ F₀, Real.exp (U.v (x : Mink d).t - J) ≤ M) (hΘ' : 0 < Θ') (h2 : 2 * U.g₀⁻¹ ^ 2 ≤ Θ')
    {p : Mink d} (hp : U.η₁ ≤ p.t) (h : Θ' ≤ ta U K₀ p.t) :
    Fb U K₀ δ CF (F₀.map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun p => 2 * Real.exp (Real.log Θ / 64 + 1) * Real.exp (U.v p.t - J)) p ≤
      δ + 2 * Real.exp (Real.log Θ / 64 + 1) * M * Real.exp (1 - Real.log Θ' / 64) := by
  refine (cap_le hCF (hδ.le.trans (le_Sm₀ (fun x _ => by positivity) _))).2.trans (add_le_add le_rfl ?_)
  rw [Finset.sum_map]
  have h1 : ∀ x ∈ F₀, 2 * Real.exp (Real.log Θ / 64 + 1) * Real.exp (U.v (x : Mink d).t - J) *
      Real.exp (kn U K₀ (x : Mink d).x p) ≤ 2 * Real.exp (Real.log Θ / 64 + 1) * Real.exp (U.v (x : Mink d).t - J) *
      Real.exp (1 - Real.log Θ' / 64) := fun x _ =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (kn_le hp hΘ' h2 h)) (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (Real.exp_pos _).le

/-- The conclusion at the last level. -/
lemma low_end {v V f : ℝ} (hv : 1 ≤ v) (hl : 2 ≤ Real.log v) (hf : f ≤ 2 * (v ^ (d + 4))⁻¹)
    (h : Real.exp V ≤ Real.exp (v + 1 / v) * f) : V ≤ v - (d + 3) * Real.log v := by
  have h1 := h.trans (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul two_ne_zero (by positivity), Real.log_inv, Real.log_pow] at h2
  have h3 : 1 / v ≤ 1 := (div_le_one (by linarith)).2 hv
  push_cast at h2
  linarith [Real.log_two_lt_d9]

end NDesc

end UniverseBirth
