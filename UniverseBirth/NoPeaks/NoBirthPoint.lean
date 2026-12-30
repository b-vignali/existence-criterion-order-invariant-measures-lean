/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoPeaks.NoBirthAct

/-!
# The sign of the divergence, for a barrier made from a solution of the heat equation

The barrier is `Θ (h (1 + K (y² + y p)) - L S)`, where `h` solves the heat equation with the clock `L`, `S h = |∇h|²`,
and `y = L Z` is small. All the quantities are normalized: they are polynomials in bounded variables, and the
constants come from the compactness of a box.
-/

@[expose] public section

namespace UniverseBirth

namespace Heat

/-- A polynomial is bounded on a box. -/
lemma box {n : ℕ} (F : (Fin n → ℝ) → ℝ) (hF : Continuous F) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v, (∀ i, |v i| ≤ B) → |F v| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := fun _ : Fin n => -B) (b := fun _ => B)).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨max 1 C, le_max_left _ _, fun v hv => (hC v ⟨fun i => (abs_le.1 (hv i)).1, fun i => (abs_le.1 (hv i)).2⟩).trans
    (le_max_right _ _)⟩

section Defs

/- `v = ε, η, ϖ, π₁, π₂, κ, z₁, z₂, ρ₁, ρ₂, σ₀, σ₁, σ₂, τ, γδ, δδ, u, w` -/
variable (k : ℝ) (v : Fin 18 → ℝ)

def j1 : ℝ := v 5 - 1 + v 6
def j2 : ℝ := -(v 5 - 1) + 2 * (v 5 - 1) * v 6 + v 7
def d0 : ℝ := v 1 ^ 2 + v 1 * v 2
def d1 : ℝ := 2 * v 1 ^ 2 * j1 v + v 1 * j1 v * v 2 + v 1 * v 3
def d2 : ℝ := 2 * v 1 ^ 2 * j1 v ^ 2 + 2 * v 1 ^ 2 * j2 v + v 1 * j2 v * v 2 + 2 * v 1 * j1 v * v 3 + v 1 * v 4
/-- In all these definitions, `k` stands for `K ε`. -/
def al : ℝ := 1 + k * v 0 * d0 v
def al1 : ℝ := k * d1 v - v 2 * al k v
def a1 : ℝ := al1 k v - v 1 * al k v * v 8 + (-(v 5 - 1) + v 0 * v 2) * v 1 * v 10 + v 0 * v 1 ^ 2 * v 11
def m1 : ℝ := k * d0 v - v 1 * v 10
def mm : ℝ := 1 + v 0 * m1 k v
def nn : ℝ := al k v ^ 2 * v 10 - 2 * al k v * (v 0 * v 1) * v 14 + (v 0 * v 1) ^ 2 * v 15
def b1 : ℝ := k * d2 v - 2 * v 0 * v 2 * k * d1 v + (v 0 * v 2 ^ 2 - v 3) * al k v - 2 * (v 0 * v 1) * al1 k v * v 8
  - (v 5 - 1) * v 1 * al k v * v 8 + v 0 * v 1 ^ 2 * al k v * v 9
  + ((v 5 - 1) + 2 * v 0 * v 2 * (v 5 - 1) - (v 0 ^ 2 * v 2 ^ 2 - v 0 * v 3)) * v 1 * v 10
  - 2 * (-(v 5 - 1) + v 0 * v 2) * (v 0 * v 1 ^ 2) * v 11 + (v 5 - 1) * (v 0 * v 1 ^ 2) * v 11 - v 0 ^ 2 * v 1 ^ 3 * v 12
def h1 : ℝ := v 5 * v 1 * (al k v * v 8 - v 0 * v 1 * v 13)

/-- The remainder in the coefficient of the derivative of `L`. -/
def psi : ℝ := -(v 10 * (2 * (m1 k v - a1 k v) + v 0 * (m1 k v - a1 k v) ^ 2 + v 5 * v 1 * nn k v)) +
  ((2 * k * d0 v + k ^ 2 * v 0 * d0 v ^ 2) * v 10 - 2 * al k v * v 1 * v 14 + v 0 * v 1 ^ 2 * v 15) * (mm k v - v 0 * a1 k v) +
  v 10 * (m1 k v - a1 k v)

lemma psi_eq (K : ℝ) : (K * (v 0 * (2 * v 1 + v 2)) - v 10) * ((mm k v - v 0 * a1 k v) ^ 2 + v 5 * (v 0 * v 1) * nn k v) +
      nn k v * (mm k v - v 0 * a1 k v) =
    v 0 * (K * (2 * v 1 + v 2) * ((mm k v - v 0 * a1 k v) ^ 2 + v 5 * (v 0 * v 1) * nn k v) + psi k v) := by
  simp only [psi]
  have e1 : nn k v = v 10 + v 0 * ((2 * k * d0 v + k ^ 2 * v 0 * d0 v ^ 2) * v 10 - 2 * al k v * v 1 * v 14 + v 0 * v 1 ^ 2 * v 15) := by
    simp only [nn, al]; ring
  have e2 : mm k v = 1 + v 0 * m1 k v := rfl
  obtain ⟨N, hN⟩ : ∃ N, N = nn k v := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (2 * k * d0 v + k ^ 2 * v 0 * d0 v ^ 2) * v 10 - 2 * al k v * v 1 * v 14 + v 0 * v 1 ^ 2 * v 15 := ⟨_, rfl⟩
  rw [← hX] at e1 ⊢
  rw [← hN] at e1 ⊢
  rw [e2]
  linear_combination (1 + v 0 * m1 k v - v 0 * a1 k v) * e1

/-- The remainder in the sum of the first order terms, divided by `ε²`. -/
def x1 (K : ℝ) (v : Fin 18 → ℝ) : ℝ := K * d1 v - v 2 * K * v 0 * d0 v - v 1 * K * v 0 * d0 v * v 8 + v 2 * v 1 * v 10 + v 1 ^ 2 * v 11
  + K * d2 v - 2 * v 2 * K * v 0 * d1 v + v 2 ^ 2 * al (K * v 0) v - v 3 * K * v 0 * d0 v - 2 * v 1 * al1 (K * v 0) v * v 8
  - (v 5 - 1) * v 1 * K * v 0 * d0 v * v 8 + v 1 ^ 2 * al (K * v 0) v * v 9
  + (2 * v 2 * (v 5 - 1) - v 0 * v 2 ^ 2 + v 3) * v 1 * v 10 - 2 * (-(v 5 - 1) + v 0 * v 2) * v 1 ^ 2 * v 11
  + (v 5 - 1) * v 1 ^ 2 * v 11 - v 0 * v 1 ^ 3 * v 12 + v 5 * v 1 * K * v 0 * d0 v * v 8 - v 5 * v 1 ^ 2 * v 13

lemma sum_eq (K : ℝ) (v : Fin 18 → ℝ) : a1 (K * v 0) v + b1 (K * v 0) v + h1 (K * v 0) v = -(v 2 + v 3) + v 0 * x1 K v := by
  simp only [a1, b1, h1, x1, al1, al]; ring

/-- All the remainders. -/
def phi (K : ℝ) (v : Fin 18 → ℝ) : ℝ :=
  -(v 2 + v 3) * (m1 (K * v 0) v + mm (K * v 0) v * (2 * (m1 (K * v 0) v - a1 (K * v 0) v) + v 0 * (m1 (K * v 0) v - a1 (K * v 0) v) ^ 2))
  + mm (K * v 0) v * (mm (K * v 0) v - v 0 * a1 (K * v 0) v) ^ 2 * x1 K v
  + mm (K * v 0) v * (v 5 * v 1 * nn (K * v 0) v) * (-a1 (K * v 0) v + b1 (K * v 0) v - h1 (K * v 0) v)
  - 2 * (mm (K * v 0) v - v 0 * a1 (K * v 0) v) ^ 2 * a1 (K * v 0) v ^ 2
  + 4 * mm (K * v 0) v ^ 3 * (mm (K * v 0) v - v 0 * a1 (K * v 0) v) * v 16 + 2 * mm (K * v 0) v ^ 4 * v 17
  - 2 * (v 5 * v 1 * nn (K * v 0) v) ^ 2

end Defs

lemma cont_psi : Continuous fun v : Fin 19 → ℝ => psi (v 18) (fun i => v (Fin.castSucc i)) := by
  unfold psi nn mm m1 a1 al1 al d1 d0 j1; fun_prop

lemma cont_phi (K : ℝ) : Continuous (phi K) := by
  unfold phi x1 b1 h1 nn mm m1 a1 al1 al d2 d1 d0 j2 j1; fun_prop

lemma cont_a1 : Continuous fun v : Fin 19 → ℝ => a1 (v 18) (fun i => v (Fin.castSucc i)) := by
  unfold a1 al1 al d1 d0 j1; fun_prop
lemma cont_m1 : Continuous fun v : Fin 19 → ℝ => m1 (v 18) (fun i => v (Fin.castSucc i)) := by
  unfold m1 d0; fun_prop
lemma cont_nn : Continuous fun v : Fin 19 → ℝ => nn (v 18) (fun i => v (Fin.castSucc i)) := by
  unfold nn al d0; fun_prop
lemma cont_b1 : Continuous fun v : Fin 19 → ℝ => b1 (v 18) (fun i => v (Fin.castSucc i)) := by
  unfold b1 al1 al d2 d1 d0 j2 j1; fun_prop

lemma pt_id {e a b χ lv ζ n q y u w m A Bb z h R E : ℝ} (hm : m ≠ 0) (hq : q * n = e * ζ) (hA : A = e * a / m)
    (hBb : Bb = (e * b + lv * (q * y)) / m) (hz : z = q * n / m ^ 2) (hh : h = e * χ / m) (hR : R = (1 - A) ^ 2 - z)
    (hE : E = (A - Bb) * R + 2 * (1 - A) ^ 2 * (Bb - A ^ 2) + lv * z * (1 - A) + 4 * (1 - A) * u + h * R + 2 * w - 2 * z ^ 2) :
    m ^ 4 * E = m * ((m - e * a) ^ 2 * (e * (a + b + χ))) + m * (e * ζ) * (e * (-a + b - χ)) +
        m * (lv * q) * (y * ((m - e * a) ^ 2 + e * ζ) + n * (m - e * a))
        - 2 * (m - e * a) ^ 2 * (e * a) ^ 2 + 4 * m ^ 3 * (m - e * a) * u + 2 * m ^ 4 * w - 2 * (e * ζ) ^ 2 := by
  have e2 : 1 - A = (m - e * a) / m := by rw [hA]; field_simp
  have e3 : lv * z * (1 - A) = lv * q * n * (1 - A) / m ^ 2 := by rw [hz]; ring
  rw [hE, e3, hR, e2, hz, hq, hBb, hh, hA]
  field_simp
  ring

/-- The end of the computation. -/
lemma fin_pt {e η ϖ π κ s u w K B C C1 C2 C3 C4 C6 a b n μ χ x Φ Ψ m A Bb z h R lv : ℝ} (hB : 1 ≤ B) (h0 : 0 ≤ e) (hη : 0 ≤ η)
    (hϖ : 0 ≤ ϖ) (hs : 1 ≤ η + ϖ) (hκ : 0 ≤ κ) (hκB : κ ≤ B) (hηB : η ≤ B) (hϖB : ϖ ≤ B) (hn : 0 ≤ n) (hlv : lv ≤ 2)
    (h11 : 1 ≤ C1) (hK : K = 4 * C1) (k1 : |Ψ| ≤ C1) (k2 : |a| ≤ C2) (k3 : |μ| ≤ C3) (k4 : n ≤ C4) (k6 : |Φ| ≤ C6)
    (hC : C * e ≤ 1) (hm : m = 1 + e * μ) (hsum : a + b + χ = -(ϖ + π) + e * x)
    (hps : (K * (e * (2 * η + ϖ)) - s) * ((m - e * a) ^ 2 + κ * (e * η) * n) + n * (m - e * a) =
      e * (K * (2 * η + ϖ) * ((m - e * a) ^ 2 + κ * (e * η) * n) + Ψ))
    (hphi : Φ = -(ϖ + π) * (μ + m * (2 * (μ - a) + e * (μ - a) ^ 2)) + m * (m - e * a) ^ 2 * x + m * (κ * η * n) * (-a + b - χ)
      - 2 * (m - e * a) ^ 2 * a ^ 2 + 4 * m ^ 3 * (m - e * a) * u + 2 * m ^ 4 * w - 2 * (κ * η * n) ^ 2)
    (hCC : C6 + 400 * (C2 + C3 + B ^ 2 * C4) + 8 * B ^ 2 * (12 * K * B + C1) ≤ C)
    (hA : A = e * a / m) (hBb : Bb = (e * b + lv * (κ * (e * η) * (K * (e * (2 * η + ϖ)) - s))) / m)
    (hz : z = κ * (e * η) * n / m ^ 2) (hh : h = e * χ / m) (hR : R = (1 - A) ^ 2 - z) :
    1 / 2 ≤ m ∧ m ≤ 2 ∧ 1 / 2 ≤ R ∧ (2 * C * e ^ 2 ≤ e * (ϖ + π) →
      ((A - Bb) * R + 2 * (1 - A) ^ 2 * (Bb - A ^ 2) + lv * z * (1 - A) + 4 * (1 - A) * (e ^ 2 * u) + h * R +
        2 * (e ^ 2 * w) - 2 * z ^ 2) * (R ^ 2)⁻¹ ≤ -(e * (ϖ + π) / 200)) := by
  have hC2 := (abs_nonneg _).trans k2
  have hC3 := (abs_nonneg _).trans k3
  have hC6 := (abs_nonneg _).trans k6
  have hC4 : 0 ≤ C4 := hn.trans k4
  have hKB : 0 ≤ K * B := mul_nonneg (by linarith) (by linarith)
  have hBC4 := mul_nonneg (sq_nonneg B) hC4
  have hBK := mul_nonneg (sq_nonneg B) (by linarith : 0 ≤ 12 * K * B + C1)
  have hκη : κ * η ≤ B ^ 2 := by rw [sq]; exact mul_le_mul hκB hηB hη (by linarith)
  have hκη0 := mul_nonneg hκ hη
  have hle : ∀ y Y : ℝ, |y| ≤ Y → 400 * Y ≤ C → |e * y| ≤ 1 / 400 := fun y Y h1 h2 => by
    rw [abs_mul, abs_of_nonneg h0]
    have := mul_le_mul_of_nonneg_left h1 h0
    have := mul_le_mul_of_nonneg_right h2 h0
    linarith
  have ea := abs_le.1 (hle a C2 k2 (by linarith))
  have eμ := abs_le.1 (hle μ C3 k3 (by linarith))
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = κ * η * n := ⟨_, rfl⟩
  have hζ0 : 0 ≤ ζ := by rw [hζ]; positivity
  have hζB : ζ ≤ B ^ 2 * C4 := by rw [hζ]; exact mul_le_mul hκη k4 hn (sq_nonneg B)
  have eζ := abs_le.1 (hle ζ (B ^ 2 * C4) (by rwa [abs_of_nonneg hζ0]) (by linarith))
  have eζ0 : 0 ≤ e * ζ := mul_nonneg h0 hζ0
  have hm1 : 1 / 2 ≤ m := by rw [hm]; linarith
  have hm2 : m ≤ 401 / 400 := by rw [hm]; linarith
  have hm0 : 0 < m := by linarith
  have hm9 : 399 / 400 ≤ m := by rw [hm]; linarith
  have e1 : κ * (e * η) * n = e * ζ := by rw [hζ]; ring
  have e2 : 1 - A = (m - e * a) / m := by rw [hA]; field_simp
  have hA1 : 99 / 100 ≤ 1 - A ∧ 1 - A ≤ 101 / 100 := by
    rw [e2, le_div_iff₀ hm0, div_le_iff₀ hm0]; constructor <;> linarith
  have hz1 : 0 ≤ z ∧ z ≤ 1 / 100 := by
    rw [hz, e1]; refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have q1 := pow_le_pow_left₀ (by norm_num) hm9 2
    norm_num at q1
    linarith only [q1, eζ.2]
  have hR1 : 1 / 2 ≤ R ∧ R ≤ 11 / 10 := by
    have q1 := pow_le_pow_left₀ (by norm_num) hA1.1 2
    have q2 := pow_le_pow_left₀ (by linarith only [hA1.1]) hA1.2 2
    norm_num at q1 q2
    rw [hR]; constructor <;> linarith only [q1, q2, hz1.1, hz1.2]
  refine ⟨hm1, by linarith, hR1.1, fun hbig => ?_⟩
  -- the coefficient of the derivative of `L`
  rw [e1] at hps
  obtain ⟨cf, hcf⟩ : ∃ cf, cf = K * (2 * η + ϖ) * ((m - e * a) ^ 2 + e * ζ) + Ψ := ⟨_, rfl⟩
  have hK0 : 0 < K := by linarith
  have hQ1 : 1 / 4 ≤ (m - e * a) ^ 2 + e * ζ ∧ (m - e * a) ^ 2 + e * ζ ≤ 2 := by
    have q1 := pow_le_pow_left₀ (by norm_num) (show 99 / 100 ≤ m - e * a by linarith only [hm9, ea.2]) 2
    have q2 := pow_le_pow_left₀ (by linarith only [hm9, ea.2]) (show m - e * a ≤ 101 / 100 by linarith only [hm2, ea.1]) 2
    norm_num at q1 q2
    constructor <;> linarith only [q1, q2, eζ0, eζ.2]
  have hcf0 : 0 ≤ cf := by
    have h1 : K * 1 * (1 / 4) ≤ K * (2 * η + ϖ) * ((m - e * a) ^ 2 + e * ζ) := by
      gcongr
      · linarith
      · exact hQ1.1
    have := (abs_le.1 k1).1
    rw [hcf]; linarith
  have hcf1 : cf ≤ 12 * K * B + C1 := by
    have h1 : K * (2 * η + ϖ) * ((m - e * a) ^ 2 + e * ζ) ≤ K * (3 * B) * 2 := by
      gcongr
      · linarith
      · exact hQ1.2
    have := (abs_le.1 k1).2
    rw [hcf]; linarith
  rw [← hcf] at hps
  have hT : lv * (κ * η * cf) ≤ 2 * (B ^ 2 * (12 * K * B + C1)) := by
    have h1 : κ * η * cf ≤ B ^ 2 * (12 * K * B + C1) := mul_le_mul hκη hcf1 hcf0 (sq_nonneg B)
    have h2 := mul_le_mul_of_nonneg_right hlv (mul_nonneg hκη0 hcf0)
    linarith
  obtain ⟨E, hE⟩ : ∃ E, E = (A - Bb) * R + 2 * (1 - A) ^ 2 * (Bb - A ^ 2) + lv * z * (1 - A) + 4 * (1 - A) * (e ^ 2 * u) + h * R +
        2 * (e ^ 2 * w) - 2 * z ^ 2 := ⟨_, rfl⟩
  have key : m ^ 4 * E = -(e * (ϖ + π)) + e ^ 2 * Φ + e ^ 2 * (m * (lv * (κ * η * cf))) := by
    have i1 := pt_id (e := e) (a := a) (b := b) (χ := χ) (lv := lv) (ζ := ζ) (n := n) (q := κ * (e * η)) (y := K * (e * (2 * η + ϖ)) - s)
      (u := e ^ 2 * u) (w := e ^ 2 * w) hm0.ne' e1 hA hBb hz hh hR hE
    rw [i1, hps, hsum, hphi, ← hζ]
    have e4 : m * (m - e * a) ^ 2 = 1 + e * (μ + m * (2 * (μ - a) + e * (μ - a) ^ 2)) := by
      have : m - e * a = 1 + e * (μ - a) := by rw [hm]; ring
      rw [this]
      linear_combination hm
    linear_combination (-(e * (ϖ + π))) * e4
  rw [← hE]
  have hk : m ^ 4 * E ≤ -(e * (ϖ + π) / 2) := by
    rw [key]
    have h1 := (abs_le.1 k6).2
    have h2 : m * (lv * (κ * η * cf)) ≤ 4 * (B ^ 2 * (12 * K * B + C1)) := by
      refine (mul_le_mul_of_nonneg_left hT hm0.le).trans ?_
      have := mul_le_mul_of_nonneg_right (show m ≤ 2 by linarith only [hm2]) hBK
      linarith only [this]
    have h3 : e ^ 2 * (Φ + m * (lv * (κ * η * cf))) ≤ e ^ 2 * C := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg e)
    linarith
  have hσ : 0 ≤ e * (ϖ + π) := le_trans (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg e)) hbig
  have hE0 : E ≤ -(e * (ϖ + π) / 8) := by
    have h1 : m ^ 4 ≤ 4 := (pow_le_pow_left₀ hm0.le hm2 4).trans (by norm_num)
    by_contra hcon
    push Not at hcon
    have h2 := mul_lt_mul_of_pos_left hcon (pow_pos hm0 4)
    have h4 := mul_le_mul_of_nonneg_right h1 hσ
    linarith only [h2, h4, hk]
  have hR0 : 0 < R := by linarith [hR1.1]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h5 := pow_le_pow_left₀ hR0.le hR1.2 2
  norm_num at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hσ
  linarith only [hE0, h6, hσ]

/-- **The sign, in normalized variables.** -/
theorem point (B : ℝ) (hB : 1 ≤ B) : ∃ K : ℝ, 1 ≤ K ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : Fin 18 → ℝ), (∀ i, |v i| ≤ B) → 0 ≤ v 0 → 0 ≤ v 1 → 0 ≤ v 2 →
    1 ≤ v 1 + v 2 → 0 ≤ v 5 → 0 ≤ nn (K * v 0) v → C * v 0 ≤ 1 → ∀ lv : ℝ, lv ≤ 2 →
    (|a1 (K * v 0) v| ≤ C ∧ |b1 (K * v 0) v| ≤ C ∧ |m1 (K * v 0) v| ≤ C ∧ nn (K * v 0) v ≤ C) ∧
    ∀ A Bb z h R m : ℝ, m = mm (K * v 0) v → A = v 0 * a1 (K * v 0) v / m →
      Bb = (v 0 * b1 (K * v 0) v + lv * (v 5 * (v 0 * v 1) * (K * (v 0 * (2 * v 1 + v 2)) - v 10))) / m →
      z = v 5 * (v 0 * v 1) * nn (K * v 0) v / m ^ 2 → h = v 0 * h1 (K * v 0) v / m → R = (1 - A) ^ 2 - z →
      1 / 2 ≤ m ∧ m ≤ 2 ∧ 1 / 2 ≤ R ∧ (2 * C * v 0 ^ 2 ≤ v 0 * (v 2 + v 3) →
      ((A - Bb) * R + 2 * (1 - A) ^ 2 * (Bb - A ^ 2) + lv * z * (1 - A) + 4 * (1 - A) * (v 0 ^ 2 * v 16) + h * R +
        2 * (v 0 ^ 2 * v 17) - 2 * z ^ 2) * (R ^ 2)⁻¹ ≤ -(v 0 * (v 2 + v 3) / 200)) := by
  obtain ⟨C1, h11, hC1⟩ := box _ cont_psi B
  obtain ⟨C2, h21, hC2⟩ := box _ cont_a1 B
  obtain ⟨C3, h31, hC3⟩ := box _ cont_m1 B
  obtain ⟨C4, h41, hC4⟩ := box _ cont_nn B
  obtain ⟨C5, h51, hC5⟩ := box _ cont_b1 B
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * C1 := ⟨_, rfl⟩
  have hBKp : 0 ≤ 12 * K * B + C1 := by
    have : 0 ≤ K * B := mul_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨C6, h61, hC6⟩ := box _ (cont_phi K) B
  refine ⟨K, by linarith, C6 + 400 * (C2 + C3 + B ^ 2 * C4) + 8 * B ^ 2 * (12 * K * B + C1) + C5 + K, by
    have := mul_nonneg (sq_nonneg B) (by linarith : 0 ≤ C4)
    have := mul_nonneg (sq_nonneg B) hBKp
    linarith, fun v hv h0 hη hϖ hs hκ hn hC lv hlv => ?_⟩
  have hBC4 := mul_nonneg (sq_nonneg B) (by linarith : 0 ≤ C4)
  have hBK := mul_nonneg (sq_nonneg B) hBKp
  obtain ⟨ε, hε⟩ : ∃ ε, ε = v 0 := ⟨_, rfl⟩
  have hKε : |K * v 0| ≤ B := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) h0)]
    have : K * v 0 ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by linarith) h0) hC
    linarith
  have hv' : ∀ i, |(Fin.snoc v (K * v 0) : Fin 19 → ℝ) i| ≤ B := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact hKε
    · rw [Fin.snoc_castSucc]; exact hv j
  have es : (fun i : Fin 18 => (Fin.snoc v (K * v 0) : Fin 19 → ℝ) (Fin.castSucc i)) = v := by
    funext i; rw [Fin.snoc_castSucc]
  have el : (Fin.snoc v (K * v 0) : Fin 19 → ℝ) 18 = K * v 0 := Fin.snoc_last (n := 18) (α := fun _ => ℝ) _ _
  have k1 := hC1 _ hv'; have k2 := hC2 _ hv'; have k3 := hC3 _ hv'; have k4 := hC4 _ hv'; have k5 := hC5 _ hv'
  simp only [es, el] at k1 k2 k3 k4 k5
  have k6 := hC6 v hv
  have hκB := (le_abs_self _).trans (hv 5)
  have hηB := (le_abs_self _).trans (hv 1)
  have hϖB := (le_abs_self _).trans (hv 2)
  have hB4 : C4 ≤ B ^ 2 * C4 := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hB)
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith [le_abs_self (nn (K * v 0) v)]⟩, ?_⟩
  intro A Bb z h R m hm hA hBb hz hh hR
  have hps := psi_eq (K * v 0) v K
  have hsum := sum_eq K v
  have hphi := phi.eq_1 K v
  obtain ⟨a, ha⟩ : ∃ a, a = a1 (K * v 0) v := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = b1 (K * v 0) v := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = nn (K * v 0) v := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = m1 (K * v 0) v := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = h1 (K * v 0) v := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = x1 K v := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = phi K v := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = psi (K * v 0) v := ⟨_, rfl⟩
  have hm' : m = 1 + v 0 * μ := by rw [hm, hμ]; rfl
  rw [← ha, ← hb, ← hχ, ← hx] at hsum
  rw [← ha, ← hn', ← hm, ← hΨ] at hps
  rw [← hΦ, ← ha, ← hb, ← hχ, ← hx, ← hn', ← hμ, ← hm] at hphi
  rw [← ha] at hA k2; rw [← hb] at hBb k5; rw [← hn'] at hz hn k4; rw [← hχ] at hh; rw [← hμ] at k3; rw [← hΦ] at k6; rw [← hΨ] at k1
  have := fin_pt (C := C6 + 400 * (C2 + C3 + B ^ 2 * C4) + 8 * B ^ 2 * (12 * K * B + C1) + C5 + K) (B := B) (lv := lv) hB h0 hη hϖ hs hκ hκB hηB hϖB hn hlv h11 hK
    k1 k2 k3 (le_abs_self _ |>.trans k4) k6 hC hm' hsum hps hphi (by linarith only [h51, h11, hK]) hA hBb hz hh hR
  exact this

end Heat

end UniverseBirth
