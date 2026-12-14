import OMAReductions.R_Erdos30_erdos_30_R2_H1_R1

-- Reduction Erdos30.erdos_30.R2.H1.R1.H1.R1 of step Erdos30.erdos_30.R2.H1.R1.H1
-- Credit: @Lexovian

/-!
# Splitting the square-argument Sidon upper bound at the Lindström exponent 1/2

The target step `OMA.R_Erdos30_erdos_30_R2_H1_R1.H1` asks whether for every `δ > 0`, eventually
`h(m^2) ≤ m + m^δ`.

Inside `main`, we prove unconditionally the entire regime `1/2 < δ` using Lindström's bound
`OMA.R_Erdos30_erdos_30_R2.square_upper` (`h(m^2) ≤ m + √m + 1`), since `√m + 1 ≤ 2 * m^(1/2) ≤ m^δ`
for sufficiently large `m`.

This splits the remaining exponents `0 < δ ≤ 1/2` into two distinct milestones:
- `H1`: The exact Lindström-threshold improvement (`δ = 1/2` without the `+ 1` additive term),
  `h(m^2) ≤ m + √m` for all sufficiently large `m` (provable via Balogh–Füredi–Roy / O'Bryant).
- `H2`: The strictly sub-Lindström regime `0 < δ < 1/2`, which is the open core of the upper half
  of Erdős Problem 30.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1

open Filter

/-- Exact Lindström-threshold upper bound at squares (`δ = 1/2`, eliminating the `+ 1` term):
eventually `h(m^2) ≤ m + √m`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + Real.sqrt (m : ℝ)

/-- Strictly sub-Lindström upper bound at squares: for every `0 < δ < 1/2`, eventually
`h(m^2) ≤ m + m^δ`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ δ

lemma upper_of_gt_half {δ : ℝ} (hδ : (1 : ℝ) / 2 < δ) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ δ := by
  have hη : 0 < δ - (1 : ℝ) / 2 := by linarith
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (δ - (1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (2 : ℝ))
  refine ⟨max L 1, fun m hm => ?_⟩
  have hmL : L ≤ m := (le_max_left L 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right L 1).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hup := OMA.R_Erdos30_erdos_30_R2.square_upper m
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hm_pos.le]
    nlinarith
  have h2_le_pow : (2 : ℝ) ≤ (m : ℝ) ^ (δ - (1 : ℝ) / 2) := hL m hmL
  have hmul : (2 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) ^ δ := by
    calc
      (2 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (m : ℝ) ^ (δ - (1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h2_le_pow (Real.rpow_nonneg hm_pos.le _)
      _ = (m : ℝ) ^ ((δ - (1 : ℝ) / 2) + (1 : ℝ) / 2) := (Real.rpow_add hm_pos _ _).symm
      _ = (m : ℝ) ^ δ := by ring_nf
  rw [← Real.sqrt_eq_rpow] at hmul
  linarith

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R1.H1 := by
  intro h1 h2 δ hδ
  rcases lt_trichotomy δ ((1 : ℝ) / 2) with hlt | heq | hgt
  · exact h2 δ hδ hlt
  · subst heq
    obtain ⟨K, hK⟩ := h1
    refine ⟨K, fun m hm => ?_⟩
    rw [← Real.sqrt_eq_rpow]
    exact hK m hm
  · exact upper_of_gt_half hgt

end OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1
