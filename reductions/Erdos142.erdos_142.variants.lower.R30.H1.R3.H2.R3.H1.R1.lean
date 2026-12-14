import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R1

open Erdos142

/-- A cubic logarithmic saving at dyadic scales for power-of-two lengths. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, ∀ j : ℕ,
    (r (2 ^ m) (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ j ≤
      C / ((j : ℝ) + 1) ^ 3

/-- Extremal counts grow monotonically with the forbidden progression length. -/
def H2 : Prop :=
  ∀ k l N : ℕ, 3 ≤ k → k ≤ l → r k N ≤ r l N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3.H1 := by
  intro bound mono
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk _
  obtain ⟨C, hC⟩ := bound k (by omega)
  have hs := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2))
  apply Summable.of_nonneg_of_le (fun j ↦ by positivity) _ (hs.mul_left C)
  intro j
  simp only [Real.rpow_one, Nat.cast_add, Nat.cast_one]
  have hkl := mono k (2 ^ k) (2 ^ (j + 1)) hk (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hd : (r k (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ j ≤ C / ((j : ℝ) + 1) ^ 3 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hkl) (by positivity)).trans (hC j)
  calc
    _ = ((j : ℝ) + 1) * ((r k (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ j) := by ring
    _ ≤ ((j : ℝ) + 1) * (C / ((j : ℝ) + 1) ^ 3) := by gcongr
    _ = _ := by
      change _ = C * (1 / ((j : ℝ) + 1) ^ 2)
      field_simp
      <;> ring

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R3_H1_R1
