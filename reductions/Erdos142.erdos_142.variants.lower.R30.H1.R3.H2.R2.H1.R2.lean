import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R2

open Erdos142 Real

/-- Cubic density decay at the sparse sequence of doubly exponential lengths. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 3 = 0 → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    (r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m) * ((2 : ℝ) ^ m) ^ 3 ≤ C

/-- Partition into equal blocks and bound each block by the extremal count. -/
def H2 : Prop :=
  ∀ k a b : ℕ, 3 ≤ k → a ≤ b →
    (r k (2 ^ b) : ℝ) / (2 : ℝ) ^ b ≤ (r k (2 ^ a) : ℝ) / (2 : ℝ) ^ a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2.H1 := by
  intro sparse blocks
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hm
  obtain ⟨C, hC, bound⟩ := sparse k hk hm
  have hs : Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ (2 : ℕ)) := by
    simpa using (summable_nat_add_iff (f := fun j : ℕ ↦ 1 / (j : ℝ) ^ 2) 1).2
      (Real.summable_one_div_nat_pow.mpr (by decide))
  apply Summable.of_nonneg_of_le (fun j ↦ by positivity) _ (hs.mul_left (16 * C))
  intro j
  let m := Nat.log 2 (j + 1)
  have ha : 2 ^ m ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)
  have hb : j + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hbr : (j : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ m := by
    rw [pow_succ, mul_comm] at hb
    exact_mod_cast hb.le
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ (j : ℝ) + 1) hbr 3
  have hden := blocks k (2 ^ m) (j + 1) hk ha
  have h := (mul_le_mul_of_nonneg_right hden (by positivity : 0 ≤ ((2 : ℝ) ^ m) ^ 3)).trans (bound m)
  have hprod := mul_le_mul_of_nonneg_left hcube
    (by positivity : 0 ≤ (r k (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ (j + 1))
  rw [pow_succ (2 : ℝ) j] at h hprod
  rw [Real.rpow_one]
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  field_simp at h hprod ⊢
  nlinarith [mul_nonneg hC hp.le]

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R2_H1_R2
