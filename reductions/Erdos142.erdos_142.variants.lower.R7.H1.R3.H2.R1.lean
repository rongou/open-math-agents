import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R3

/-! Control the dyadic mean using extremal densities at doubly exponential lengths. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1

open Erdos142 Filter Finset
open scoped Topology

/-- Splitting a dyadic interval into equal halves cannot increase its
extremal density. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Antitone (fun n : ℕ => (r k (2 ^ n) : ℝ) / (2 : ℝ) ^ n)

/-- Quantitative progression bound restricted to doubly exponential lengths. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Tendsto (fun j : ℕ =>
    ((2 ^ j : ℕ) : ℝ) ^ 2 * ((r k (2 ^ (2 ^ j)) : ℝ) / (2 : ℝ) ^ (2 ^ j : ℕ)))
    atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3.H2 := by
  intro mono sparse k hk
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (sparse k hk) (ε / 4) (by positivity)
  refine ⟨2 ^ J, fun m hm => ?_⟩
  let j := Nat.log 2 m
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) hm
  have hlo : 2 ^ j ≤ m := Nat.pow_log_le_self 2 hmpos.ne'
  have hhi : m ≤ 2 * 2 ^ j := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    simpa [j, pow_succ, Nat.mul_comm] using h.le
  let d := fun n : ℕ => (r k (2 ^ n) : ℝ) / (2 : ℝ) ^ n
  have hd : 0 ≤ d (2 ^ j) := by dsimp [d]; positivity
  have hs := hJ j hj
  change dist (((2 ^ j : ℕ) : ℝ) ^ 2 * d (2 ^ j)) 0 < ε / 4 at hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) hd)] at hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ∑ i ∈ range m, (m : ℝ) * d (2 ^ j) := by
      apply sum_le_sum
      intro i hi
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (mono k hk (hlo.trans (Nat.le_add_right m i))) (by positivity)
    _ = (m : ℝ) ^ 2 * d (2 ^ j) := by simp [sq, mul_assoc]
    _ ≤ (2 * ((2 ^ j : ℕ) : ℝ)) ^ 2 * d (2 ^ j) := by
      apply mul_le_mul_of_nonneg_right _ hd
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast hhi
    _ < ε := by linarith [show (2 * ((2 ^ j : ℕ) : ℝ)) ^ 2 * d (2 ^ j) =
                                4 * (((2 ^ j : ℕ) : ℝ) ^ 2 * d (2 ^ j)) by ring]

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1
