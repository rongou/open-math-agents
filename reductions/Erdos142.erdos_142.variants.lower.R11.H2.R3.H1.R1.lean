import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1

/-- A squared logarithmic saving for counts on dyadic intervals. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ A : ℝ, 0 ≤ A ∧ ∀ S : Finset ℕ,
    (S : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
    ((S.filter (fun x => 2 ^ j ≤ x ∧ x < 2 ^ (j + 1))).card : ℝ) /
      (2 : ℝ) ^ j ≤ A * (((j : ℝ) + 1) ^ 2)⁻¹

/-- Dyadic upper sums dominate the reciprocal mass of a finite set. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, ∃ n : ℕ, (∑ x ∈ S, (x : ℝ)⁻¹) ≤
    ∑ j ∈ Finset.range n,
      ((S.filter (fun x => 2 ^ j ≤ x ∧ x < 2 ^ (j + 1))).card : ℝ) / (2 : ℝ) ^ j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3.H1 := by
  intro hcount hdyadic k hk
  obtain ⟨A, hA, h⟩ := hcount k hk
  have aux (n : ℕ) : (∑ j ∈ Finset.range n, (((j : ℝ) + 1) ^ 2)⁻¹) ≤
      2 - 2 / ((n : ℝ) + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hstep : (((n : ℝ) + 1) ^ 2)⁻¹ ≤
          2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) := by
        field_simp
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
  refine ⟨A * 2, fun S hS => ?_⟩
  obtain ⟨n, hn⟩ := hdyadic S
  apply hn.trans
  calc
    _ ≤ ∑ j ∈ Finset.range n, A * (((j : ℝ) + 1) ^ 2)⁻¹ :=
      Finset.sum_le_sum fun j _ => h S hS j
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ A * 2 := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact (aux n).trans (sub_le_self _ (by positivity))

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1
