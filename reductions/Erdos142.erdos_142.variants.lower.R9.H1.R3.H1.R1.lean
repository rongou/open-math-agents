import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1

open Erdos142

/-- Uniform finite reciprocal-mass form of the Erdős progression problem. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, ∀ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k → ∑ n ∈ A, (1 : ℝ) / n ≤ C

/-- Choose the heavier parity of exponents and translate each extremizer
at scale M into the interval (2M, 3M]. Successive chosen scales differ
by a factor of at least four, so no progression crosses the blocks. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ J : ℕ, ∃ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k ∧
    ∑ j ∈ Finset.range J, (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤
      6 * ∑ n ∈ A, (1 : ℝ) / n

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3.H1 := by
  intro bound pack k hk
  obtain ⟨C, hC⟩ := bound k hk
  apply summable_of_sum_range_le (c := 6 * C) (fun j ↦ by positivity)
  intro J
  obtain ⟨A, hA, hJ⟩ := pack k hk J
  exact hJ.trans (mul_le_mul_of_nonneg_left (hC A hA) (by norm_num))

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1
