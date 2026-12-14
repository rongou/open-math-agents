import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1

open Erdos142

/-- Uniform harmonic mass bound for finite progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, ∀ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k → ∑ a ∈ A, (a : ℝ)⁻¹ ≤ C

/-- Pack extremizers into the separated intervals from twice to three times
each power of four. A three-term progression meeting two intervals cannot
cross the gap, whether one or two of its terms lie in the larger interval. -/
def H2 : Prop :=
  ∀ k m : ℕ, 3 ≤ k → ∃ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k ∧
    (∑ j ∈ Finset.range m, (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) ≤
      3 * ∑ a ∈ A, (a : ℝ)⁻¹

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3.H1 := by
  intro hmass hpack k hk
  obtain ⟨C, hC⟩ := hmass k hk
  apply summable_of_sum_range_le (c := 3 * C) (fun j ↦ by positivity)
  intro m
  obtain ⟨A, hfree, hle⟩ := hpack k m hk
  exact hle.trans (mul_le_mul_of_nonneg_left (hC A hfree) (by norm_num))

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1
