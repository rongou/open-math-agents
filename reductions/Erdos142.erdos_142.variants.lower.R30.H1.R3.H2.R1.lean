import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R1

open Erdos142 Real
open scoped BigOperators

/-- Summability of the weighted extremal densities at dyadic scales. -/
def H1 : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ k : ℕ, 3 ≤ k → k % 3 = 0 →
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ s *
      (r k (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ j)

/-- On the shell starting at two to the j, the logarithm is at most j+1,
and the occupancy is at most the extremal count for the enclosing interval. -/
def H2 : Prop :=
  ∀ s : ℝ, 0 < s → ∀ k : ℕ, 3 ≤ k → ∀ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k → ∃ J : ℕ,
    (∑ n ∈ A, log (n : ℝ) ^ s / (n : ℝ)) ≤
      ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ s *
        (r k (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3.H2 := by
  rintro ⟨s, hs, hd⟩ shell
  refine ⟨s, hs, ?_⟩
  intro k hk hm
  let f := fun j : ℕ ↦ ((j : ℝ) + 1) ^ s *
    (r k (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ j
  have hsum : Summable f := hd k hk hm
  refine ⟨∑' j, f j, ?_⟩
  intro A hA
  obtain ⟨J, hJ⟩ := shell s hs k hk A hA
  apply hJ.trans
  exact hsum.sum_le_tsum _ (by intro j _; positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3_H2_R1
