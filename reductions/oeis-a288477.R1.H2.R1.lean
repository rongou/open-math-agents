import OMAReductions.R_oeis_a288477_R1

-- Reduction oeis-a288477.R1.H2.R1 of step oeis-a288477.R1.H2
-- Credit: @dreadloop

namespace OMA.R_oeis_a288477_R1_H2_R1

open OMA.S_oeis_a288477

/-- The lower half of the range: no `m < 123685549479` with `m % 4 = 2` is Good. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 4 = 2 → m < 123685549479 → ¬ Good m

/-- The upper half of the range: no `m` with `123685549479 ≤ m < 247371098958`
and `m % 4 = 2` is Good. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 4 = 2 → 123685549479 ≤ m → m < 247371098958 → ¬ Good m

theorem main : H1 → H2 → OMA.R_oeis_a288477_R1.H2 := by
  intro h1 h2 m h4 hlt
  by_cases h : m < 123685549479
  · exact h1 m h4 h
  · exact h2 m h4 (by omega) hlt

end OMA.R_oeis_a288477_R1_H2_R1
