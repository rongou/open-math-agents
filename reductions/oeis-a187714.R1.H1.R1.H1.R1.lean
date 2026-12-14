import OMAReductions.R_oeis_a187714_R1_H1_R1

-- Reduction oeis-a187714.R1.H1.R1.H1.R1 of step oeis-a187714.R1.H1.R1.H1
-- Credit: @dreadloop

namespace OMA.R_oeis_a187714_R1_H1_R1_H1_R1

/-- The square-multiplier search on the lower half of `u`, where
`u < (u_max + 1) / 2` and `u_max` is the largest `u` with `(6 * u + 3) ^ 2 < 7148695169714208807`. -/
def H1 : Prop :=
  ∀ u : ℕ, u < 222808699 → (6 * u + 3) ^ 2 < 7148695169714208807 →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 2 - 1) →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 8 - 1) →
    ∃ j : ℕ, 2 ≤ j ∧ Nat.Prime (2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1)

/-- The same search on the upper half of `u`. -/
def H2 : Prop :=
  ∀ u : ℕ, 222808699 ≤ u → (6 * u + 3) ^ 2 < 7148695169714208807 →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 2 - 1) →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 8 - 1) →
    ∃ j : ℕ, 2 ≤ j ∧ Nat.Prime (2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1)

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1_H1_R1.H1 := by
  intro h1 h2 u hu hp2 hp8
  by_cases h : u < 222808699
  · exact h1 u h hu hp2 hp8
  · exact h2 u (by omega) hu hp2 hp8

end OMA.R_oeis_a187714_R1_H1_R1_H1_R1
