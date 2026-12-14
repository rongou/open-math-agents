import OMAReductions.R_oeis_a253647_R1_H3_R1

/-!
# Reduction oeis-a253647.R1.H3.R1.H1.R1: range split of the `r % 4 = 1` suffixes

The parent asks that, for every odd suffix `r < 100` with `r % 4 = 1`, not
divisible by `5`, whose first six powers pass the two-digit modular sieve,
only finitely many prefixes `q` keep all six higher-place digits of
`(100q+r)^k` free of the digit `0`. The suffix range splits at `50`: H1 is
the lower half `r < 50`, H2 is the upper half `50 ≤ r < 100`.
-/

-- Credit: @dreadloop

namespace OMA.R_oeis_a253647_R1_H3_R1_H1_R1

/-- Suffixes `r % 4 = 1` in the lower half `r < 50`. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 50 → r % 2 = 1 → r % 4 = 1 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

/-- Suffixes `r % 4 = 1` in the upper half `50 ≤ r < 100`. -/
def H2 : Prop :=
  ∀ r : ℕ, 50 ≤ r → r < 100 → r % 2 = 1 → r % 4 = 1 → ¬ 5 ∣ r →
    (∀ k : ℕ, 1 ≤ k → k ≤ 6 → 10 ≤ r ^ k % 100 ∧ r ^ k % 10 ≠ 0) →
    Set.Finite {q : ℕ | ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      0 ∉ Nat.digits 10 ((100 * q + r) ^ k / 100)}

theorem main : H1 → H2 → OMA.R_oeis_a253647_R1_H3_R1.H1 := by
  intro h1 h2 r hr oddr mod4 h5 hsieve
  by_cases h : r < 50
  · exact h1 r h oddr mod4 h5 hsieve
  · exact h2 r (by omega) hr oddr mod4 h5 hsieve

end OMA.R_oeis_a253647_R1_H3_R1_H1_R1
