import OMAStatements.S_oeis_a187754

-- Reduction oeis-a187754.R1 of A187754: every twin prime p at least 11 is q + r + s with twin primes q at least r at least s.
-- Credit: @gblacher2
-- H1 is the finite range p up to 3000, H2 is the open tail above 3000.

namespace OMA.R_oeis_a187754_R1

open OMA.S_oeis_a187754

/-- Finite range: every twin prime p with 11 at most p at most 3000 is a sum of three twin primes. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 3000 → Tw p → 11 ≤ p →
    ∃ q r s : ℕ, Tw q ∧ Tw r ∧ Tw s ∧ s ≤ r ∧ r ≤ q ∧ p = q + r + s

/-- Open tail: every twin prime p above 3000 is a sum of three twin primes. -/
def H2 : Prop :=
  ∀ p : ℕ, 3000 < p → Tw p →
    ∃ q r s : ℕ, Tw q ∧ Tw r ∧ Tw s ∧ s ≤ r ∧ r ≤ q ∧ p = q + r + s

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187754.main := by
  intro h1 h2 p hp h11
  rcases Nat.lt_or_ge 3000 p with h | h
  · exact h2 p h hp
  · exact h1 p h hp h11

end OMA.R_oeis_a187754_R1
