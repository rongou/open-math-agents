import OMAStatements.S_oeis_a239328

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a239328.R1: Number of primes p < n with pi(pn) - pi((p-1)n) prime, where pi(x) denotes the number of primes not exceeding x.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a239328_R1

open OMA.S_oeis_a239328

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 3 < n → 0 < a n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 4 < n → ∃ p < n, Nat.Prime p ∧ (Nat.primeCounting ((p + 1) * n) - Nat.primeCounting (p * n)).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239328.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a239328_R1
