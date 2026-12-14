import OMAStatements.S_oeis_a390818

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a390818.R1: Number of ways to write n as 3((p-1)/2)⁴ + (q-1)²/2 + (r-1)²/4 + s², where each of p,q,r is either 1 or an odd prime, and s i

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a390818_R1

open OMA.S_oeis_a390818

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → ∃ p q r s : ℕ, IsOneOrOddPrime p ∧ IsOneOrOddPrime q ∧ IsOneOrOddPrime r ∧ IsPractical (2 * s) ∧ n = 3 * ((p - 1) / 2) ^ 4 + (q - 1) ^ 2 / 2 + (r - 1) ^ 2 / 4 + s ^ 2)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, ∃ u v p q : ℕ, (u = 0 ∨ IsPractical (2 * u)) ∧ (v = 0 ∨ IsPractical (2 * v)) ∧ IsOneOrOddPrime p ∧ IsOneOrOddPrime q ∧ n = 3 * u ^ 4 + v ^ 2 + (p - 1) ^ 2 / 2 + (q - 1) ^ 2 / 4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a390818.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a390818_R1
