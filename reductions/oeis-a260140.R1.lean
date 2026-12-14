import OMAStatements.S_oeis_a260140

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a260140.R1: Least prime p such that pi(pn) = pi(qn)² for some prime q, where pi(x) denotes the number of primes not exceeding x.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a260140_R1

open OMA.S_oeis_a260140

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.primeCounting (p * n) = Nat.primeCounting (q * n) ^ 2)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ a b c : ℤ, 0 < a → ∀ n : ℕ, 1 ≤ n → ∃ x ∈ T n, ∃ y ∈ T n, a * x ^ 2 + b * x + c = y)

/-- Step H3: conjunct 3 of the statement's `main`, copied verbatim -/
def H3 : Prop :=
  ∀ b c : ℤ, 0 < b → ∀ n : ℕ, 1 ≤ n → ∃ x ∈ T n, ∃ y ∈ T n, b * x + c = y

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a260140.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a260140_R1
