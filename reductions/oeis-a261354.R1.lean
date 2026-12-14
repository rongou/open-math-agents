import OMAStatements.S_oeis_a261354

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a261354.R1: Primes p such that prime(p)² - 2 = prime(q) for some prime q.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a261354_R1

open OMA.S_oeis_a261354

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ prime p ^ 2 - 2 = prime q}.Infinite

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ∀ a b c : ℤ, 0 < a → Int.gcd (Int.gcd a b) c = 1 → ¬ IsSquare (b ^ 2 - 4 * a * c) → Odd (a + b + c) → ¬ (3 : ℤ) ∣ (Int.gcd b (a + c) : ℤ) → {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ a * (prime pq.1 : ℤ) ^ 2 + b * prime pq.1 + c = prime pq.2}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261354.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a261354_R1
