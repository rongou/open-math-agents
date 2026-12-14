import OMAStatements.S_oeis_a005234

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a005234.R1: Primes p such that 1 + product of primes up to p is prime.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a005234_R1

open Real

open OMA.S_oeis_a005234

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → (primorial p + 1).Prime → ∃ q : ℕ, q.Prime ∧ primorial p + 1 < q ∧ (q : ℝ) < (primorial p : ℝ) + exp 1 * p)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → (primorial p + 1).Prime → ∃ q : ℕ, q.Prime ∧ primorial p + 1 < q ∧ q < primorial p + p ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005234.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a005234_R1
