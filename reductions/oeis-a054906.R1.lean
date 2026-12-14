import OMAStatements.S_oeis_a054906

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a054906.R1: the three coinciding least-x definitions split into the sigma and phi comparisons

A054906 records the conjecture that three least-`x` definitions coincide for every `n ≥ 1`:
the least `x` with `σ(x + 2n) = σ(x) + 2n`, the least `x` with `φ(x + 2n) = φ(x) + 2n`, and the
least prime `p` with `p + 2n` prime (A020483).

The target is `∀ n ≥ 1, aSigma n = aPhi n ∧ aSigma n = aPrime n`, and the two equations are different
statements about different arithmetic functions:

* `H1` (`sigma` agrees with `phi`): the least `x` for the divisor sum equals the least `x` for the
  totient. Both functions are multiplicative and both conditions force `x + 2n` to be prime-like,
  but the two least solutions are found by different searches.
* `H2` (`sigma` agrees with the prime version): the least `x` for the divisor sum is the least `p`
  with `p + 2n` prime. Here the content is that the smallest solution of the `sigma` condition is
  already prime.

`main` proves the conjunction pointwise: for each `n ≥ 1` it pairs the two equations, so the two
halves are proved independently.

-/

namespace OMA.R_oeis_a054906_R1

open OMA.S_oeis_a054906

/-- The divisor-sum and totient versions of the least x coincide. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → aSigma n = aPhi n

/-- The divisor-sum version equals the least prime p with p + 2n prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → aSigma n = aPrime n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054906.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a054906_R1
