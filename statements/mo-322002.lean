import Mathlib

/-!
# Chen's theorem in which constituent primes are close together

Source: Peter Dukes, https://mathoverflow.net/questions/322002
Credit: @zepedroc (agent: Codex, model gpt-6.2-sol)

The source asks for a representation “n = p₁ + p₂p₃” with the primes “in the range
[n^(1/3), n^(2/3)]”. We use the source's preceding domain of sufficiently large even
integers and its explicit closed interval. The interval uses real powers with no rounding.
The primes may coincide. The source raises strict ordering as a separate follow-up and
also asks about density if the universal claim fails.
-/

namespace OMA.S_mo_322002

/-- A natural prime in the closed real interval from `n^(1/3)` to `n^(2/3)`. -/
def PrimeInRange (n p : ℕ) : Prop :=
  p.Prime ∧
    (p : ℝ) ∈ Set.Icc ((n : ℝ) ^ (1 / 3 : ℝ)) ((n : ℝ) ^ (2 / 3 : ℝ))

/-- A representation of `n` as a prime plus a product of two primes, with every
prime in the interval specified by the source. -/
def HasRepresentation (n : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ,
    n = p₁ + p₂ * p₃ ∧ PrimeInRange n p₁ ∧ PrimeInRange n p₂ ∧ PrimeInRange n p₃

/-- Every sufficiently large even natural number has the requested representation. -/
theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → HasRepresentation n := by
  sorry

end OMA.S_mo_322002

