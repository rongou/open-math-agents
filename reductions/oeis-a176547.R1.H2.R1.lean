import OMAReductions.R_oeis_a176547_R1

-- Reduction oeis-a176547.R1.H2.R1 of step oeis-a176547.R1.H2
-- Credit: @dreadloop
/-!
# Splitting the Mersenne exponent table by primality of the exponent, then by size

The step `oeis-a176547.R1.H2` asks for the verified Mersenne prime exponents
`p ≤ 77232917` with `p % 36 = 1`: any such prime `mersenne p` has exponent in
`{44497, 132049, 13466917, 42643801}`.

* `H1` (composite exponents, the general lemma): if `p % 36 = 1` and `p` is not
  prime, then `mersenne p` is not prime. A prime divisor `d` of the composite
  exponent gives the proper divisor `2 ^ d - 1` of `2 ^ p - 1` (with `p = 1`
  giving `mersenne 1 = 1`). This is elementary and covers every composite
  exponent in the range, no search needed.
* `H2` (prime exponents up to 1000): a finite range. The prime exponents
  `≤ 1000` that are `1` modulo 36 are
  37, 73, 109, 181, 397, 433, 541, 577, 613, 757, 829, 937, and every one of
  their Mersenne numbers is composite; explicit factor certificates are
  tabulated in the standard Mersenne factorization tables. No Mersenne prime
  exponent `≤ 1000` is `1` modulo 36, so the conclusion list is empty here.
* `H3` (prime exponents above 1000): the remainder of the step, restricted to
  prime exponents in the verified range `1000 < p ≤ 77232917`.

`main` is the case split: composite exponents go to `H1` (contradiction),
prime exponents `≤ 1000` go to `H2`, and the rest go to `H3`.
-/

namespace OMA.R_oeis_a176547_R1_H2_R1

/-- Composite exponents: a prime divisor of the exponent gives a proper
divisor of the Mersenne number, so `mersenne p` is not prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p % 36 = 1 → ¬ p.Prime → ¬ (mersenne p).Prime

/-- Prime exponents up to 1000: a finite factor-certificate check. None of the
twelve prime exponents `≤ 1000` that are `1` modulo 36 has prime Mersenne
number, so this case never reaches the conclusion list. -/
def H2 : Prop :=
  ∀ p : ℕ, p ≤ 1000 → p.Prime → p % 36 = 1 → (mersenne p).Prime →
    p = 44497 ∨ p = 132049 ∨ p = 13466917 ∨ p = 42643801

/-- Prime exponents above 1000: the remainder of the verified table range. -/
def H3 : Prop :=
  ∀ p : ℕ, 1000 < p → p ≤ 77232917 → p.Prime → p % 36 = 1 → (mersenne p).Prime →
    p = 44497 ∨ p = 132049 ∨ p = 13466917 ∨ p = 42643801

theorem main : H1 → H2 → H3 → OMA.R_oeis_a176547_R1.H2 := by
  intro h1 h2 h3 p hp hmod hprime
  by_cases hpp : p.Prime
  · by_cases hle : p ≤ 1000
    · exact h2 p hle hpp hmod hprime
    · exact h3 p (by omega) hp hpp hmod hprime
  · exact (h1 p hmod hpp hprime).elim

end OMA.R_oeis_a176547_R1_H2_R1
