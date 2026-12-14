import OMAReductions.R_oeis_a352305_R2

-- Reduction oeis-a352305.R2.H1.R1 of step oeis-a352305.R2.H1
-- Credit: @dreadloop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Splitting the finite sieve range at 100000

The target step asks for at least six representations `n = p + q` with
`3 ≤ p ≤ 4096`, `p < q`, and both `p` and `q` prime, for every even `n`
with `188 < n < 10 ^ 8`. The parent reduction `oeis-a352305.R2` is built
around exactly this finite verification: small first summands only, with
the remaining range handled in its other hypothesis.

* `H1` is the initial segment `188 < n ≤ 100000` (49,906 even values).
  Every prime involved is at most `100000`, so this segment is a finite
  sieve check of a size where packed primality certificates are already
  used on main (for example the `primeFlag` gcd certificate in the proof
  of `OeisA233549.conjecture_2.R1.H1`, which covers a range to `10000`).
  A direct sieve search confirms the bound on this segment, with minimum
  count exactly `6`.
* `H2` is the remainder `100000 < n < 10 ^ 8`: the same finite sieve
  claim over the rest of the parent range, left as its own step.

Neither hypothesis mentions the target, the other hypothesis, or `main`;
`main` is the case split at `100000`.
-/

namespace OMA.R_oeis_a352305_R2_H1_R1

/-- The initial segment of the finite sieve: at least six small-summand
representations for even `n` up to `100000`. -/
def H1 : Prop := ∀ n : ℕ, 188 < n → n ≤ 100000 → Even n →
    6 ≤ ((Finset.Icc 3 4096).filter
      (fun p => p < n - p ∧ p.Prime ∧ (n - p).Prime)).card

/-- The remainder of the parent sieve range: even `n` strictly between
`100000` and `10 ^ 8`. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → n < 100000000 → Even n →
    6 ≤ ((Finset.Icc 3 4096).filter
      (fun p => p < n - p ∧ p.Prime ∧ (n - p).Prime)).card

theorem main : H1 → H2 → OMA.R_oeis_a352305_R2.H1 := by
  intro h1 h2 n hn hlt he
  by_cases h : n ≤ 100000
  · exact h1 n hn h he
  · exact h2 n (by omega) hlt he

end OMA.R_oeis_a352305_R2_H1_R1
