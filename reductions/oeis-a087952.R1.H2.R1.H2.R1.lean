import OMAReductions.R_oeis_a087952_R1_H2_R1

-- Reduction oeis-a087952.R1.H2.R1.H2.R1 of step oeis-a087952.R1.H2.R1.H2
-- Credit: @theopavlove

/-!
The step asks for a prime `p ≡ 1 (mod n)` in the open interval `(n^2, 2 n^2)` for every
`n > 320`. Nothing in the statement is known past a finite verification, so this reduction
separates the two halves that have to be attacked by different means:

* `H1` is a finite, decidable claim: `n` up to `2000`. `2 * 2000 ^ 2 = 8 * 10 ^ 6`, so every
  witness is below `8 * 10 ^ 6` and `decide` can find them all by trial division (at most
  `1680` values of `n`, divisors up to `2828`).
* `H2` is the asymptotic half, `n > 2000`, where a proof has to produce the prime and the
  interval estimate together.

`main` is the case split on `n ≤ 2000`.
-/

namespace OMA.R_oeis_a087952_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 320 < n → n ≤ 2000 →
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n →
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a087952_R1_H2_R1.H2 := by
  intro h1 h2 n hn _
  rcases Nat.lt_or_ge 2000 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a087952_R1_H2_R1_H2_R1
