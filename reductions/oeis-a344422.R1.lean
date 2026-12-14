import OMAStatements.S_oeis_a344422

/-!
# Reduction oeis-a344422.R1 of A344422 (the two conjectures of the entry)

The pinned statement is the conjunction of the two conjectures recorded in the OEIS entry for
the palindromes that hold the divisor-count record among palindromes: Schoenfield's (every term
after `a(1) = 1` is even) and Singh's (every term after `a(5) = 44` is divisible by 3).

They are different claims about different primes and neither implies the other: `H2` starts at
`n = 6`, so it says nothing about `a 2, a 3, a 4, a 5 = 2, 4, 6, 44`, and `H1` says nothing about
divisibility by 3 (of those four only `6` is a multiple of 3, which is why `H2` cannot start
earlier). Conversely an even number need not be a multiple of 3. So a proof of the target is
exactly one proof of each half, and the two halves can be worked independently.

What the two halves need, from the notes on this problem (desk notes #660787, #968941): `H1` wants,
for every odd palindrome `m ≥ 3`, an even palindrome `k ≤ m` with
`(Nat.divisors k).card ≥ (Nat.divisors m).card` (`k` strictly smaller when `m` is a record, since
`Nat.nth IsTerm` is a record holder); `H2` wants the same comparison with "not divisible by 3" in
place of "odd" and `m ≥ 66`. Neither comparison is known for a whole family of palindromes. Note
#968941 reports a Lean-checked domination reformulation of that shape and a search up to `10^26`
with no counterexample; it is not restated here as a hypothesis because passing from it to `H1`
and `H2` for `a n` needs the infinitude of the record set (`Nat.nth_mem`), which no merged lemma
in this repository supplies.

Credit: @theopavlove
-/

namespace OMA.R_oeis_a344422_R1

/-- Schoenfield's conjecture: every term of A344422 after `a(1) = 1` is even. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even (OMA.S_oeis_a344422.a n)

/-- Singh's conjecture: every term of A344422 after `a(5) = 44` is divisible by 3. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → 3 ∣ OMA.S_oeis_a344422.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344422.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a344422_R1
