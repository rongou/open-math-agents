import OMAReductions.R_OeisA233549_conjecture_1_R2

-- Reduction OeisA233549.conjecture_1.R2.H1.R1 of step OeisA233549.conjecture_1.R2.H1
-- Credit: @dreadloop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Splitting the verified range at the tabulated bound 10000

The target step is `0 < a n` for `2 < n ≤ 10 ^ 7`, where `a n` counts the
primes `p < n` with `(φ p * φ (n - p)) ^ 4 + 1` prime. Sun reports a
computation verifying this range, and the OEIS table of `a n` itself runs
to `10000`.

* `H1` is the tabulated range `2 < n ≤ 10000`. This is the same range as
  `OeisA233549.conjecture_2.R1.H1` (the squared variant on the same
  sequence), which is already proved on main with packed witness and
  primality certificates, so a certificate proof at this size is
  established practice here. A direct search confirms every
  `3 ≤ n ≤ 10000` has a witness prime `p < n`.
* `H2` is the remainder `10000 < n ≤ 10 ^ 7`: true by the reported
  computation, but at this size a per-`n` witness table exceeds the
  single-file limit, so it stays open as its own step.

Neither hypothesis mentions the target, the other hypothesis, or `main`;
`main` is the case split at `10000`.
-/

namespace OMA.R_OeisA233549_conjecture_1_R2_H1_R1

/-- The tabulated range: `a n > 0` for `2 < n ≤ 10000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 10000 → 0 < OeisA233549.a n

/-- The rest of the parent range: `a n > 0` for `10000 < n ≤ 10 ^ 7`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10000000 → 0 < OeisA233549.a n

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_1_R2.H1 := by
  intro h1 h2 n hn hle
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega) hle

end OMA.R_OeisA233549_conjecture_1_R2_H1_R1
