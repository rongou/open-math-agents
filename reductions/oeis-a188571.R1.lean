import OMAStatements.S_oeis_a188571

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a188571.R1: the prime divisibility claim and the recurrence for the sqrt(2) coefficient of A188571

A188571 is the coefficient of `sqrt(2)` in `(1 + sqrt(2) + sqrt(3))^n`.  Two claims recorded in the
entry are the two conjuncts of `main`:

* `H1`: for every prime `p` and every bound `N` there is `n >= N` with `p` dividing `a(n)` — Clark
  Kimberling's conjecture that every prime divides a term, in the first half of its statement.
* `H2`: `a(n) = 4a(n-1) + 4a(n-2) - 16a(n-3) + 8a(n-4)` for `n >= 4` — Colin Barker's recurrence of
  Jan 08 2013.

`H1` is the number-theoretic claim; `H2` is the linear recurrence that makes the sequence computable.
The eventual periodicity of the index subsequences, the second half of Kimberling's comment, is not
part of `main` and is not stated here.
-/

namespace OMA.R_oeis_a188571_R1

open OMA.S_oeis_a188571

/-- Step H1: every prime divides a(n) for arbitrarily large n -/
def H1 : Prop :=
  (∀ p : ℕ, Nat.Prime p → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (p : ℤ) ∣ a n)

/-- Step H2: the order-four recurrence from n >= 4 -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → a n = 4 * a (n - 1) + 4 * a (n - 2) - 16 * a (n - 3) + 8 * a (n - 4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188571.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a188571_R1
