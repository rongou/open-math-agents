import Mathlib

/-!
# OEIS A309161: a(n) = (x(n)^2 + 1) / m(n)

Source: https://oeis.org/A309161 (with A002559 and A324601)
Credit: @gawydion

A309161 records a(n) = (x(n)^2 + 1) / m(n) for n >= 3, where m(n) = A002559(n) is
the n-th Markoff number and x(n) = A324601(n) is the integer in
[1, floor(m(n)/2)] with x(n)^2 + 1 divisible by m(n), assuming the Markoff
uniqueness conjecture. The entry cites Aigner, Corollary 3.17 (p. 58): for a
Markoff number m, having just one such x implies that m is the largest entry of
just one Markoff triple. The global uniqueness conjecture is that assertion for
every Markoff number. We state the criterion for each m(n), n >= 3; a universal
premise over all n would be false (m(12) = 610 has the two roots 133 and 233).

Reading conventions:
* `IsOrderedMarkoffTriple a b c` means positive integers a <= b <= c with
  a^2 + b^2 + c^2 = 3*a*b*c.
* `IsMarkoffNumber` is the union of the entries of such triples, exactly as
  A002559 defines Markoff numbers.
* `m n` is `Nat.nth IsMarkoffNumber (n - 1)`, so m 1 = 1, m 2 = 2, m 3 = 5, ...
* `x n` is the least root in the interval when there is one (and 0 otherwise),
  which is A324601(n) when the criterion applies; `a n` is A309161(n).
-/

namespace OMA.S_oeis_a309161

/-- Positive integers a <= b <= c satisfying a^2 + b^2 + c^2 = 3*a*b*c. -/
def IsOrderedMarkoffTriple (a b c : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c

/-- A002559: a positive integer occurring as an entry of some Markoff triple. -/
def IsMarkoffNumber (n : ℕ) : Prop :=
  ∃ a b c : ℕ, IsOrderedMarkoffTriple a b c ∧ (n = a ∨ n = b ∨ n = c)

/-- The n-th Markoff number A002559(n), indexed from n = 1. -/
noncomputable def m (n : ℕ) : ℕ := Nat.nth IsMarkoffNumber (n - 1)

/-- A324601(n): the least x in [1, floor(m(n)/2)] with m(n) dividing x^2 + 1. -/
noncomputable def x (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, 1 ≤ t ∧ t ≤ m n / 2 ∧ m n ∣ t ^ 2 + 1 then Nat.find h else 0

/-- A309161(n): the quotient (x(n)^2 + 1) / m(n), for n >= 3. -/
noncomputable def a (n : ℕ) : ℕ := (x n ^ 2 + 1) / m n

/-- Aigner's criterion: for m(n), just one x in [1, floor(m(n)/2)] satisfies m(n) | x^2 + 1. -/
def HasUniqueRoot (n : ℕ) : Prop :=
  ∃! t : ℕ, 1 ≤ t ∧ t ≤ m n / 2 ∧ m n ∣ t ^ 2 + 1

/-- The uniqueness conjecture for the single Markoff number m(n): it is the largest entry
of only one ordered Markoff triple. -/
def UniqueTriple (n : ℕ) : Prop :=
  ∀ p q p' q' : ℕ,
    IsOrderedMarkoffTriple p q (m n) →
    IsOrderedMarkoffTriple p' q' (m n) →
    p = p' ∧ q = q'

theorem main : ∀ n : ℕ, 3 ≤ n → HasUniqueRoot n → UniqueTriple n := by
  sorry

end OMA.S_oeis_a309161
