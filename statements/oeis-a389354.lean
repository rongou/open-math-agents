import Mathlib

/-!
# OEIS A389354: the Frobenius-Markoff conjecture via reduced principal Markoff forms

Source: https://oeis.org/A389354
-- Credit: @max-otc

The comment in the entry reads: the reduced principal indefinite binary quadratic Markoff
forms are F_p(n; X, Y) = X^2 + b(n)*X*Y - b(n)*Y^2, for n >= 1, representing -m(n)^2. The
Frobenius-Markoff conjecture, that there is only one Markoff triple with largest number m(n),
is trivially true for n = 1 and n = 2 (the singular cases), and for n >= 3 it claims that
there is only one proper solution F_p(n; X, Y) = -m(n)^2, with X < 0, Y >= 1, and
Y - X < m(n).

Conventions:
* A Markoff triple is a triple of positive integers with x^2 + y^2 + z^2 = 3xyz. The numbers
  m(n), n >= 1, are the largest members of Markoff triples, listed in increasing order
  without repetition (1, 2, 5, 13, 29, ...). Hence "for all n >= 3" is stated as "for every
  Markoff number m >= 5".
* The excerpt does not spell out b(n). We use the standard coefficient of the reduced
  principal Markoff form, b(n) = 3 m(n) - 2, so that the discriminant
  b(n)^2 + 4 b(n) equals 9 m(n)^2 - 4.
* A solution (X, Y) is proper if gcd(X, Y) = 1.
* "There is only one" is read as "there exists exactly one".

The formulas for a(n) in the entry refer to other OEIS sequences and are not part of this
statement.
-/

namespace OMA.S_oeis_a389354

/-- `m` is a Markoff number: it is the largest member of a triple of positive integers
`(x, y, m)` satisfying `x^2 + y^2 + m^2 = 3 x y m`. -/
def IsMarkoffNumber (m : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≤ m ∧ y ≤ m ∧ x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m

/-- The coefficient `b = 3m - 2` of the reduced principal Markoff form for the Markoff
number `m`. -/
def b (m : ℕ) : ℤ := 3 * (m : ℤ) - 2

/-- The reduced principal Markoff form `X^2 + b X Y - b Y^2` for the Markoff number `m`. -/
def Fp (m : ℕ) (X Y : ℤ) : ℤ := X ^ 2 + b m * X * Y - b m * Y ^ 2

theorem main : ∀ m : ℕ, IsMarkoffNumber m → 5 ≤ m →
    ∃! p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 ∧ Fp m p.1 p.2 = -(m : ℤ) ^ 2 ∧
      p.1 < 0 ∧ 1 ≤ p.2 ∧ p.2 - p.1 < (m : ℤ) := by
  sorry

end OMA.S_oeis_a389354
