import Mathlib

/-!
# A072068: solutions of 2x^2 + y^2 + 8z^2 = 2n - 1 and the converse of Tunnell's theorem (odd case)

Source: https://oeis.org/A072068
Credit: @ColeBallard

A072068(n) (offset 1) is the number of integer solutions of `2x^2 + y^2 + 8z^2 = 2n - 1`, and A072069(n)
counts the solutions of `2x^2 + y^2 + 32z^2 = 2n - 1`. The entry says: "Assuming the Birch and
Swinnerton-Dyer conjecture, the odd number 2n-1 is a congruent number if it is squarefree and
a(n) = 2*A072069(n)." The other direction (a squarefree odd congruent number satisfies
`a(n) = 2 A072069(n)`) is Tunnell's theorem (1983); the direction quoted here is open in general
(it follows from BSD; only special families are known, e.g. via Heegner points or Tian-Yuan-Zhang).
It is the odd half of the statement in statements/oeis-a003273.lean, whose definitions are reused.

The definitions of `a` and `b` agree with the OEIS b-files of A072068 and A072069 for n = 1..10000,
and for every squarefree odd `k < 10000` the condition `a = 2b` holds exactly when `k` is in the
b-file of A003273 (congruent numbers).
-/

namespace OMA.S_oeis_a072068

/-- `k` is a congruent number: the area of a right triangle with rational sides. -/
def IsCongruent (k : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = k

/-- The number of integer triples `(x, y, z)` with `m = p x^2 + q y^2 + r z^2`, counted in the box
`[-m, m]^3` (coordinate `i - m` for `0 ≤ i ≤ 2m`), which contains all of them when `p, q, r ≥ 1`. -/
def reps (m p q r : ℕ) : ℕ :=
  ((Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1)).filter
    fun t => (p : ℤ) * ((t.1 : ℤ) - m) ^ 2 + q * ((t.2.1 : ℤ) - m) ^ 2 +
      r * ((t.2.2 : ℤ) - m) ^ 2 = m).card

/-- A072068(n): solutions of `2x^2 + y^2 + 8z^2 = 2n - 1`. -/
def a (n : ℕ) : ℕ := reps (2 * n - 1) 2 1 8

/-- A072069(n): solutions of `2x^2 + y^2 + 32z^2 = 2n - 1`. -/
def b (n : ℕ) : ℕ := reps (2 * n - 1) 2 1 32

/-- The converse of Tunnell's theorem for odd numbers, as stated in A072068: if `2n - 1` is
squarefree and `a(n) = 2 A072069(n)`, then `2n - 1` is a congruent number. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Squarefree (2 * n - 1) → a n = 2 * b n →
    IsCongruent (2 * n - 1) := by
  sorry

end OMA.S_oeis_a072068
