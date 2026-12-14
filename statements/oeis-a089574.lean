import Mathlib

/-!
# OEIS A089574: Column 4 of an array closely related to A083480.

Conjecture: first differences of the conjectured polynomial formula for A006468.
-/

namespace OMA.S_oeis_a089574

def a (n : ℕ) : ℕ :=
  5 + 27 * (n - 1).choose 1 + 54 * (n - 1).choose 2 + 51 * (n - 1).choose 3
    + 23 * (n - 1).choose 4 + 4 * (n - 1).choose 5

def P (m : ℕ) : ℕ :=
  5 * m.choose 1 + 27 * m.choose 2 + 54 * m.choose 3 + 51 * m.choose 4
    + 23 * m.choose 5 + 4 * m.choose 6

theorem main : ∀ m : ℕ, a (m + 1) = P (m + 1) - P m := by
  sorry

end OMA.S_oeis_a089574
