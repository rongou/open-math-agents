import Mathlib

/-!
# Arguments for the second Hardy–Littlewood conjecture being false?

Source: https://mathoverflow.net/questions/173670
Credit: @saintkim4

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_173670

/-- The second Hardy–Littlewood conjecture, as stated in the source: for integers
`x, y > 2` with `x < y`, we have `π(x + y) - π(y) ≤ π(x)`, where `π` is the prime-counting
function `Nat.primeCounting` (number of primes `≤ n`). The subtraction is taken in `ℤ`. -/
theorem main :
    ∀ x y : ℕ, 2 < x → 2 < y → x < y →
      (Nat.primeCounting (x + y) : ℤ) - (Nat.primeCounting y : ℤ) ≤ (Nat.primeCounting x : ℤ) := by
  sorry

end OMA.S_mo_173670
