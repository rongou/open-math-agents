import Mathlib

namespace OMA.S_mo_308899

/-- For `n > 4` and any `k : ℕ`, the Diophantine equation `x ^ 4 + 16 * (2 ^ k) ^ n = y ^ 2`
has no integer solutions `(x, y)` with `IsCoprime x y`. -/
theorem main :
    ∀ (n k : ℕ) (x y : ℤ), 4 < n → IsCoprime x y →
      x ^ 4 + 16 * ((2 : ℤ) ^ k) ^ n ≠ y ^ 2 := by
  sorry

end OMA.S_mo_308899
