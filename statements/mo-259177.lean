import Mathlib

/-! Source: https://mathoverflow.net/questions/259177 -/

namespace OMA.S_mo_259177

/-- A lower bound for nonzero sums of distinct nth roots, expressed in
terms of the actual number of summands. It applies in particular to
sets of at most O(log n) exponents. -/
theorem main :
    ∀ (n : ℕ) (z : ℂ), 0 < n → IsPrimitiveRoot z n →
      ∀ S : Finset (Fin n), (∑ i ∈ S, z ^ i.val) ≠ 0 →
        1 ≤ ‖∑ i ∈ S, z ^ i.val‖ * (S.card : ℝ) ^ (n.totient - 1) := by sorry

end OMA.S_mo_259177
