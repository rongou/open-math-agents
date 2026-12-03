import Mathlib

/-!
# Matrices with all maximal minors nonsingular

Source: https://mathoverflow.net/questions/452110
Credit: @marcusbuffett
-/

namespace OMA.S_mo_452110

/-- A stronger property is total nonsingularity. Over an infinite field,
any finite rectangular shape has a matrix whose every square minor is
nonzero, including its maximal minors. -/
theorem main :
    ∀ {K : Type*} [Field K] [Infinite K] (m n : ℕ),
      ∃ A : Matrix (Fin m) (Fin n) K,
        ∀ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
          (A.submatrix rows cols).det ≠ 0 := by
  sorry

end OMA.S_mo_452110
