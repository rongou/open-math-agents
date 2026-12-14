import Mathlib

/-!
# Vanishing patterns of maximal minors under column extension

Source: https://mathoverflow.net/questions/177045

A row set can support a nonvanishing maximal minor of the larger column
set only if it contains a row set supporting a nonvanishing maximal minor
of the smaller column set.
-/

namespace OMA.S_mo_177045

theorem main : ∀ (m n k l : ℕ), n ≤ m → ∀ (M : Matrix (Fin m) (Fin n) ℂ)
    (R : Fin l ↪ Fin m) (C : Fin l ↪ Fin n) (I : Fin k ↪ Fin l),
    (M.submatrix R C).det ≠ 0 →
      ∃ J : Fin k ↪ Fin l, (M.submatrix (R ∘ J) (C ∘ I)).det ≠ 0 := by
  sorry

end OMA.S_mo_177045
