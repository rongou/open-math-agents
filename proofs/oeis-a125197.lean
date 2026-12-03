import OMAStatements.S_oeis_a125197
import Mathlib

/-!
Disproof: the primes `3 < 7 < 13` with `n = 1` work. The six concatenations
`31, 13, 71, 17, 131, 113` are all prime, but `(3, 7, 13) ≠ (7, 13, 31)`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a125197.main) := by
  intro h
  have impossible := h 3 7 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact (by decide : (3 : ℕ) ≠ 7) impossible.1
