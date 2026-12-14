import OMAStatements.S_mo_213032
import Mathlib

/-!
The statement is false: take the triangle `K₃` (`m = 3`, `d = 2`, `n = 0`). Every vertex has
degree `2`, any two vertices are within one edge, the vertices `0` and `1` are not within zero
edges, and `3 = 1 + 2 * 1`. But the ball of radius `0` around a vertex is that vertex alone, so
the claimed bound `m ≤ 2 * B.card` would read `3 ≤ 2`.
-/

open OMA.S_mo_213032 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_213032.main) := by
  intro h
  have h1 := h 3 2 0 (⊤ : SimpleGraph (Fin 3)) (by decide) (by decide) ⟨0, 1, by decide⟩
    (by decide) 0
  obtain ⟨-, h2, -⟩ := h1
  revert h2
  decide
