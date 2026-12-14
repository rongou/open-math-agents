import OMAStatements.S_mo_242802

open Matrix

-- The same rotation matrix witnesses both orders; share the two calculations.
theorem OMA.solution : type_of% @OMA.S_mo_242802.main := by
  intro n hn ⟨c, hc, h⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  have key := h 2 A (by
    intro v
    simp [A, mulVec, dotProduct, Fin.sum_univ_two]) c hc.le (by
    intro v
    simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]) ![1, 0]
  simp at hn
  rcases hn with rfl | rfl <;>
    simp [A, OMA.S_mo_242802.truncExp, Finset.sum_range_succ, mulVec,
      dotProduct, Fin.sum_univ_two, sq] at key <;>
    nlinarith [sq_pos_of_pos hc, pow_pos hc 4]
