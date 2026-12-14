import OMAStatements.S_mo_336543

/-! The ReLU claim fails: with one point (n = 1, d = 0, x = 0) the single function is
w ↦ max 0 0 = 0, and a family containing the zero function is not linearly independent.
The hypothesis NoPositiveMultiple is vacuous since Fin 1 has no two distinct indices. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336543.main) := fun h =>
  (h.2.1 1 0 0 fun _ _ _ => by omega).ne_zero 0 (by simp; rfl)
