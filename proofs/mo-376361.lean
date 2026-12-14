import OMAStatements.S_mo_376361

/-!
Counterexample: `A = Fin 4 → ℚ` is commutative of dimension 4, while in any `ℍ[ℚ, a, b]`
the generators `i` and `j` do not commute (`ij` has `k`-coordinate `1`, `ji` has `-1`).
-/

namespace OMA.P376361

lemma not_comm (a b : ℚ) :
    (⟨0, 1, 0, 0⟩ : QuaternionAlgebra ℚ a 0 b) * ⟨0, 0, 1, 0⟩ ≠ ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ := by
  intro h
  have := congrArg QuaternionAlgebra.imK h
  simp at this
  norm_num at this

end OMA.P376361

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376361.main) := by
  intro h
  obtain ⟨a, b, -, -, ⟨e⟩⟩ := h (Fin 4 → ℚ) (by simp)
  apply OMA.P376361.not_comm a b
  apply e.symm.injective
  rw [map_mul, map_mul, mul_comm]
