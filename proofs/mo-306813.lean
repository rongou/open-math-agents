import OMAStatements.S_mo_306813
import Mathlib
-- Credit: @pankajarm (uses Mathlib's Unitary.conjStarAlgAut)

theorem OMA.solution : type_of% @OMA.S_mo_306813.main := by
  intro R A _ _ _ _ _ _
  refine ⟨Unitary.conjStarAlgAut R A, fun u x => rfl, map_one _, fun u v x => by simp [mul_assoc],
    fun u => ?_, fun u => ?_⟩
  · ext x
    simp [Unitary.star_eq_inv]
  · constructor
    · intro h
      rw [Subalgebra.mem_center_iff]
      intro b
      have e : (u : A) * b * star (u : A) = b := by
        have := congrArg (fun φ : A ≃⋆ₐ[R] A => φ b) h
        simpa using this
      calc b * (u : A) = (u : A) * b * star (u : A) * u := by rw [e]
        _ = (u : A) * b := by rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
    · intro h
      rw [Subalgebra.mem_center_iff] at h
      ext b
      show (u : A) * b * star (u : A) = b
      rw [← h b, mul_assoc, Unitary.mul_star_self_of_mem u.2, mul_one]
