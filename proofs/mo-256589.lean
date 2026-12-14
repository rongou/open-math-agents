import OMAStatements.S_mo_256589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_256589.main := by
  intro F _
  refine ⟨!![1, 0, 0; 0, 1, 0; 1, 1, 1], ?_, ?_⟩
  · simp [Matrix.det_fin_three]
  · rintro σ p ⟨hp0, hp1, -⟩ n ⟨a, b, rfl⟩ h
    have key : ∀ j, (!![1, 0, 0; 0, 1, 0; 1, 1, 1] : Matrix (Fin 3) (Fin 3) F) 2 j
        = p 2 2 * (1 + Matrix.single 0 2 a + Matrix.single 1 2 b : Matrix (Fin 3) (Fin 3) F)
            (σ 2) j := by
      intro j
      rw [h, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hp0, hp1, zero_mul, zero_add]
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      generalize σ 2 = i
      fin_cases i <;> simp <;> exact Or.inl rfl
    have k0 := key 0
    have k1 := key 1
    generalize σ 2 = i at k0 k1
    fin_cases i <;> simp at k0 k1
