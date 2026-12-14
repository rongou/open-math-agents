import OMAStatements.S_mo_510446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  have hUU : U * U.conjTranspose = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  have hblock : ∀ i j : Fin 2,
      (OMA.S_mo_510446.trunc U * (OMA.S_mo_510446.trunc U).conjTranspose) i j =
        (if i = j then (1 : ℂ) else 0) - U (Fin.castSucc i) 2 * star (U (Fin.castSucc j) 2) := by
    intro i j
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M (Fin.castSucc i) (Fin.castSucc j)) hUU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.one_apply, Fin.castSucc_inj] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      OMA.S_mo_510446.trunc]
    change U (Fin.castSucc i) 0 * star (U (Fin.castSucc j) 0) +
        U (Fin.castSucc i) 1 * star (U (Fin.castSucc j) 1) =
      (if i = j then (1 : ℂ) else 0) - U (Fin.castSucc i) 2 * star (U (Fin.castSucc j) 2)
    exact eq_sub_of_add_eq h
  by_cases hw : U 0 2 = 0 ∧ U 1 2 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp at h0
    · ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hblock i 0, hblock i 1]
      fin_cases i <;> simp [hw.1, hw.2]
  · refine ⟨![star (U 1 2), -star (U 0 2)], ?_, ?_⟩
    · intro h
      apply hw
      have h0 : star (U 1 2) = 0 := by simpa using congrFun h 0
      have h1 : -star (U 0 2) = 0 := by simpa using congrFun h 1
      exact ⟨star_eq_zero.mp (neg_eq_zero.mp h1), star_eq_zero.mp h0⟩
    · ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hblock i 0, hblock i 1]
      fin_cases i <;> simp <;> ring
