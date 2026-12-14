import OMAStatements.S_mo_295932
import Mathlib

open scoped TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295932.main) := by
  intro h
  let E00 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
  let E10 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
  let E01 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  let E11 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 0, 1]
  have key := (h ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 ![E00, E10] ![E00, E01] ?_ ?_).1 E01 E10
  · have h1 : E01 * E10 = E00 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, E10]
    have h2 : E10 * E01 = E11 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E01, E10]
    have s1 : ∑ i, ![E00, E10] i * E00 * ![E00, E01] i = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, Fin.sum_univ_two]
    have s2 : ∑ i, ![E00, E10] i * E11 * ![E00, E01] i = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E00, E01, E10, Fin.sum_univ_two]
    rw [h1, h2] at key
    unfold OMA.S_mo_295932.t at key
    rw [dif_pos (s1 ▸ Subalgebra.one_mem _), dif_pos (s2 ▸ Subalgebra.zero_mem _)] at key
    have e1 : (⟨∑ i, ![E00, E10] i * E00 * ![E00, E01] i, s1 ▸ Subalgebra.one_mem _⟩ :
        Subalgebra.center ℚ (Matrix (Fin 2) (Fin 2) ℚ)) = 1 := Subtype.ext s1
    have e2 : (⟨∑ i, ![E00, E10] i * E11 * ![E00, E01] i, s2 ▸ Subalgebra.zero_mem _⟩ :
        Subalgebra.center ℚ (Matrix (Fin 2) (Fin 2) ℚ)) = 0 := Subtype.ext s2
    rw [e1, e2, map_zero, Algebra.trace_apply, map_one, LinearMap.trace_one] at key
    have : 0 < Module.finrank ℚ (Subalgebra.center ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
      Module.finrank_pos
    norm_cast at key
    omega
  · intro a
    have l0 : a * E00 = a 0 0 • E00 + a 1 0 • E10 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E10, Matrix.mul_apply, Fin.sum_univ_two]
    have l1 : a * E10 = a 0 1 • E00 + a 1 1 • E10 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E10, Matrix.mul_apply, Fin.sum_univ_two]
    have r0 : E00 * a = a 0 0 • E00 + a 0 1 • E01 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, Matrix.mul_apply, Fin.sum_univ_two]
    have r1 : E01 * a = a 1 0 • E00 + a 1 1 • E01 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [l0, l1, r0, r1]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    abel
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, Fin.sum_univ_two]
