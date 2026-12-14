import OMAStatements.S_mo_300316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300316.main := by
  intro n hn
  have hn1 : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hX hY
    constructor
    · unfold OMA.S_mo_300316.sprod
      rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
        Matrix.trace_mul_comm Y X]
      simp
      field_simp
      ring
    · unfold OMA.S_mo_300316.sprod
      rw [Matrix.trace_mul_comm Y X, add_comm (Y * X)]
  · intro X Y Z
    unfold OMA.S_mo_300316.sprod
    have e : Matrix.trace (X * (Z * Y - Y * Z)) = - Matrix.trace ((Z * X - X * Z) * Y) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, ← Matrix.mul_assoc]
      rw [Matrix.trace_mul_cycle X Y Z]
      ring
    rw [e]
    generalize Matrix.trace ((Z * X - X * Z) * Y) = c
    generalize Matrix.trace (X * Y) = c'
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, mul_neg, neg_smul]
    abel
  · have h01 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h12 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h02 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    refine ⟨Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1,
      Matrix.single ⟨1, by omega⟩ ⟨2, by omega⟩ 1, ?_, ?_, ?_⟩
    · exact Matrix.trace_single_eq_of_ne _ _ _ h01
    · exact Matrix.trace_single_eq_of_ne _ _ _ h12
    · intro h
      have h2 := congrFun (congrFun h ⟨0, by omega⟩) ⟨2, by omega⟩
      unfold OMA.S_mo_300316.sprod at h2
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := h02.symm)] at h2
      simp [Matrix.single, Fin.ext_iff] at h2
