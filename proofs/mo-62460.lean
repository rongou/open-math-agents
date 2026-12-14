import OMAStatements.S_mo_62460
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_62460.main := by
  constructor
  · intro A hA
    rw [Matrix.mem_specialOrthogonalGroup_iff] at hA
    obtain ⟨horth, hdet⟩ := hA
    rw [Matrix.mem_orthogonalGroup_iff] at horth
    have key : (A - 1).det = 0 := by
      have e1 : A - 1 = A * (1 - Aᵀ) := by
        rw [Matrix.mul_sub, Matrix.mul_one, horth]
      have e2 : (A - 1).det = (1 - Aᵀ).det := by
        rw [e1, Matrix.det_mul, hdet, one_mul]
      have e3 : (1 - Aᵀ) = (1 - A)ᵀ := by
        rw [Matrix.transpose_sub, Matrix.transpose_one]
      have e4 : (1 - A) = -(A - 1) := by rw [neg_sub]
      have eA : (A - 1).det = (1 - A).det := by rw [e2, e3, Matrix.det_transpose]
      have eB : (1 - A).det = -(A - 1).det := by
        rw [e4, Matrix.det_neg]; norm_num [Fintype.card_fin]
      have e5 := eA.trans eB
      linarith [e5]
    obtain ⟨v, hv, hmul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr key
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul
    exact hmul
  · rintro ⟨v, hv, hfix⟩
    have mem1 : (!![1,0,0; 0,-1,0; 0,0,-1] : Matrix (Fin 3) (Fin 3) ℝ)
        ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.det_fin_three]
    have mem2 : (!![(-1),0,0; 0,-1,0; 0,0,1] : Matrix (Fin 3) (Fin 3) ℝ)
        ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.det_fin_three]
    have h1 := hfix _ mem1
    have h2 := hfix _ mem2
    have c11 := congrFun h1 1
    have c12 := congrFun h1 2
    have c20 := congrFun h2 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at c11 c12 c20
    have e0 : v 0 = 0 := by linarith
    have e1 : v 1 = 0 := by linarith
    have e2 : v 2 = 0 := by linarith
    apply hv
    funext i
    fin_cases i <;> simp_all
