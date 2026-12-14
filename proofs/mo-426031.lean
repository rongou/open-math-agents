import OMAStatements.S_mo_426031

open OMA.S_mo_426031 Matrix

namespace OMA.P_mo_426031
end OMA.P_mo_426031

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426031.main) := by
  intro h
  have hJ : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -1; 1, 0] = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hA : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).transpose * !![1, 0; 0, -1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hL : linearPart (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) !![1, 0; 0, -1] = 0 := by
    unfold linearPart
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hli : LinearIndependent ℝ (⇑(Pi.basisFun ℝ (Fin 2))) := (Pi.basisFun ℝ (Fin 2)).linearIndependent
  have hon : ∀ i j, dotProduct ((Pi.basisFun ℝ (Fin 2)) i) ((Pi.basisFun ℝ (Fin 2)) j)
      = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_two, Pi.single_apply]
  have hker : ∀ v, (linearPart (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) !![1, 0; 0, -1]).transpose *ᵥ v = 0 ↔
      v ∈ Submodule.span ℝ (Set.range ⇑(Pi.basisFun ℝ (Fin 2))) := by
    intro v
    rw [hL, (Pi.basisFun ℝ (Fin 2)).span_eq]
    simp
  have hr : ∀ i, (![!![0, -1; -1, 0], !![0, 1; 1, 0]] i : Matrix (Fin 2) (Fin 2) ℝ).transpose
        * ![!![0, -1; -1, 0], !![0, 1; 1, 0]] i = 1 ∧
      (![!![0, -1; -1, 0], !![0, 1; 1, 0]] i : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (Pi.basisFun ℝ (Fin 2)) i
        = -((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (Pi.basisFun ℝ (Fin 2)) i) ∧
      (![!![0, -1; -1, 0], !![0, 1; 1, 0]] i : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (Pi.basisFun ℝ (Fin 2)) i)
        = -(Pi.basisFun ℝ (Fin 2)) i ∧
      ∀ v, dotProduct v ((Pi.basisFun ℝ (Fin 2)) i) = 0 →
        dotProduct v ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (Pi.basisFun ℝ (Fin 2)) i) = 0 →
        (![!![0, -1; -1, 0], !![0, 1; 1, 0]] i : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = v := by
    intro i
    fin_cases i
    · refine ⟨?_, ?_, ?_, ?_⟩
      · ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ext k
        fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
      · ext k
        fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
      · intro v h1 h2
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] at h1 h2
        ext k
        fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h2]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ext k
        fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
      · ext k
        fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
      · intro v h1 h2
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] at h1 h2
        ext k
        fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h2]
  have := (h 2 2 _ _ _ _ hJ hA hli hon hker hr).2.1
  simp [List.ofFn_succ, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this
