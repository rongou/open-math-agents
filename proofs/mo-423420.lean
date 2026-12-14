import OMAStatements.S_mo_423420

open OMA.S_mo_423420

private def centralMat (z : ℤ) : Heis3Z :=
  ⟨⟨!![1, 0, z; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private lemma centralMat_mem_center (z : ℤ) : centralMat z ∈ Subgroup.center Heis3Z := by
  rw [Subgroup.mem_center_iff]
  intro M
  rcases M.2 with ⟨h00, h11, h22, h10, h20, h21⟩
  ext i j
  change (M.1.1 * (centralMat z).1.1) i j = ((centralMat z).1.1 * M.1.1) i j
  fin_cases i <;> fin_cases j <;>
    simp [centralMat, Matrix.mul_apply, Fin.sum_univ_three, h00, h11, h22, h10, h20, h21]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_423420.main := by
  let X : Heis3Z :=
    ⟨⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], by decide⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  let Y : Heis3Z :=
    ⟨⟨!![1, 0, 0; 0, 1, 1; 0, 0, 1], by decide⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  refine ⟨{
    toFun := fun M => Multiplicative.ofAdd (M.1.1.1 0 2)
    invFun := fun z => ⟨centralMat (Multiplicative.toAdd z), centralMat_mem_center _⟩
    left_inv := fun M => by
      have hcomm := Subgroup.mem_center_iff.mp M.2
      rcases M.1.2 with ⟨h00, h11, h22, h10, h20, h21⟩
      have hXM : (X.1.1 * M.1.1.1) 0 2 = (M.1.1.1 * X.1.1) 0 2 :=
        congrFun (congrFun (congrArg (fun g : Heis3Z => g.1.1) (hcomm X)) 0) 2
      have h12 : M.1.1.1 1 2 = 0 := by
        simp [X, Matrix.mul_apply, Fin.sum_univ_three, h00, h11, h22, h10, h20, h21] at hXM
        omega
      have hYM : (Y.1.1 * M.1.1.1) 0 2 = (M.1.1.1 * Y.1.1) 0 2 :=
        congrFun (congrFun (congrArg (fun g : Heis3Z => g.1.1) (hcomm Y)) 0) 2
      have h01 : M.1.1.1 0 1 = 0 := by
        simp [Y, Matrix.mul_apply, Fin.sum_univ_three, h00, h11, h22, h10, h20, h21] at hYM
        omega
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [centralMat, h00, h11, h22, h10, h20, h21, h01, h12]
    right_inv := fun z => by
      simp [centralMat]
    map_mul' := fun M N => by
      rcases M.1.2 with ⟨hM00, hM11, hM22, hM10, hM20, hM21⟩
      rcases N.1.2 with ⟨hN00, hN11, hN22, hN10, hN20, hN21⟩
      have hcommM := Subgroup.mem_center_iff.mp M.2
      have hYM : (Y.1.1 * M.1.1.1) 0 2 = (M.1.1.1 * Y.1.1) 0 2 :=
        congrFun (congrFun (congrArg (fun g : Heis3Z => g.1.1) (hcommM Y)) 0) 2
      have hM01 : M.1.1.1 0 1 = 0 := by
        simp [Y, Matrix.mul_apply, Fin.sum_univ_three, hM00, hM11, hM22, hM10, hM20, hM21] at hYM
        omega
      change Multiplicative.ofAdd ((M.1.1.1 * N.1.1.1) 0 2) =
        Multiplicative.ofAdd (M.1.1.1 0 2) * Multiplicative.ofAdd (N.1.1.1 0 2)
      rw [← ofAdd_add]
      congr 1
      simp [Matrix.mul_apply, Fin.sum_univ_three, hM00, hM01, hN22]
      omega
  }⟩
