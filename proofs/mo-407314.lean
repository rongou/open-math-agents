import OMAStatements.S_mo_407314
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407314.main) := by
  rintro ⟨N, hdef, C, hC, hN⟩
  set t : ℝ := C + 1 with ht
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, t]
  have hdet : M.det ≠ 0 := by
    simp [M, Matrix.det_fin_two]; linarith
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet
  have hg : g.1 = M := rfl
  let x : {x : Fin 2 → ℝ // x ≠ 0} := ⟨![1, 0], by
    intro h; have := congrFun h 0; simp at this⟩
  have hx : x.1 = Matrix.mulVec g.1 x.1 := by
    rw [hg]; ext i; fin_cases i <;> simp [M, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfd : fderiv ℝ (fun z : Fin 2 → ℝ => Matrix.mulVec g.1 z) x.1
      = LinearMap.toContinuousLinearMap (Matrix.mulVecLin g.1) :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin g.1)).fderiv
  have key := hN g x x hx ![0, 1]
  rw [hfd] at key
  have hη : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin g.1)) ![0, 1]
      = t • (![0, 1] : Fin 2 → ℝ) := by
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hg]
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hη, map_smul_eq_mul, Real.norm_eq_abs] at key
  have hpos : 0 < N x ![0, 1] := by
    rcases (apply_nonneg (N x) ![0, 1]).lt_or_eq with h | h
    · exact h
    · have := hdef x _ h.symm
      have := congrFun this 1; simp at this
  have habs : |t| = C + 1 := by rw [abs_of_pos (by linarith)]
  rw [habs] at key
  nlinarith
