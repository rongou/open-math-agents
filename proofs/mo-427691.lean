import OMAStatements.S_mo_427691

namespace OMA.S_mo_427691
open Matrix

private theorem spectral (d : ℂ) (h : Complex.normSq d ≤ 4) :
    SpectralValue (diagonal ![(2:ℂ), d]) 2 := by
  refine ⟨by norm_num, ?_, ![1,0], ?_, ?_⟩
  · intro v
    have hd := mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg (v 1))
    norm_num [normSq, Fin.sum_univ_two, Complex.normSq_mul, mul_add]
    exact hd
  · norm_num [normSq, Fin.sum_univ_two]
  · norm_num [normSq, Fin.sum_univ_two, Complex.normSq_mul]

private theorem ab_diff :
    (diagonal ![(3:ℂ),1] : M) - diagonal ![1,-1] = diagonal ![2,2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply]

end OMA.S_mo_427691

open OMA.S_mo_427691 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_427691.main := by
  let X : M := diagonal ![(3:ℂ),1]
  let Y : M := diagonal ![(1:ℂ),-1]
  let a : Fin 2 → ℝ := ![3,1]
  let b : Fin 2 → ℝ := ![1,1]
  have ha : (fun i => (a i : ℂ)) = ![3,1] := by funext i; fin_cases i <;> norm_num [a]
  have hb : (fun i => (b i : ℂ)) = ![1,1] := by funext i; fin_cases i <;> norm_num [b]
  have hc : (fun i => ((a i - b i : ℝ) : ℂ)) = ![2,0] := by funext i; fin_cases i <;> norm_num [a,b]
  refine ⟨X,Y,a,b,2, by norm_num [a], by norm_num [a], by norm_num [b], by norm_num [b], ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨1,1,by simp [Factor, Unitary, X, ha]⟩
  · refine ⟨Y,1, ?_⟩
    have hY : Yᴴ = Y := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Y, diagonal_apply, conjTranspose_apply]
    have hY2 : Y * Y = 1 := by
      rw [show Y = diagonal ![1,-1] by rfl, diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply, one_apply]
    have hD : diagonal ![1,1] = (1 : M) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply, one_apply]
    simp [Factor, Unitary, hb, hD, hY, hY2]
  · change SpectralValue ((diagonal ![3,1] : M) - diagonal ![1,-1]) 2
    rw [ab_diff]
    exact spectral 2 (by norm_num)
  · rw [hc]
    exact spectral 0 (by norm_num)
  · rintro ⟨U,V,⟨_,_,hX⟩,⟨_,_,hY⟩⟩
    rw [ha] at hX
    rw [hb] at hY
    have eX := congrArg det hX
    have eY := congrArg det hY
    simp [X, det_mul, det_diagonal, Fin.prod_univ_two] at eX
    simp [Y, det_mul, det_diagonal, Fin.prod_univ_two] at eY
    grind
