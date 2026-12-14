import OMAStatements.S_mo_480846

open Matrix OMA.S_mo_480846

private lemma area (x z : Fin 6 → ℚ) (i j k : Fin 6) :
    ((addRow (Matrix.of ![fun _ => 1, x]) z).submatrix id ![i,j,k]).det =
      (x k - x j) * z i + (x i - x k) * z j + (x j - x i) * z k := by
  rw [det_fin_three]
  change z i * 1 * x k - z i * 1 * x j - z j * 1 * x k + z j * 1 * x i +
    z k * 1 * x j - z k * 1 * x i = _
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480846.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 6) ℚ := of ![fun _ => 1, ![0,-3,-8,-6,-12,-18]]
  let B : Matrix (Fin 2) (Fin 6) ℚ := of ![fun _ => 1, ![0,-3,-8,-6,-12,-17]]
  let v : Fin 6 → ℚ := ![0,0,0,-1,-2,-5]
  have hab : SameMinors A B := by
    intro e
    simp only [det_fin_two, submatrix_apply, id_eq]
    generalize e 0 = i
    generalize e 1 = j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, of_apply]
  obtain ⟨w, hw⟩ := h ℚ 2 6 A B hab v
  have h₁ := hw ![0,1,2]
  have h₂ := hw ![0,3,4]
  have h₃ := hw ![1,3,5]
  have h₄ := hw ![2,4,5]
  have h₅ := hw ![0,1,3]
  rw [area, area] at h₁ h₂ h₃ h₄ h₅
  change ((-8 - -3) * 0 + (0 - -8) * 0 + (-3 - 0) * 0 : ℚ) = 0 ↔
    (-8 - -3) * w 0 + (0 - -8) * w 1 + (-3 - 0) * w 2 = 0 at h₁
  change ((-12 - -6) * 0 + (0 - -12) * (-1) + (-6 - 0) * (-2) : ℚ) = 0 ↔
    (-12 - -6) * w 0 + (0 - -12) * w 3 + (-6 - 0) * w 4 = 0 at h₂
  change ((-18 - -6) * 0 + (-3 - -18) * (-1) + (-6 - -3) * (-5) : ℚ) = 0 ↔
    (-17 - -6) * w 1 + (-3 - -17) * w 3 + (-6 - -3) * w 5 = 0 at h₃
  change ((-18 - -12) * 0 + (-8 - -18) * (-2) + (-12 - -8) * (-5) : ℚ) = 0 ↔
    (-17 - -12) * w 2 + (-8 - -17) * w 4 + (-12 - -8) * w 5 = 0 at h₄
  change ((-6 - -3) * 0 + (0 - -6) * 0 + (-3 - 0) * (-1) : ℚ) = 0 ↔
    (-6 - -3) * w 0 + (0 - -6) * w 1 + (-3 - 0) * w 3 = 0 at h₅
  norm_num at h₁ h₂ h₃ h₄ h₅
  exact h₅ (by linarith)
