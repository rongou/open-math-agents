import OMAStatements.S_oeis_a071102

open OMA.S_oeis_a071102

private theorem det_two : a 2 = 4 := by
  letI : Unique (Cell 2) := ⟨⟨(0, 0)⟩, by
    intro x
    obtain ⟨i, j⟩ := x
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    simp [hi, hj]⟩
  unfold a
  rw [Matrix.det_unique]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, kasteleyn,
    Matrix.conjTranspose_apply, Complex.I_mul_I]
  <;> norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a071102.main) := by
  intro h
  have h1 := (h.2 1 (by decide)).2
  rw [show 2 * 1 = 2 by decide, det_two] at h1
  norm_num [trigProduct] at h1