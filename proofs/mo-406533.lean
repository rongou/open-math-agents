import OMAStatements.S_mo_406533

open Matrix in
theorem OMA.key {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) (a : n) (s : ℝ) :
    (P - Matrix.single a a s).det = P.det - s * P.adjugate a a := by
  have h : P - Matrix.single a a s = P.updateRow a (P a + (-s) • Pi.single a 1) := by
    ext i j
    by_cases hi : i = a
    · subst hi
      by_cases hj : j = i
      · subst hj; simp [sub_eq_add_neg]
      · simp [Matrix.single_apply, hj, Pi.single_apply, Ne.symm hj]
    · simp [Matrix.single_apply, hi, Matrix.updateRow_ne hi, Ne.symm hi]
  rw [h, det_updateRow_add, det_updateRow_smul, updateRow_eq_self, adjugate_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_406533.main := by
  intro N _ _ a s z L P D
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, ← OMA.key]
  show (z • 1 - (L + D)).det = 0 ↔ (z • 1 - L - D).det = 0
  rw [sub_add_eq_sub_sub]
