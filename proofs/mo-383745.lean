import OMAStatements.S_mo_383745

open OMA.S_mo_383745 Real

-- Counterexample from the original Lean refutation, PR #13767 by @AkiRA-COM-FP.
-- The constant vector lies in the kernel of the correlation matrix.
-- The arcsine transform takes a strictly positive value on this vector.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383745.main) := by
  intro h
  obtain ⟨a, _, _, ha⟩ := h 3 (Matrix.of fun i j => if i = j then 1 else -(1 / 2))
    ⟨.ext fun i j => by simp only [Matrix.of_apply, eq_comm], fun v => by
      norm_num [quadratic, Fin.sum_univ_three, Fin.ext_iff, -Fin.val_eq_zero_iff]
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 - v 2), sq_nonneg (v 1 - v 2)]⟩ (by simp)
  have e : arcsin (1 / 2) = π / 6 := by
    rw [← sin_pi_div_six, arcsin_sin] <;> linarith [pi_pos]
  have hn := ha fun _ => 1
  norm_num [quadratic, entryArcsine, Fin.sum_univ_three, Fin.ext_iff, -Fin.val_eq_zero_iff, arcsin_neg, e] at hn
  linarith [pi_pos]
