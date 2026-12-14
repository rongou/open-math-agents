import OMAStatements.S_mo_236505

open OMA.S_mo_236505

theorem OMA.solution : type_of% @OMA.S_mo_236505.main := by
  let p : JointHistogram :=
    { density := fun i j =>
        if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
          (i.val = j.val ∧ (i.val = 1 ∨ i.val = 3)) then 1 / 4 else 0
      nonnegative := by
        intro i j
        split <;> norm_num
      x_uniform := by
        intro i
        fin_cases i <;> norm_num [Fin.sum_univ_four] <;> try split_ifs <;> try (exfalso; omega) <;> norm_num
        all_goals first | decide | linarith
      y_uniform := by
        intro j
        fin_cases j <;> norm_num [Fin.sum_univ_four] <;> try split_ifs <;> try (exfalso; omega) <;> norm_num
        all_goals first | decide | linarith }
  let q : JointHistogram :=
    { density := fun i j => if i.val = j.val then 5 / 32 else 1 / 32
      nonnegative := by
        intro i j
        split <;> norm_num
      x_uniform := by
        intro i
        fin_cases i <;> norm_num [Fin.sum_univ_four] <;> try split_ifs <;> try (exfalso; omega) <;> norm_num
        all_goals first | decide | linarith
      y_uniform := by
        intro j
        fin_cases j <;> norm_num [Fin.sum_univ_four] <;> try split_ifs <;> try (exfalso; omega) <;> norm_num
        all_goals first | decide | linarith }
  refine ⟨p, q, ?_, ?_, ?_⟩
  · norm_num [correlation, p, Fin.sum_univ_four] <;> try split_ifs <;> try (exfalso; omega) <;> norm_num
    all_goals first | decide | linarith
  · norm_num [correlation, p, q, Fin.sum_univ_four] <;> try split_ifs <;> try (exfalso; omega) <;> norm_num
    all_goals first | decide | linarith
  · have h₁ : Real.log (5 / 2) < Real.log 4 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h₂ : Real.log (1 / 2) < Real.log 4 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    norm_num [mutualInformation, p, q, Fin.sum_univ_four] <;> try split_ifs <;> try (exfalso; omega) <;> norm_num
    all_goals linarith
