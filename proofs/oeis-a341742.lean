import OMAStatements.S_oeis_a341742

open OMA.S_oeis_a341742

theorem OMA.solution : type_of% @OMA.S_oeis_a341742.main := by
  intro h1 _
  exfalso
  exact h1 2 (by norm_num) 2 3 (by norm_num) (by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, parent]
    norm_num)
