import OMAStatements.S_oeis_a346071

open OMA.S_oeis_a346071

theorem OMA.solution : type_of% @OMA.S_oeis_a346071.main := by
  intro t ht
  unfold OMA.S_oeis_a346071.Rep
  repeat' apply And.intro
  all_goals first | omega | ring
