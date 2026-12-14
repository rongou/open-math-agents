import OMAStatements.S_oeis_a073846

open OMA.S_oeis_a073846 in
theorem OMA.solution : type_of% @OMA.S_oeis_a073846.main := by
  grind [nthPrime, nthNonprime, a]
