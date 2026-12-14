import OMAStatements.S_oeis_a176042

open OMA.S_oeis_a176042

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a176042.main := by
  simp [OMA.S_oeis_a176042.a, OMA.S_oeis_a176042.cnt] <;>
    norm_num [OMA.S_oeis_a176042.a, OMA.S_oeis_a176042.cnt]
