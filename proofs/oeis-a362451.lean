import OMAStatements.S_oeis_a362451

open OMA.S_oeis_a362451

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a362451.main := by
  decide +kernel
