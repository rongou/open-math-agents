import OMAStatements.S_oeis_a225913
import Mathlib

/-!
# Proof of `oeis-a225913`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_oeis_a225913.main := by
  try unfold OMA.S_oeis_a225913.oddPartAux OMA.S_oeis_a225913.oddPart OMA.S_oeis_a225913.step
  decide +kernel
