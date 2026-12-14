import OMAStatements.S_mo_91959
import Mathlib

/-!
# Proof of `mo-91959`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_91959.main := by
  try unfold OMA.S_mo_91959.MonoAt
  decide +kernel
