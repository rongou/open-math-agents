import OMAStatements.S_mo_275278
import Mathlib

/-!
# Proof of `mo-275278`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_275278.main := by
  decide +kernel
