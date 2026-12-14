import OMAStatements.S_mo_430668
import Mathlib

/-!
# Proof of `mo-430668`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intros
  grind
