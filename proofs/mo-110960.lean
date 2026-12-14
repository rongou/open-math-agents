import OMAStatements.S_mo_110960
import Mathlib

/-!
# Proof of `mo-110960`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_110960.main := by
  intros
  grind
