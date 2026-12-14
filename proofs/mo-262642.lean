import OMAStatements.S_mo_262642
import Mathlib

/-!
# Proof of `mo-262642`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_262642.main := by
  intros
  grind
