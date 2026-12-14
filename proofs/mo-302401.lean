import OMAStatements.S_mo_302401
import Mathlib

/-!
# Proof of `mo-302401`
-/

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_302401.main := by
  try unfold OMA.S_mo_302401.checkValue OMA.S_mo_302401.betValue
  intros
  try simp only [OMA.S_mo_302401.checkValue, OMA.S_mo_302401.betValue] at *
  grind
