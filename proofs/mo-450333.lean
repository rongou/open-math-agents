import OMAStatements.S_mo_450333
import Mathlib
open OMA.S_mo_450333
theorem OMA.solution : type_of% @OMA.S_mo_450333.main := by
  intro a b
  ext ⟨c,d⟩
  by_cases hb : b % 2 = 0 <;> by_cases hd : d % 2 = 0 <;> by_cases ha : a = 0 <;>
    simp [centralizer, mul, hb, hd, ha, Set.mem_range, Prod.ext_iff] <;> omega
