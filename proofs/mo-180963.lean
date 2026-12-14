import OMAStatements.S_mo_180963
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h2 : n % 2 = n % 4 % 2 := (Nat.mod_mod_of_dvd n (by norm_num)).symm
  rw [Nat.add_mod, Nat.pow_mod]
  interval_cases hn : n % 4 <;> simp_all
