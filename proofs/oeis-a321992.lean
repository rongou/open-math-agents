import OMAStatements.S_oeis_a321992
open OMA.S_oeis_a321992
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321992.main) := fun h => by
  have := h 2 le_rfl
  rw [A014664, a, show prime 2 = 3 from Nat.nth_prime_one_eq_three, orderOf_eq_prime (by decide : (2 : ZMod 3) ^ 2 = 1) (by decide)] at this
  have ⟨b, ⟨q, r, m⟩, l⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (by exact ⟨5, by norm_num, by decide, rfl⟩)).1 this
  interval_cases b <;> simp_all <;> contradiction
