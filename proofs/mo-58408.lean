import OMAStatements.S_mo_58408
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_58408.main := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    have ha := (h a (Multiset.mem_cons_self a s)).2
    have hs := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
    rw [Multiset.sum_cons, Multiset.card_cons]
    obtain ⟨m, hm⟩ := ha
    omega
