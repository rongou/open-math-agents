import OMAStatements.S_mo_281537
import Mathlib
open OMA.S_mo_281537
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281537.main) := by
  intro h
  let S : Finset (Cell 2) := Finset.univ
  have he := h 2 S ⟨(0, 0, 0), Finset.mem_univ _⟩
    (fun _ _ y _ => Finset.mem_univ y)
  have hn : ¬ (∏ x ∈ S, hook S x) ∣ Nat.factorial S.card := by decide
  exact hn ⟨_, he.trans (Nat.mul_comm _ _)⟩
