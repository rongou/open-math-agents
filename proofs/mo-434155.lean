import OMAStatements.S_mo_434155
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

theorem OMA.solution : type_of% @OMA.S_mo_434155.main := by
  intro n lam hlam
  rw [Nat.subtype_card
    (Fintype.piFinset fun i : Fin n => Finset.Icc (lam i.succ) (lam i.castSucc))
    (by
      intro mu
      simp only [Fintype.mem_piFinset, Finset.mem_Icc])]
  rw [Fintype.card_piFinset]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Nat.card_Icc]
  have hle : lam i.succ ≤ lam i.castSucc := hlam (Fin.castSucc_le_succ i)
  omega
