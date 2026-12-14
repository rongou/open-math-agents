import OMAStatements.S_mo_335360
import Mathlib

open OMA.S_mo_335360


theorem OMA.solution : type_of% @OMA.S_mo_335360.main := by
  intro G _ _ _ n hn
  have h := IsCyclic.card_powMonoidHom_ker (G := G) n
  rw [Nat.gcd_eq_right hn] at h
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)).trans h
  rw [MonoidHom.mem_ker, powMonoidHom_apply]
