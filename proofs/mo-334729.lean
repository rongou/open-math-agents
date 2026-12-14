import OMAStatements.S_mo_334729
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334729.main) := by
  intro h
  have := h (ZMod 2) 1
  rw [Nat.card_eq_fintype_card, Nat.card_zmod] at this
  revert this
  decide +kernel
