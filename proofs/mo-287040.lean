import OMAStatements.S_mo_287040
import Mathlib.Tactic.NormNum

open OMA.S_mo_287040

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287040.main) := by
  intro h
  have hcount := h 1 (by decide)
  rw [show claimedCount 1 = 1 by simp [claimedCount]] at hcount
  have hone : Nat.card (Representations 1) = 1 := by exact_mod_cast hcount
  haveI := (Nat.card_eq_one_iff_unique.mp hone).1
  let first : Representations 1 := ⟨(1, 0, 0), by norm_num [Representations]⟩
  let second : Representations 1 := ⟨(0, 1, 0), by norm_num [Representations]⟩
  have hcoordinates := congrArg (fun x : Representations 1 => x.val.1) (Subsingleton.elim first second)
  norm_num [first, second] at hcoordinates
