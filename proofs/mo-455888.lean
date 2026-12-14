import OMAStatements.S_mo_455888
import Mathlib
open OMA.S_mo_455888

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455888.main) := by
  intro h
  obtain ⟨q, hq, hw, hd⟩ := h 2 (by decide) (fun _ => 1) (fun _ _ _ => le_rfl)
  change Fin 4 → ℕ at q
  have e0 : q 0 = 1 + q 3 := hw 0
  have e1 : q 1 = 1 + q 2 := hw 1
  have a : q 1 ≤ q 0 := hq (by decide)
  have b : q 3 ≤ q 2 := hq (by decide)
  have e2 : q 2 = q 3 := by omega
  change dimU (n := 4) q = dimSp (m := 2) (fun _ => 1) at hd
  simp only [dimU, dimSp, Fin.prod_univ_four, Fin.prod_univ_two] at hd
  simp (disch := decide) only [if_pos, if_neg, e0, e1, e2] at hd
  norm_num at hd

