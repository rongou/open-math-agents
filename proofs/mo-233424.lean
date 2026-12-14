import OMAStatements.S_mo_233424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233424.main := by
  intro S mem U comp hU hcomp
  let R : S := comp (fun x => ¬ mem x x)
  have hR : mem R R ↔ ¬ mem R R := by
    exact hcomp (fun x => ¬ mem x x) R
  by_cases h : mem R R
  · exact (hR.mp h) h
  · exact h (hR.mpr h)
