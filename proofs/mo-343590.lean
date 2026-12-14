import OMAStatements.S_mo_343590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343590.main :=
  ⟨succ_mul_catalan_eq_centralBinom, by decide +kernel,
    by simp only [catalan_eq_centralBinom_div]; decide +kernel⟩
