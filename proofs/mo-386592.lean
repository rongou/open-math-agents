import OMAStatements.S_mo_386592
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386592.main := by
  intro a b h
  have hr : Set.range ![a,b] = ({a,b} : Set (MvPolynomial (Fin 2) ℂ)) := by
    ext x
    simp [Set.mem_range, Fin.exists_fin_two, eq_comm]
    grind
  rw [← hr]
  exact ⟨h.aevalEquiv.symm⟩
