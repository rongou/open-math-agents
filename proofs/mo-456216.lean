import OMAStatements.S_mo_456216
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  refine ⟨by simp [OMA.S_mo_456216.iterateDist, ENNReal.iSup_eq_zero], by simp [OMA.S_mo_456216.iterateDist, edist_comm], ?_, ?_⟩
  · simp only [OMA.S_mo_456216.iterateDist]
    exact iSup₂_le fun x n => (edist_triangle _ ((g^[n]) x) _).trans
      (add_le_add (le_iSup₂ (f := fun x n => edist ((f^[n]) x) ((g^[n]) x)) x n)
        (le_iSup₂ (f := fun x n => edist ((g^[n]) x) ((h^[n]) x)) x n))
  · simp only [OMA.S_mo_456216.iterateDist, ENNReal.iSup_eq_zero, edist_eq_zero]
    constructor
    · intro hfg; funext x; simpa using hfg x 1
    · rintro rfl x n; rfl
