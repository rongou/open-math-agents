import OMAStatements.S_mo_414033
import Mathlib.Analysis.Convex.Contractible

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414033.main) := by
  intro h
  obtain ⟨e⟩ := h PUnit ℝ PUnit
  have hsub : Subsingleton C(PUnit, PUnit) := ⟨fun f g => by ext x⟩
  have h01 : ContinuousMap.const PUnit (0 : ℝ) ≠ ContinuousMap.const PUnit (1 : ℝ) := by
    intro heq
    have hval := congr_arg (fun f : C(PUnit, ℝ) => f PUnit.unit) heq
    simp at hval
  apply h01
  have : e.symm (ContinuousMap.const PUnit (0 : ℝ)) =
      e.symm (ContinuousMap.const PUnit (1 : ℝ)) := Subsingleton.elim _ _
  exact e.symm.injective this
