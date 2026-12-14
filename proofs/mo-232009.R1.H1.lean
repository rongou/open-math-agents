import OMAReductions.R_mo_232009_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_232009_R1.H1 := by
  intro V _ G t _ hcol
  refine ⟨Unit, inferInstance, ⊥, fun _ => Set.univ, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact SimpleGraph.Connected.mk fun u v => by
      cases u
      cases v
      exact ⟨SimpleGraph.Walk.nil⟩
  · intro u c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons h _ => exact h
  · exact fun _ => ⟨(), trivial⟩
  · exact fun _ _ _ => ⟨(), trivial, trivial⟩
  · exact fun _ _ _ _ _ _ _ => trivial
  · intro _
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hcol
    exact SimpleGraph.Colorable.chromaticNumber_le
      ⟨SimpleGraph.Hom.comp c ⟨Subtype.val, fun h => h⟩⟩
