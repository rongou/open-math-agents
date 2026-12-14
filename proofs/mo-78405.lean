import OMAStatements.S_mo_78405

open OMA.S_mo_78405

namespace OMA.P_mo_78405

def sw (d : End 1) : End 1 := (d.1, d.2 + if d.2.val % 2 = 0 then 1 else 3)

lemma sw_sw : ∀ d, sw (sw d) = d := by decide

def swE : Equiv.Perm (End 1) := ⟨sw, sw, sw_sw, sw_sw⟩

abbrev K : Diagram :=
  ⟨1, swE, fun d => decide (d.2 = 0) || decide (d.2 = 3), fun _ => true, fun _ => none⟩

lemma K_planar : K.planarKnot := by
  unfold Diagram.planarKnot Diagram.oriented Diagram.knot Diagram.localPair faceCount
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩ <;> decide

lemma K_or : (K.smooth 0 true).oriented := by
  unfold Diagram.oriented Diagram.localPair Diagram.smooth
  decide

lemma K_bad : ¬ (K.smooth 0 true).knot := by
  unfold Diagram.knot Diagram.localPair Diagram.smooth
  decide

end OMA.P_mo_78405

open OMA.P_mo_78405 in
theorem OMA.solution : type_of% @OMA.S_mo_78405.main := by
  rintro ⟨C, _, diagram, h1, h2, h3⟩
  obtain ⟨X, hX⟩ := h2 K K_planar
  have key : ∀ E : Diagram, E = diagram X → ∀ c : Fin E.n, ∀ b, E.resolution c = none →
      (E.smooth c b).oriented → (E.smooth c b).knot := by
    intro E hE
    subst hE
    intro c b hr ho
    obtain ⟨Y, hY, _⟩ := h3 X c b hr ho
    rw [← hY]
    exact h1 Y
  exact K_bad (key K hX.symm 0 true rfl K_or)
