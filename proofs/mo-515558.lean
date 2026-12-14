import OMAStatements.S_mo_515558

-- Problem: Reversible equational proof certificates
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

open OMA.S_mo_515558 in
theorem OMA.solution : type_of% @OMA.S_mo_515558.main := by
  intro S V a A p
  induction p with
  | refl t => simp [reverse, first, last, Valid]
  | step l r σ c b => cases b <;> simp [reverse, first, last, Valid]
  | chain p q ihp ihq =>
    obtain ⟨h1, h2, h3, h4⟩ := ihp
    obtain ⟨g1, g2, g3, g4⟩ := ihq
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [reverse, first, last]; exact g1
    · simp only [reverse, first, last]; exact h2
    · simp only [reverse]; rw [h3, g3]
    · rintro ⟨vp, vq, e⟩
      refine ⟨g4 vq, h4 vp, ?_⟩
      rw [g2, h1]
      exact e.symm
