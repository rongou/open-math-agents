import OMAReductions.R_Oppermann_oppermann_conjecture_R1_H2_R1

-- Step Oppermann.oppermann_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Oppermann.oppermann_conjecture.R1.H2.R1
-- Credit: @ryanchard
-- Bridge: apply the hypothesis at m = x - 1.

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1.H1 := by
  intro h x hx
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  obtain ⟨⟨d, hd1, hd2, _, hp⟩, ⟨e, he1, he2, _, hq⟩⟩ := h y (by omega)
  refine ⟨⟨_, ?_, hp⟩, ⟨_, ?_, hq⟩⟩
  · rw [Finset.mem_Ioo, Nat.add_sub_cancel]
    constructor <;> nlinarith
  · rw [Finset.mem_Ioo]
    constructor <;> nlinarith
