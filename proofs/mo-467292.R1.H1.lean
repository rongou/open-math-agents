import OMAReductions.R_mo_467292_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_467292_R1.H1 := by
  intro A B hA hB hdis X hXA hXB
  have hxA : X ∈ A.normalizer := (A.mem_normalizer_iff X).2 hXA
  have hxB : X ∈ B.normalizer := (B.mem_normalizer_iff X).2 hXB
  rw [hA.self_normalizing] at hxA
  rw [hB.self_normalizing] at hxB
  have hx : X ∈ A.toSubmodule ⊓ B.toSubmodule := ⟨hxA, hxB⟩
  rw [hdis.eq_bot] at hx
  simpa using hx
