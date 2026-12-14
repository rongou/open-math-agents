import OMAReductions.R_oeis_a109907_R1
import Mathlib

-- Step oeis-a109907.R1.H2: hypothesis H2 of reduction oeis-a109907.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a109907


theorem OMA.solution : OMA.R_oeis_a109907_R1.H2 := by
  open OMA.S_oeis_a109907 in
    intro m q hq
    have hn : (cands m).Nonempty := ⟨q, hq⟩
    obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup (cands m) hn id
    refine ⟨r, ?_, (Finset.mem_filter.mp hr).2, ?_⟩
    · simp [step, hn, he]
    · exact (Finset.le_sup (f := id) hq).trans_eq he
