import OMAStatements.S_mo_215832
open OMA.S_mo_215832

-- Split into all goals, then one ext + simp (unfolding cot, coad, graph, dualBr; lie_lie for Jacobi) + ring closes each.
theorem OMA.solution : type_of% @OMA.S_mo_215832.main := by
  intro _ _ _ _ _ a _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p => ⟨p + (p.2 a • a, 0), ?_, ?_⟩⟩ <;> intros <;> (try constructor) <;> (try ext) <;> simp [cot, coad, graph, dualBr, pairT, delta, lie_lie, *, ← lie_skew _ a, -lie_skew] <;> ring
