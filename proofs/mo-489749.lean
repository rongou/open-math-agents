import OMAStatements.S_mo_489749

open OMA.S_mo_489749

-- Take q = 0 and u = 1: simp reduces g 0 1 1 to -(4 * n), which is not positive.
theorem OMA.solution : type_of% @OMA.S_mo_489749.main := fun n hn h =>
  absurd (h 0 (by simp [radiusSq]) 1 fun e => by simpa using congrFun e ⟨0, hn⟩) (by simp [g, radiusSq])
