import OMAStatements.S_mo_177630
open OMA.S_mo_177630

/-! The first two laws are set extensionality plus simp; the third reads off membership of z from h;
the fourth uses that x would be a member of itself. -/

theorem OMA.solution : type_of% @OMA.S_mo_177630.main := by
  refine ⟨?_, ?_, fun x y z h => ?_, fun x h => x.1.mem_irrefl ((congrArg (x.1 ∈ ·.1) h).mp (ZFSet.mem_insert _ _))⟩
  iterate 2 intros; ext; simp [adj, or_left_comm]
  have := congrArg (z.1 ∈ ·.1) h
  simp [adj] at this
  exact this.symm.imp (fun h => by ext; simp +contextual [adj, h]) Subtype.ext
