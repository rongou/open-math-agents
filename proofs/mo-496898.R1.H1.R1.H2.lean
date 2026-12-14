import OMAReductions.R_mo_496898_R1_H1_R1

-- Credit: @alan008
-- uses note #2503375
theorem OMA.solution : OMA.R_mo_496898_R1_H1_R1.H2 := by
  intro f _ avoid
  refine ⟨id, strictMono_id, ?_⟩
  intro _ p hp
  obtain ⟨c, hc⟩ := avoid p hp
  -- Adding c back to the shifted congruence would recover the omitted residue.
  refine ⟨⟨(p - c.val) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
  intro i _ h
  apply hc i
  have a := congrArg (fun y => (y + c.val) % p) h
  simpa only [id, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc,
    Nat.sub_add_cancel c.isLt.le, Nat.add_mod_right, zero_add, Nat.mod_eq_of_lt c.isLt] using a
