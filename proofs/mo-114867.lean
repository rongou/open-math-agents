import OMAStatements.S_mo_114867
import Mathlib.Topology.Irreducible

theorem OMA.solution : type_of% @OMA.S_mo_114867.main := by
  intro X _ A
  simpa only [OMA.S_mo_114867.IsIrreducibleSubset, Set.inter_assoc, IsPreirreducible]
    using (isPreirreducible_iff_isClosed_union_isClosed (s := A)).symm
