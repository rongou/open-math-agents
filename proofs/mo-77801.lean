import OMAStatements.S_mo_77801
open OMA.S_mo_77801
-- One simp call: unfold the definitions, split pairs with Prod.ext_iff, and close the Chetaev quantifier with forall_or_left and exists_ne.
theorem OMA.solution : type_of% @OMA.S_mo_77801.main := by
  intro g b _ hb
  simp [Tangent, guideAccel, Chetaev, Prod.ext_iff, hb.ne', sub_eq_zero, and_comm, forall_or_left, exists_ne, mul_assoc, hb]
