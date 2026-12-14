import OMAStatements.S_mo_298147

open OMA.S_mo_298147 Matrix

-- A = C + R with R * R = 0, so noncomm_ring expands A ^ 3; the extra term R * C * R has zero diagonal.
theorem OMA.solution : type_of% @OMA.S_mo_298147.main := by
  intro n A k b _
  set C := fixedPart A k
  set R := rowPart A k
  simp [show A ^ 3 = C ^ 3 + C^2 * R + C * R * C + R * C^2 + R * C * R by
    rw [show A = C + R by ext; simp [C, R, fixedPart, rowPart, ite_add_ite]]
    noncomm_ring [show R * R = 0 by ext; simp [mul_apply, R, rowPart]], funext_iff,
    fun i => show (R*C*R) i i = 0 by simp +contextual [mul_apply, R, rowPart]]
