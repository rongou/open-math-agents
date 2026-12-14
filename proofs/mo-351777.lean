import OMAStatements.S_mo_351777
open OMA.S_mo_351777

-- Same counterexample (x^2, y^2): base locus is (0,0,1), where every pencil member is singular; all steps closed by simp.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351777.main) := fun h =>
  let ⟨_, _, _, c⟩ := h ⟨1,0,0,0,0,0⟩ ⟨0,1,0,0,0,0⟩ (by simp [Conic.pencil]) ((Set.finite_singleton ![0,0,1]).subset fun p ⟨⟨i, _⟩, h⟩ => by simp [Conic.eval] at h; ext j; fin_cases i <;> fin_cases j <;> simp_all)
  by simpa [Conic.pencil, Conic.eval] using c ![0,0,1]
