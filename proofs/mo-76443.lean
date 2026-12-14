import OMAStatements.S_mo_76443

open OMA.S_mo_76443

theorem OMA.solution : type_of% @OMA.S_mo_76443.main := by
  intro A _ M _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro I J K
    constructor
    · intro h r hr
      exact Submodule.mem_colon.mpr fun s hs => h (Ideal.mul_mem_mul hr hs)
    · intro h
      exact Ideal.mul_le.mpr fun r hr s hs => Submodule.mem_colon.mp (h hr) s hs
  · intro I U V
    constructor
    · intro h r hr
      exact Submodule.mem_colon.mpr fun s hs => h (Submodule.smul_mem_smul hr hs)
    · intro h
      exact Submodule.smul_le.mpr fun r hr m hm => Submodule.mem_colon.mp (h hr) m hm
  · intro U r _
    exact Submodule.mem_colon.mpr fun s hs => U.smul_mem r hs
  · intro U V W
    refine Ideal.mul_le.mpr fun r hr s hs => Submodule.mem_colon.mpr fun u hu => ?_
    rw [mul_smul]
    exact Submodule.mem_colon.mp hr _ (Submodule.mem_colon.mp hs u hu)
  · intro U V
    exact (Submodule.annihilator_map_mkQ_eq_colon).symm
