import OMAStatements.S_mo_232843

-- Problem: Exterior power of a torsion-free sheaf on a DVR
-- Credit: @gfreestates-stack

theorem OMA.solution : type_of% @OMA.S_mo_232843.main := fun R A M _ _ _ _ _ _ _ _ _ _ _ _ _ n =>
  let _ := Module.compHom (⋀[A]^n M) (algebraMap R A)
  have := Module.Free.of_basis ((Module.finBasis A M).exteriorPower n)
  have : IsScalarTower R A (⋀[A]^n M) :=
    ⟨fun r a x => (Algebra.smul_def r a).symm ▸ mul_smul (algebraMap R A r) a x⟩
  Module.Flat.trans R A _
