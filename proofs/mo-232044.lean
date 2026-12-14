import OMAStatements.S_mo_232044
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_232044.main := by
  intro R _ C D f
  have h1 := HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences f
  have h2 := HomotopyCategory.isZero_quotient_obj_iff (CochainComplex.mappingCone f)
  have h3 := Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
  rw [← h2]
  exact h1.symm.trans h3.symm
