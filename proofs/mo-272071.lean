import OMAStatements.S_mo_272071
import Mathlib
open CategoryTheory CategoryTheory.Limits
 theorem OMA.solution : type_of% @OMA.S_mo_272071.main := by
  intro A B _ _ _ _ L P _ _ adj G G' _ _ e F I
  obtain ⟨adj⟩ := adj
  obtain ⟨e⟩ := e
  constructor
  · intro n
    exact adj.map_injective _ inferInstance
  · intro q
    apply Nonempty.intro
    apply (HomologicalComplex.homologyFunctor _ _ q).mapIso
    exact HomologicalComplex.Hom.isoOfComponents (fun n => e.app _) (by intro i j _; exact (e.hom.naturality (I.cocomplex.d i j)).symm)
