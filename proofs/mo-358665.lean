import OMAStatements.S_mo_358665

open CategoryTheory OMA.S_mo_358665

theorem OMA.solution : type_of% @OMA.S_mo_358665.main := by
  intro C D _ _ F G adj hfull hfaith hrefl
  have : G.Full := hfull
  have : G.Faithful := hfaith
  have : F.ReflectsIsomorphisms := hrefl
  have : IsIso adj.counit := inferInstance
  have hunit_app : ∀ X : C, IsIso (adj.unit.app X) := by
    intro X
    have htri := adj.left_triangle_components X
    have hcomp : IsIso (F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X)) := by
      rw [htri]
      exact IsIso.id (F.obj X)
    have hFmap : IsIso (F.map (adj.unit.app X)) :=
      IsIso.of_isIso_comp_right (F.map (adj.unit.app X)) (adj.counit.app (F.obj X))
    exact isIso_of_reflects_iso (adj.unit.app X) F
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app adj.unit
  let e : C ≌ D :=
    { functor := F
      inverse := G
      unitIso := asIso adj.unit
      counitIso := asIso adj.counit
      functor_unitIso_comp := fun X => adj.left_triangle_components X }
  exact e.isEquivalence_functor
