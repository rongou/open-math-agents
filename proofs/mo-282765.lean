import OMAStatements.S_mo_282765

open CategoryTheory

universe u

namespace OMA.Mo282765Aux

private theorem type_small_of_cat_small [Small.{u} Cat.{u,u}] :
    Small.{u} (Type u) := by
  apply small_of_surjective (f := fun C : Cat.{u,u} => (C : Type u))
  intro X
  let cat : Category.{u} X :=
    { Hom := fun _ _ => PUnit.{u+1}
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit
      id_comp := fun _ => Subsingleton.elim _ _
      comp_id := fun _ => Subsingleton.elim _ _ }
  exact ⟨@Cat.of _ cat, rfl⟩

private theorem cat_not_small : ¬ Small.{u} Cat.{u,u} :=
  fun h => not_small_type.{u,u} (@type_small_of_cat_small h)

private theorem arrows_not_small : ¬ Small.{u} OMA.S_mo_282765.Arrows.{u} := by
  intro h
  apply cat_not_small
  exact small_of_surjective (f := fun A : OMA.S_mo_282765.Arrows.{u} => A.1)
    (fun C => ⟨⟨C, C, 𝟙 C⟩, rfl⟩)

private theorem operations : OMA.S_mo_282765.Operations.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    exact ⟨ULift.{u+1} X, ⟨Equiv.ulift.symm⟩⟩
  · intro P
    exact ⟨Subtype P, Subtype.val, Subtype.val_injective, fun X =>
      ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun h => ⟨⟨X, h⟩, rfl⟩⟩⟩
  · intro X P F r
    exact ⟨small_self _, small_self _, small_self _, small_self _, small_self _⟩
  · intro X Y f hf
    exact ⟨Function.surjInv hf, Function.injective_surjInv hf, Function.comp_surjInv hf⟩

private theorem all_categories : OMA.S_mo_282765.AllCategories.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨small_self _, cat_not_small⟩,
    ⟨small_self _, arrows_not_small⟩⟩
  · intro X _
    exact ⟨Cat.of X, rfl⟩
  · intro C D
    exact (Functor.equivCatHom C D).symm.bijective
  · intro C
    rfl
  · intro C D E f g
    rfl
  · exact ⟨Cat.of (AsSmall.{u+1} Cat.{u,u}), ⟨AsSmall.equiv⟩⟩

end OMA.Mo282765Aux

theorem OMA.solution : type_of% @OMA.S_mo_282765.main :=
  ⟨OMA.Mo282765Aux.operations, OMA.Mo282765Aux.all_categories⟩
