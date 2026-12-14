import OMAStatements.S_mo_350002

/- Crux: for every pair of universes v and w, let C be the category of
v-small sets with objects lifted to Type (max w (v + 1)). Let X be the
cosimplicial object with X_n = Fin (n + 1) lifted to Type v and with the
usual action on ordinal maps. Let Y be the constant singleton diagram,
f : X ⟶ Y the unique map, and A the two-element set lifted to Type v.
For every simplicial map l : Δ[1] ⟶ unop ((homInto A).obj Y),
l ≫ ((homInto A).map f).unop differs from the map represented by
the edge X_1 ⟶ A assigning false to 0 and true to 1. That edge restricts
on the horn Λ[1, 0] to the image of the constant false map from the horn. -/

open CategoryTheory Limits Opposite HomotopicalAlgebra Simplicial
open OMA.S_mo_350002 SSet.modelCategoryQuillen

namespace MO350002LargeUniverses

universe v w

private abbrev Sets := ULift.{w} (Type v)

local instance : Category.{v} Sets.{v, w} := uliftCategory (Type v)

private abbrev twoLabels : Sets.{v, w} := ⟨ULift.{v} Bool⟩

private def ordinals : SimplexCategory ⥤ Sets.{v, w} where
  obj n := ⟨ULift.{v} (Fin (n.len + 1))⟩
  map f := TypeCat.ofHom fun i => ⟨f.toOrderHom i.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev singletonDiagram : SimplexCategory ⥤ Sets.{v, w} :=
  (Functor.const SimplexCategory).obj ⟨PUnit⟩

private def collapse : ordinals.{v, w} ⟶ singletonDiagram.{v, w} where
  app _ := TypeCat.ofHom fun _ => PUnit.unit
  naturality _ _ _ := rfl

private abbrev restriction := ((homInto twoLabels.{v, w}).map collapse).unop

private def mixedEdge : Δ[1] ⟶ unop ((homInto twoLabels.{v, w}).obj ordinals) :=
  SSet.yonedaEquiv.symm (TypeCat.ofHom fun i : ULift.{v} (Fin 2) => ⟨decide (i.down = 1)⟩)

private theorem mixedEdge_no_preimage
    (l : Δ[1] ⟶ unop ((homInto twoLabels.{v, w}).obj singletonDiagram)) :
    l ≫ restriction ≠ mixedEdge := by
  intro h
  have h' := congrArg (fun g => SSet.yonedaEquiv g) h
  let label : (PUnit : Type v) ⟶ ULift.{v} Bool := SSet.yonedaEquiv l
  change (TypeCat.ofHom (fun _ : ULift.{v} (Fin 2) => PUnit.unit) ≫ label) =
    TypeCat.ofHom (fun i : ULift.{v} (Fin 2) => ⟨decide (i.down = 1)⟩) at h'
  have h₀ : label PUnit.unit = ⟨false⟩ := types_congr_hom h' ⟨0⟩
  have h₁ : label PUnit.unit = ⟨true⟩ := types_congr_hom h' ⟨1⟩
  exact Bool.false_ne_true (congrArg ULift.down (h₀.symm.trans h₁))

private def constantHorn :
    (SSet.horn 1 0 : SSet.{v}) ⟶ unop ((homInto twoLabels.{v, w}).obj singletonDiagram) where
  app _ := TypeCat.ofHom fun _ => TypeCat.ofHom fun _ => ⟨false⟩
  naturality _ _ _ := rfl

private theorem mixedEdge_square :
    CommSq constantHorn (SSet.horn 1 0).ι restriction mixedEdge := by
  constructor
  apply NatTrans.ext
  funext m
  apply TypeCat.Hom.ext
  ext s
  apply TypeCat.Hom.ext
  ext i
  change false = decide (SSet.stdSimplex.asOrderHom s.val i.down = 1)
  have hs := (SSet.mem_horn_iff (0 : Fin 2) s.val).mp s.property
  have hi : SSet.stdSimplex.asOrderHom s.val i.down ≠ 1 := by
    intro hi
    apply hs
    apply Set.eq_univ_of_forall
    intro j
    fin_cases j
    · exact Or.inr rfl
    · exact Or.inl ⟨i.down, hi⟩
  simp [hi]

private theorem restriction_not_rlp : ¬ J.rlp restriction.{v, w} := by
  intro h
  haveI := h _ (horn_ι_mem_J 1 0)
  exact mixedEdge_no_preimage mixedEdge_square.lift mixedEdge_square.fac_right

private def discreteModel (C : Type*) [Category* C]
    [HasFiniteLimits C] [HasFiniteColimits C] : ModelCategory C where
  categoryWithFibrations := ⟨⊤⟩
  categoryWithCofibrations := ⟨⊤⟩
  categoryWithWeakEquivalences := ⟨MorphismProperty.isomorphisms C⟩
  cm2 := by
    change (MorphismProperty.isomorphisms C).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := by
    change (MorphismProperty.isomorphisms C).IsStableUnderRetracts
    infer_instance
  cm3b := ⟨fun _ _ => trivial⟩
  cm3c := ⟨fun _ _ => trivial⟩
  cm4a i p _ hi _ := by
    haveI : IsIso i := hi.mem
    infer_instance
  cm4b i p _ _ hp := by
    haveI : IsIso p := hp.mem
    infer_instance
  cm5a := ⟨fun f => ⟨⟨_, 𝟙 _, f, Category.id_comp _, ⟨trivial, (inferInstance : IsIso (𝟙 _))⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f => ⟨⟨_, f, 𝟙 _, Category.comp_id _, trivial, ⟨trivial, (inferInstance : IsIso (𝟙 _))⟩⟩⟩⟩

private theorem disproofAtShiftedUniverses : ¬ (type_of% @OMA.S_mo_350002.main.{v, w}) := by
  intro h
  let e : Type v ≌ Sets.{v, w} := CategoryTheory.ULift.equivalence
  haveI : HasLimits Sets.{v, w} := Adjunction.has_limits_of_equivalence e.inverse
  haveI : HasColimits Sets.{v, w} := Adjunction.has_colimits_of_equivalence e.inverse
  letI := discreteModel Sets.{v, w}
  haveI : IsFibrant twoLabels.{v, w} := ⟨trivial⟩
  have hf : ReedyCofibration collapse.{v, w} := fun _ => ⟨trivial⟩
  exact restriction_not_rlp ((h Sets.{v, w} twoLabels.{v, w}).2.1 collapse hf).1

end MO350002LargeUniverses

open MO350002LargeUniverses in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350002.main) :=
  disproofAtShiftedUniverses
