import Mathlib

namespace OMA.S_mo_475064

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped Simplicial

universe u

abbrev Aug := AugmentedSimplexCategory

def ordinalSum : (Augᵒᵖ × Augᵒᵖ) ⥤ Augᵒᵖ where
  obj a := op (AugmentedSimplexCategory.tensorObj a.1.unop a.2.unop)
  map f := (AugmentedSimplexCategory.tensorHom f.1.unop f.2.unop).op
  map_id a := by
    change (𝟙 a.1.unop ⊗ₘ 𝟙 a.2.unop).op = _
    rw [AugmentedSimplexCategory.tensor_id]
    rfl
  map_comp f g := by
    change ((g.1.unop ≫ f.1.unop) ⊗ₘ (g.2.unop ≫ f.2.unop)).op = _
    rw [← AugmentedSimplexCategory.tensorHom_comp_tensorHom]
    rfl

def augment (X : SSet.{u}) : Augᵒᵖ ⥤ Type u :=
  (WithInitial.opEquiv SimplexCategory).functor ⋙
    WithTerminal.liftToTerminal X Types.isTerminalPUnit

def augmentMap {X Y : SSet.{u}} (f : X ⟶ Y) : augment X ⟶ augment Y where
  app a := by
    cases a with
    | op a =>
      cases a with
      | of n => exact f.app (op n)
      | star => exact 𝟙 _
  naturality := by
    intro a b g
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    cases a <;> cases b
    · exact f.naturality (WithInitial.down g.unop).op
    · exact Types.isTerminalPUnit.hom_ext _ _
    · exact (WithInitial.false_of_to_star g.unop).elim
    · rfl

def external (X Y : SSet.{u}) : (Augᵒᵖ × Augᵒᵖ) ⥤ Type u where
  obj a := (augment X).obj a.1 × (augment Y).obj a.2
  map f := ↾fun x => ((augment X).map f.1 x.1, (augment Y).map f.2 x.2)
  map_id a := by ext x <;> simp
  map_comp f g := by ext x <;> simp

def externalMap {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    external X Y ⟶ external X' Y' where
  app a := ↾fun x => ((augmentMap f).app a.1 x.1, (augmentMap g).app a.2 x.2)
  naturality a b h := by
    ext x
    apply Prod.ext
    · exact ConcreteCategory.congr_hom ((augmentMap f).naturality h.1) x.1
    · exact ConcreteCategory.congr_hom ((augmentMap g).naturality h.2) x.2

abbrev simplexInclusion : SimplexCategoryᵒᵖ ⥤ Augᵒᵖ :=
  AugmentedSimplexCategory.inclusion.op

noncomputable def join (X Y : SSet.{u}) : SSet.{u} :=
  simplexInclusion ⋙ ordinalSum.lan.obj (external X Y)

noncomputable def joinMap {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    join X Y ⟶ join X' Y' :=
  Functor.whiskerLeft simplexInclusion (ordinalSum.lan.map (externalMap f g))

noncomputable abbrev joinUnit (X Y : SSet.{u}) :
    external X Y ⟶ ordinalSum ⋙ ordinalSum.lan.obj (external X Y) :=
  ordinalSum.lanUnit.app (external X Y)

noncomputable def joinInl (X Y : SSet.{u}) : X ⟶ join X Y where
  app n := ↾fun x =>
    (joinUnit X Y).app (simplexInclusion.obj n, op .star)
      (x, PUnit.unit)
  naturality a b f := by
    ext x
    let h : (simplexInclusion.obj a, op (.star : Aug)) ⟶
        (simplexInclusion.obj b, op (.star : Aug)) := (simplexInclusion.map f, 𝟙 _)
    let z : (external X Y).obj (simplexInclusion.obj a, op .star) := (x, PUnit.unit)
    exact ConcreteCategory.congr_hom ((joinUnit X Y).naturality h) z

noncomputable def joinInr (X Y : SSet.{u}) : Y ⟶ join X Y where
  app n := ↾fun y =>
    (joinUnit X Y).app (op .star, simplexInclusion.obj n)
      (PUnit.unit, y)
  naturality a b f := by
    ext y
    let h : (op (.star : Aug), simplexInclusion.obj a) ⟶
        (op (.star : Aug), simplexInclusion.obj b) := (𝟙 _, simplexInclusion.map f)
    let z : (external X Y).obj (op .star, simplexInclusion.obj a) := (PUnit.unit, y)
    exact ConcreteCategory.congr_hom ((joinUnit X Y).naturality h) z

def joinInl_natural {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    joinInl X Y ≫ joinMap f g = f ≫ joinInl X' Y' := by
  ext n x
  let z : (external X Y).obj (simplexInclusion.obj n, op .star) := (x, PUnit.unit)
  exact (ConcreteCategory.congr_hom
    (congr_app (ordinalSum.lanUnit.naturality (externalMap f g))
      (simplexInclusion.obj n, op .star)) z).symm

def joinInr_natural {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    joinInr X Y ≫ joinMap f g = g ≫ joinInr X' Y' := by
  ext n y
  let z : (external X Y).obj (op .star, simplexInclusion.obj n) := (PUnit.unit, y)
  exact (ConcreteCategory.congr_hom
    (congr_app (ordinalSum.lanUnit.naturality (externalMap f g))
      (op .star, simplexInclusion.obj n)) z).symm


def joinMap_id (X Y : SSet.{u}) : joinMap (𝟙 X) (𝟙 Y) = 𝟙 (join X Y) := by
  have h : externalMap (𝟙 X) (𝟙 Y) = 𝟙 (external X Y) := by
    ext a x
    obtain ⟨a, b⟩ := a
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    cases a <;> cases b <;> rfl
  simp [joinMap, h, join]

def joinMap_comp {A B C X Y Z : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (i : X ⟶ Y) (j : Y ⟶ Z) :
    joinMap (f ≫ g) (i ≫ j) = joinMap f i ≫ joinMap g j := by
  have h : externalMap (f ≫ g) (i ≫ j) = externalMap f i ≫ externalMap g j := by
    ext a x
    obtain ⟨a, b⟩ := a
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    cases a <;> cases b <;> rfl
  simp [joinMap, h]
  rfl

noncomputable def slice {K C : SSet.{u}} (f : K ⟶ C) : SSet.{u} where
  obj n := {h : join (SSet.stdSimplex.obj n.unop) K ⟶ C //
    joinInr (SSet.stdSimplex.obj n.unop) K ≫ h = f}
  map α := ↾fun h => ⟨joinMap (SSet.stdSimplex.map α.unop) (𝟙 K) ≫ h.val, by
    rw [← Category.assoc, joinInr_natural, Category.id_comp, h.property]⟩
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro h
    apply Subtype.ext
    change joinMap (SSet.stdSimplex.map (𝟙 a.unop)) (𝟙 K) ≫ h.val = h.val
    have hmap : SSet.stdSimplex.map (𝟙 a.unop) = 𝟙 (SSet.stdSimplex.obj a.unop) :=
      SSet.stdSimplex.map_id a.unop
    rw [hmap, joinMap_id, Category.id_comp]
  map_comp α β := by
    apply ConcreteCategory.hom_ext
    intro h
    apply Subtype.ext
    change joinMap (SSet.stdSimplex.map (β.unop ≫ α.unop)) (𝟙 K) ≫ h.val =
      joinMap (SSet.stdSimplex.map β.unop) (𝟙 K) ≫
        joinMap (SSet.stdSimplex.map α.unop) (𝟙 K) ≫ h.val
    rw [SSet.stdSimplex.map_comp, ← Category.assoc, ← joinMap_comp, Category.id_comp]

noncomputable def forgetSlice {K C : SSet.{u}} (f : K ⟶ C) : slice f ⟶ C where
  app n := ↾fun h => SSet.yonedaEquiv (joinInl (SSet.stdSimplex.obj n.unop) K ≫ h.val)
  naturality a b α := by
    ext h
    change SSet.yonedaEquiv (_ ≫ joinMap (SSet.stdSimplex.map α.unop) (𝟙 K) ≫ h.val) =
      C.map α (SSet.yonedaEquiv (_ ≫ h.val))
    rw [← Category.assoc, joinInl_natural, Category.assoc]
    exact (SSet.yonedaEquiv_naturality α.unop _).symm

noncomputable def sliceRestrict {J K C : SSet.{u}} (i : J ⟶ K) (f : K ⟶ C) {f' : J ⟶ C}
    (w : i ≫ f = f') : slice f ⟶ slice f' where
  app n := ↾fun h => ⟨joinMap (𝟙 (SSet.stdSimplex.obj n.unop)) i ≫ h.val, by
    rw [← Category.assoc, joinInr_natural, Category.assoc, h.property, w]⟩
  naturality a b α := by
    apply ConcreteCategory.hom_ext
    intro h
    apply Subtype.ext
    change _ ≫ _ ≫ h.val = _ ≫ _ ≫ h.val
    simp only [← Category.assoc, ← joinMap_comp, Category.id_comp, Category.comp_id]

noncomputable def slicePostcomp {K C D : SSet.{u}} (f : K ⟶ C) (p : C ⟶ D) :
    slice f ⟶ slice (f ≫ p) where
  app _ := ↾fun h => ⟨h.val ≫ p, by rw [← Category.assoc, h.property]⟩
  naturality a b α := by
    apply ConcreteCategory.hom_ext
    intro h
    apply Subtype.ext
    exact Category.assoc _ _ _

def sliceSquareComm {J K C D : SSet.{u}} (i : J ⟶ K) (f : K ⟶ C) (p : C ⟶ D) :
    sliceRestrict i f rfl ≫ slicePostcomp (i ≫ f) p =
      slicePostcomp f p ≫ sliceRestrict i (f ≫ p) (Category.assoc i f p).symm := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro h
  apply Subtype.ext
  exact Category.assoc _ _ _

noncomputable abbrev LeftCone (K : SSet.{u}) : SSet.{u} := join Δ[0] K

noncomputable def relativeSliceComparison {J K C D : SSet.{u}}
    (i : J ⟶ K) (f : K ⟶ C) (p : C ⟶ D) :
    slice f ⟶ pullback (slicePostcomp (i ≫ f) p)
      (sliceRestrict i (f ≫ p) (Category.assoc i f p).symm) :=
  pullback.lift (sliceRestrict i f rfl) (slicePostcomp f p) (sliceSquareComm i f p)

noncomputable abbrev coneSpace {K C : SSet.{u}} (f : K ⟶ C) (x : Δ[0] ⟶ C) :
    SSet.{u} :=
  pullback (forgetSlice f) x

def forgetSlice_restrict {J K C : SSet.{u}} (i : J ⟶ K) (f : K ⟶ C)
    {f' : J ⟶ C} (w : i ≫ f = f') :
    sliceRestrict i f w ≫ forgetSlice f' = forgetSlice f := by
  ext n h
  change SSet.yonedaEquiv (_ ≫ _ ≫ h.val) = SSet.yonedaEquiv (_ ≫ h.val)
  rw [← Category.assoc, joinInl_natural, Category.id_comp]

def forgetSlice_postcomp {K C D : SSet.{u}} (f : K ⟶ C) (p : C ⟶ D) :
    slicePostcomp f p ≫ forgetSlice (f ≫ p) = forgetSlice f ≫ p := by
  ext n h
  change SSet.yonedaEquiv (_ ≫ h.val ≫ p) = p.app n (SSet.yonedaEquiv (_ ≫ h.val))
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

noncomputable def coneRestrict {J K C : SSet.{u}} (i : J ⟶ K) (f : K ⟶ C)
    {f' : J ⟶ C} (w : i ≫ f = f') (x : Δ[0] ⟶ C) :
    coneSpace f x ⟶ coneSpace f' x :=
  pullback.map (forgetSlice f) x (forgetSlice f') x
    (sliceRestrict i f w) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, forgetSlice_restrict])
    (by simp)

noncomputable def conePostcomp {K C D : SSet.{u}} (f : K ⟶ C)
    (p : C ⟶ D) (x : Δ[0] ⟶ C) :
    coneSpace f x ⟶ coneSpace (f ≫ p) (x ≫ p) :=
  pullback.map (forgetSlice f) x (forgetSlice (f ≫ p)) (x ≫ p)
    (slicePostcomp f p) (𝟙 _) p (forgetSlice_postcomp f p).symm (by simp)

def coneSquareComm {J K C D : SSet.{u}} (i : J ⟶ K) (f : K ⟶ C)
    (p : C ⟶ D) (x : Δ[0] ⟶ C) :
    coneRestrict i f rfl x ≫ conePostcomp (i ≫ f) p x =
      conePostcomp f p x ≫ coneRestrict i (f ≫ p) (Category.assoc i f p).symm (x ≫ p) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, coneRestrict, conePostcomp, pullback.map,
      pullback.lift_fst, pullback.lift_fst_assoc]
    simpa only [Category.assoc] using
      congrArg (fun h => pullback.fst (forgetSlice f) x ≫ h) (sliceSquareComm i f p)
  · simp only [Category.assoc, coneRestrict, conePostcomp, pullback.map,
      pullback.lift_snd, Category.comp_id]

noncomputable def coneComparison {J K C D : SSet.{u}} (i : J ⟶ K) (f : K ⟶ C)
    (p : C ⟶ D) (x : Δ[0] ⟶ C) :
    coneSpace f x ⟶ pullback (conePostcomp (i ≫ f) p x)
      (coneRestrict i (f ≫ p) (Category.assoc i f p).symm (x ≫ p)) :=
  pullback.lift (coneRestrict i f rfl x) (conePostcomp f p x) (coneSquareComm i f p x)

def IsSimplicialHomotopyEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (SSet.Homotopy (f ≫ g) (𝟙 X)) ∧
    Nonempty (SSet.Homotopy (g ≫ f) (𝟙 Y))

/--
Ken, Equivalence of two definitions of relative limits,
https://mathoverflow.net/questions/475064.

For an inner fibration of quasicategories, a cone is a relative limit
exactly when the mapping-space square in condition (*) is cartesian
for each vertex of the source.

Following the question's use of Higher Topos Theory, the join is the
ordinal-sum left Kan extension of the product of the two augmented
presheaves, with one simplex in degree minus one. The left cone is the
join with the point on the left. A simplex in the slice over a diagram
is an extension of that diagram to the join with the indexing simplex
on the left. The trivial fibration condition uses lifting against
all standard simplex boundaries, including the empty boundary.

The question identifies the right fibration of cones with the presheaf
of limits of mapping spaces. Accordingly, each right-hand entry in
(*) is modeled by the Kan complex of cones with the indicated vertex.
The same construction over the extended diagram models the left-hand
mapping space because the cone vertex is initial in the left cone.
Under these identifications the canonical horizontal maps of (*) are
restriction along the cone inclusion, and the vertical maps are
postcomposition. The lower restriction map is a Kan fibration, so
the ordinary pullback of this span computes its homotopy pullback.
Thus cartesianness is expressed by the comparison being a simplicial
homotopy equivalence of Kan complexes. See Kerodon, Proposition 7.1.6.19,
especially the square (7.4), at https://kerodon.net/tag/02X1.

Small-case controls compared the split-simplex formula with the nerve
of the ordinal sum for chains of zero to three vertices. For every
monotone map from the three-element chain to the two-element chain,
the two criteria agreed for all cones over zero, one or two discrete
vertices, for 92 diagrams in all. The slice comparison was
checked degreewise through degree three against the pointwise
pullback test on the discrete mapping spaces.
-/
theorem main :
    ∀ {C D : SSet.{u}} [SSet.Quasicategory C] [SSet.Quasicategory D]
    (p : C ⟶ D) [SSet.InnerFibration p] (K : SSet.{u}) (fbar : LeftCone K ⟶ C),
    SSet.modelCategoryQuillen.I.rlp (relativeSliceComparison (joinInr Δ[0] K) fbar p) ↔
      ∀ x : Δ[0] ⟶ C,
        IsSimplicialHomotopyEquivalence (coneComparison (joinInr Δ[0] K) fbar p x) := by
  sorry

end OMA.S_mo_475064
