import Mathlib

/-!
# Is there a local projective model structure on simplicial sheaves?

Dmitri Pavlov, https://mathoverflow.net/questions/129002

For a site, does the local projective model structure on simplicial presheaves
restrict to simplicial sheaves? Its classes of weak equivalences and fibrations
should be the inverse images of the corresponding presheaf classes under the
inclusion. This is the restriction in Blander, Theorem 2.1, cited in the
[comment answering the first question](https://mathoverflow.net/questions/129002#comment332526_129002).

Pavlov starts with a site and singles out hypercomplete sites as a case of
interest. The theorem uses the small Grothendieck site convention of Jardine,
Theorems 5 and 6, and Blander's theorem. The site and the sets take values
in a common arbitrary universe. The line defining simplicial sheaves as
simplicial objects in sheaves of sets gives the degreewise inclusion.

The source describes the presheaf model as the left Bousfield localization
of the sectionwise projective model at all hypercovers. Hypercovers here are
augmented to a representable, with coproducts of representables in each
degree and local lifting against every boundary, as in Dugger, Hollander
and Isaksen, Definition 4.2 and Proposition 3.2. The local weak equivalences
induce weak equivalences of derived mapping spaces into every sectionwise
Kan presheaf that is local for the hypercovers. The mapping spaces use
projectively cofibrant replacements of the source and target of each tested
map and the pointwise cartesian tensor with the standard simplex.
A weak equivalence of simplicial sets is detected by localization at
anodyne extensions. These generate the Kan–Quillen weak equivalences
under saturation. The local projective cofibrations are the maps lifting
on the left against sectionwise trivial fibrations, which lift against
simplex boundaries.

The presheaf projective model is given, as in the opening paragraph.
The question cites Jardine, Theorem 5, as background on the local injective
structure. The restriction here is stated for any local projective model on
simplicial presheaves.

Not stated here: whether degreewise sheafness simplifies the fibrancy
criterion, since the question proposes no particular simplified criterion.

Controls. On the one-object identity site with the trivial topology every
presheaf is a sheaf, and the two required classes transport along the
degreewise inclusion equivalence. For the Čech nerve of a surjection
with fibers of sizes two and one, enumerating compatible boundaries in
degrees zero through three gave counts per fiber of (1, 1), (4, 1),
(8, 1), and (16, 1). The number of fillers per boundary matched the fiber
size in degree zero and was one in each positive degree.
-/

namespace OMA.S_mo_129002

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite HomotopicalAlgebra

universe u v w

abbrev SimplicialPresheaf (C : Type u) [SmallCategory C] :=
  Cᵒᵖ ⥤ SSet.{u}

abbrev SimplicialSheaf {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :=
  SimplexCategoryᵒᵖ ⥤ Sheaf J (Type u)

abbrev inclusion {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    SimplicialSheaf J ⥤ SimplicialPresheaf C :=
  (whiskeringRight SimplexCategoryᵒᵖ (Sheaf J (Type u)) (Cᵒᵖ ⥤ Type u)).obj
    (sheafToPresheaf J (Type u)) ⋙ flipFunctor _ _ _

noncomputable def sheafification {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    SimplicialPresheaf C ⥤ SimplicialSheaf J :=
  flipFunctor _ _ _ ⋙
    (whiskeringRight SimplexCategoryᵒᵖ (Cᵒᵖ ⥤ Type u) (Sheaf J (Type u))).obj
      (presheafToSheaf J (Type u))

def locallyLifts {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {A B : SSet.{u}} (i : A ⟶ B) {U V : SimplicialPresheaf C} (p : U ⟶ V) : Prop :=
  ∀ (X : C) (a : A ⟶ U.obj (op X)) (b : B ⟶ V.obj (op X)),
    CommSq a i (p.app (op X)) b →
    ∃ R : Sieve X, R ∈ J X ∧
      ∀ ⦃Y : C⦄ (g : Y ⟶ X), R g →
        ∃ lift : B ⟶ U.obj (op Y),
          i ≫ lift = a ≫ U.map g.op ∧ lift ≫ p.app (op Y) = b ≫ V.map g.op

def hypercovers {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    MorphismProperty (SimplicialPresheaf C) := fun U V p =>
  (∃ X : C, Nonempty (V ≅ yoneda.obj X ⋙ SimplicialObject.const (Type u))) ∧
  (∀ n : SimplexCategoryᵒᵖ, ∃ (I : Type u) (X : I → C),
    Nonempty (U.flip.obj n ≅ ∐ fun i => yoneda.obj (X i))) ∧
  ∀ n : ℕ, locallyLifts J (SSet.boundary.{u} n).ι p

def projectiveTrivialFibrations (C : Type u) [SmallCategory C] :
    MorphismProperty (SimplicialPresheaf C) := fun _ _ p =>
  ∀ X : C, SSet.modelCategoryQuillen.I.rlp (p.app (op X))

abbrev projectiveCofibrations (C : Type u) [SmallCategory C] :
    MorphismProperty (SimplicialPresheaf C) :=
  (projectiveTrivialFibrations C).llp

noncomputable def simplexTensor {C : Type u} [SmallCategory C] :
    SimplicialPresheaf C ⥤ (SimplexCategory ⥤ SimplicialPresheaf C) :=
  MonoidalCategory.tensoringLeft (SimplicialPresheaf C) ⋙
    (whiskeringLeft SimplexCategory (SimplicialPresheaf C) (SimplicialPresheaf C)).obj
      (SSet.stdSimplex ⋙ Functor.const Cᵒᵖ)

noncomputable def mappingSpace {C : Type u} [SmallCategory C]
    (A Z : SimplicialPresheaf C) : SSet.{u} :=
  (simplexTensor.obj A).op ⋙ yoneda.obj Z

noncomputable def mappingSpaceMap {C : Type u} [SmallCategory C]
    {A B : SimplicialPresheaf C} (g : A ⟶ B) (Z : SimplicialPresheaf C) :
    mappingSpace B Z ⟶ mappingSpace A Z :=
  whiskerRight (NatTrans.op (simplexTensor.map g)) (yoneda.obj Z)

def derivedMappingEquivalence {C : Type u} [SmallCategory C]
    {U V : SimplicialPresheaf C} (p : U ⟶ V) (Z : SimplicialPresheaf C) : Prop :=
  ∀ {A B : SimplicialPresheaf C} (g : A ⟶ B) (qA : A ⟶ U) (qB : B ⟶ V),
    projectiveCofibrations C (initial.to A) →
    projectiveCofibrations C (initial.to B) →
    projectiveTrivialFibrations C qA → projectiveTrivialFibrations C qB →
    CommSq g qA qB p →
    IsIso (SSet.anodyneExtensions.{u}.Q.map (mappingSpaceMap g Z))

def isHypercoverLocal {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (Z : SimplicialPresheaf C) : Prop :=
  (∀ X : C, SSet.modelCategoryQuillen.J.rlp (terminal.from (Z.obj (op X)))) ∧
  ∀ {U V : SimplicialPresheaf C} (p : U ⟶ V), hypercovers J p →
    derivedMappingEquivalence p Z

def localWeakEquivalences {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    MorphismProperty (SimplicialPresheaf C) := fun _ _ p =>
  ∀ Z : SimplicialPresheaf C, isHypercoverLocal J Z → derivedMappingEquivalence p Z

abbrev modelWeak {D : Type v} [Category.{w} D] (M : ModelCategory D) :
    MorphismProperty D :=
  @weakEquivalences D _ M.categoryWithWeakEquivalences

abbrev modelCof {D : Type v} [Category.{w} D] (M : ModelCategory D) :
    MorphismProperty D :=
  @cofibrations D _ M.categoryWithCofibrations

abbrev modelFib {D : Type v} [Category.{w} D] (M : ModelCategory D) :
    MorphismProperty D :=
  @fibrations D _ M.categoryWithFibrations

def IsLocalProjective {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (M : ModelCategory (SimplicialPresheaf C)) : Prop :=
  modelWeak M = localWeakEquivalences J ∧
  modelCof M = projectiveCofibrations C

theorem main :
    ∀ {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
      (M : ModelCategory (SimplicialPresheaf C)),
      IsLocalProjective J M →
      ∃ N : ModelCategory (SimplicialSheaf J),
        modelWeak N = (modelWeak M).inverseImage (inclusion J) ∧
        modelFib N = (modelFib M).inverseImage (inclusion J) := by
  sorry

end OMA.S_mo_129002
