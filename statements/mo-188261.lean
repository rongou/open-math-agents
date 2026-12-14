import Mathlib

namespace OMA.S_mo_188261

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe u

variable {C : Type u} [SmallCategory C]

abbrev simplexIndex := SimplexCategoryᵒᵖ

def fromZero (n : simplexIndex) : op ⦋0⦌ ⟶ n :=
  (SimplexCategory.const n.unop ⦋0⦌ 0).op

def vertices (X : C ⥤ SSet.{u}) : C ⥤ SSet.{u} :=
  X ⋙ (SSet.evaluation.obj (op ⦋0⦌)) ⋙ Functor.const simplexIndex

def includeVertices (X : C ⥤ SSet.{u}) : vertices X ⟶ X where
  app c :=
    { app := fun n => (X.obj c).map (fromZero n)
      naturality := by
        intro n m f
        change 𝟙 _ ≫ (X.obj c).map (fromZero m) =
          (X.obj c).map (fromZero n) ≫ (X.obj c).map f
        rw [Category.id_comp, ← Functor.map_comp]
        congr 1 }
  naturality := by
    intro c d f
    ext n : 1
    exact ((X.map f).naturality (fromZero n)).symm

def grothendieckNerves (X : C ⥤ SSet.{u}) : simplexIndex ⥤ SSet.{u} :=
  X.flip ⋙ Functor.elementsFunctor ⋙ nerveFunctor

def diagonal (B : simplexIndex ⥤ SSet.{u}) : SSet.{u} :=
  Functor.diag simplexIndex ⋙ Functor.uncurry.obj B

def diagonalComparison (X : C ⥤ SSet.{u}) :
    (grothendieckNerves X).obj (op ⦋0⦌) ⟶ diagonal (grothendieckNerves X) where
  app n := ((grothendieckNerves X).map (fromZero n)).app n
  naturality := by
    let B := grothendieckNerves X
    intro n m f
    change (B.obj (op ⦋0⦌)).map f ≫ (B.map (fromZero m)).app m =
      (B.map (fromZero n)).app n ≫ ((B.map f).app n ≫ (B.obj m).map f)
    rw [(B.map (fromZero m)).naturality f, ← Category.assoc, ← NatTrans.comp_app,
      ← Functor.map_comp]
    congr 3

/-- The weight at c is the nerve of the category of arrows out of c. -/
def underNerves : Cᵒᵖ ⥤ SSet.{u} :=
  Under.mapFunctor C ⋙ nerveFunctor

noncomputable def homotopyColimitKernel (X : C ⥤ SSet.{u}) : Cᵒᵖ ⥤ C ⥤ SSet.{u} :=
  underNerves ⋙ MonoidalCategory.curriedTensor SSet.{u} ⋙
    (Functor.whiskeringLeft C SSet.{u} SSet.{u}).obj X

noncomputable def homotopyColimit (X : C ⥤ SSet.{u}) : SSet.{u} :=
  coend (homotopyColimitKernel X)

noncomputable def homotopyColimitMap {X Y : C ⥤ SSet.{u}} (f : X ⟶ Y) :
    homotopyColimit X ⟶ homotopyColimit Y :=
  coend.map
    { app := fun c =>
        Functor.whiskerRight f
          ((MonoidalCategory.curriedTensor SSet.{u}).obj (underNerves.obj c))
      naturality := by
        intro c d g
        apply NatTrans.ext
        funext e
        exact (((MonoidalCategory.curriedTensor SSet.{u}).map
          (underNerves.map g)).naturality (f.app e)).symm }

def pathComponentsMap {A B : TopCat.{u}} (f : A ⟶ B) :
    ZerothHomotopy A → ZerothHomotopy B :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun {_ _} p => ZerothHomotopy.sound (p.map f.hom.continuous))

def basedHomotopyGroupMap {A B : TopCat.{u}} (f : A ⟶ B) (n : ℕ) (x : A) :
    HomotopyGroup.Pi n A x → HomotopyGroup.Pi n B (f x) :=
  let postcompose : GenLoop (Fin n) A x → GenLoop (Fin n) B (f x) :=
    fun p => ⟨f.hom.comp p.val, fun t ht => congrArg f (p.property t ht)⟩
  Quotient.map postcompose (by
    intro p q h
    obtain ⟨H⟩ := h
    exact ⟨H.compContinuousMap f.hom⟩)

noncomputable def isWeakEquivalence {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  let realized := SSet.toTop.map f
  Function.Bijective (pathComponentsMap realized) ∧
    ∀ (n : ℕ) (_ : 0 < n) (x : SSet.toTop.obj A),
      Function.Bijective (basedHomotopyGroupMap realized n x)

/--
David Carchedi, https://mathoverflow.net/questions/188261.
The answer at https://mathoverflow.net/a/188276 gives the necessary and sufficient condition
for the vertex inclusion to induce a weak equivalence on homotopy colimits. The canonical map
from the nerve of the category of elements of the vertex diagram to the diagonal of the
bisimplicial set of degreewise category-of-elements nerves must be a weak equivalence.

The first sentence of the question gives a small indexing category and a covariant diagram
with Kan values. Its next two sentences specify the simplicially constant vertex diagram and
its canonical map, which uses the unique simplicial operator from degree zero to each degree.
The question specifies Quillen weak equivalences. We test these on geometric realization,
using path components and all positive homotopy groups at each source basepoint. The wording
computed in Quillen model structure allows the Bousfield–Kan coend model with the nerves of
the under categories as weights. See Dugger, Remark 8.9 and §8.10,
https://ncatlab.org/nlab/files/Dugger-PrimerHomotopyColimits.pdf.
The answer's degreewise Grothendieck construction is the
covariant category of elements and the diagonal uses the same simplicial operator in both
directions.

For a diagram over the single arrow 0 → 1, numerical checks used the nerves of the
indiscrete groupoids on two and three objects with an injective object map. In degrees
0–3 the coend classes and Grothendieck nerve simplices matched, with counts 5, 17, 51,
145 for the diagram and 5, 7, 9, 11 for its vertex diagram. The checks also compared
the inclusion maps and all simplicial operators between those degrees.

Not stated here: the mapping-space example and the other answer's sufficient condition,
since the necessary-and-sufficient criterion addresses the main question for a given diagram.
-/
theorem main : ∀ (X : C ⥤ SSet.{u}), (∀ c, SSet.KanComplex (X.obj c)) →
    (isWeakEquivalence (homotopyColimitMap (includeVertices X)) ↔
      isWeakEquivalence (diagonalComparison X)) := by
  sorry

end OMA.S_mo_188261
