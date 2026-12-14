import Mathlib

/-!
# Inertia and the automorphisms of the universal family
https://mathoverflow.net/questions/208926

Use total categories. B is the test category, q : D ⥤ B the category of
families with the chosen notion of isomorphism, F : M ⥤ D the family
classified by the identity of the moduli stack. Thus its value at a
test object x is F.obj x and the projection from M is F ⋙ q.
For a presentation of the moduli problem by its structured families F
is fully faithful (in particular for an equivalence onto those families).
No descent hypothesis is needed for this comparison.

In the pairs description of inertia (Stacks Project, Tag 036X), a point
over x is a vertical automorphism and a morphism over f is precisely the
commuting square below. For relative Aut the same square is taken on
the pulled-back families. Testing every f includes changes of base, not
just isomorphisms within one fibre.
-/

namespace OMA.S_mo_208926
open CategoryTheory
universe u v w i j k
variable {M : Type u} {D : Type v} {B : Type w}
  [Category.{i} M] [Category.{j} D] [Category.{k} B]

/-- Functorial action on automorphism groups. -/
def onAut (q : D ⥤ B) (x : D) : Aut x →* Aut (q.obj x) where
  toFun := q.mapIso
  map_one' := by apply Iso.ext; exact q.map_id x
  map_mul' a b := by apply Iso.ext; exact q.map_comp b.hom a.hom

/-- Automorphisms over the identity of the test object. -/
def vertical (q : D ⥤ B) (x : D) : Subgroup (Aut x) :=
  (onAut q x).ker

/-- The actual map induced by evaluating on the universal family. -/
def comparison (F : M ⥤ D) (q : D ⥤ B) (x : M) :
    vertical (F ⋙ q) x →* vertical q (F.obj x) :=
  ((onAut F x).comp (vertical (F ⋙ q) x).subtype).codRestrict _ (fun a => a.property)

/-- An isomorphism on the groups over each object that identifies exactly
the morphisms of the two categories of pairs over the moduli stack. -/
def Identifies (F : M ⥤ D) (q : D ⥤ B) : Prop :=
  ∃ e : ∀ x, vertical (F ⋙ q) x ≃* vertical q (F.obj x),
    (∀ x a, e x a = comparison F q x a) ∧
    ∀ (x y : M) (f : x ⟶ y) (a : vertical (F ⋙ q) x) (b : vertical (F ⋙ q) y),
      (a.val.hom ≫ f = f ≫ b.val.hom ↔
        (e x a).val.hom ≫ F.map f = F.map f ≫ (e y b).val.hom)

/-- Pulling a vertical automorphism back along a cartesian arrow.
In a category fibred in groupoids every arrow is cartesian. -/
def HasTransport (p : M ⥤ B) : Prop :=
  ∀ (x y : M) (f : x ⟶ y) (b : vertical p y),
    ∃ a : vertical p x, a.val.hom ≫ f = f ≫ b.val.hom

/-- For categories fibred in groupoids the comparison is an isomorphism
exactly when it is bijective on vertical automorphisms.
With structure retained the groups agree canonically. For a faithful
forgetful functor the precise obstruction is failure to lift some vertical
automorphism. In particular, forgetting a marking retains exactly its
stabilizer, as illustrated by the two-point set over a point. -/
theorem main :
    (∀ (F : M ⥤ D) (q : D ⥤ B), HasTransport (F ⋙ q) →
      (∀ (x y : M) (f : x ⟶ y) (a b : vertical q (F.obj x)),
        a.val.hom ≫ F.map f = b.val.hom ≫ F.map f → a = b) →
      (Identifies F q ↔ ∀ x, Function.Bijective (comparison F q x))) ∧
    (∀ (F : M ⥤ D) (q : D ⥤ B) [F.Faithful],
      Identifies F q ↔ ∀ x, Function.Surjective (comparison F q x)) ∧
    (∀ (F : M ⥤ D) (q : D ⥤ B) [F.Full] [F.Faithful], Identifies F q) ∧
    (∀ (T : D) (x : Under T) (q : D ⥤ B) (a : vertical q x.right),
      a ∈ Set.range (comparison (Under.forget T) q x) ↔ x.hom ≫ a.val.hom = x.hom) ∧
    (∃ x : Under (PUnit : Type), x.right = Bool ∧
      ¬ Function.Surjective (comparison (Under.forget (PUnit : Type))
        ((Functor.const (Type 0)).obj (PUnit : Type)) x)) := by sorry

end OMA.S_mo_208926
