import Mathlib

/-!
# Characterization of pseudo monomorphisms and pseudo epimorphisms in Cat (pseudomonomorphisms)

Source: https://mathoverflow.net/questions/321971
Credit: @isaiahadams7

The post asks:
'Is there a known characterization (and possibly a reference) for pseudomono and pseudoepi in Cat?'

`main` states the characterization of the pseudomonomorphisms of the 2-category Cat given by
Mike Shulman in a comment: a functor is pseudomonic iff it is faithful and full on isomorphisms.
The pseudoepi half of the question (open on the page) is NOT covered.

Reading choices:
* A 1-cell `F : C ⥤ D` of the 2-category Cat is pseudomonic when, for every category `X`, the
  postcomposition functor `(X ⥤ C) ⥤ (X ⥤ D)` is faithful and full on isomorphisms (the standard
  2-categorical definition, as on the nLab page cited in the comment). Here `X` ranges over all
  categories with objects in `Type w` and morphisms in `Type w'`, for arbitrary universe levels.
* Faithfulness of postcomposition: `whiskerRight α F = whiskerRight β F` implies `α = β`.
  Full on isomorphisms of postcomposition: every natural isomorphism `G ⋙ F ≅ H ⋙ F` is
  `isoWhiskerRight e F` for some natural isomorphism `e : G ≅ H`.
* A functor `F` is full on isomorphisms when every isomorphism `F a ≅ F b` is `F.mapIso e` for
  some isomorphism `e : a ≅ b`.
* The answer is read as yes: `main` is the iff characterization.

Disclosure: no answers on the page; Mike Shulman states this characterization in a comment
('the pseudomonics are just the functors that are (1) faithful and (2) full onto isomorphisms'),
without proof. The pseudoepi case is left open in the comments (Emily, Tim Campion).
-/

open CategoryTheory

namespace OMA.S_mo_321971

universe w w' v₁ v₂ u₁ u₂

/-- A functor `F` is full on isomorphisms: every isomorphism `F a ≅ F b` is the image under `F`
of an isomorphism `a ≅ b`. -/
def FullOnIsos {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    Prop :=
  ∀ (a b : C) (g : F.obj a ≅ F.obj b), ∃ e : a ≅ b, F.mapIso e = g

/-- `F` is a pseudomonomorphism in the 2-category Cat: for every category `X` (objects in
`Type w`, morphisms in `Type w'`), postcomposition with `F` from `X ⥤ C` to `X ⥤ D` is faithful
and full on isomorphisms. -/
def Pseudomonic {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    Prop :=
  ∀ (X : Type w) [Category.{w'} X],
    (∀ (G H : X ⥤ C) (α β : G ⟶ H), Functor.whiskerRight α F = Functor.whiskerRight β F → α = β) ∧
    (∀ (G H : X ⥤ C) (e : G ⋙ F ≅ H ⋙ F), ∃ e' : G ≅ H, Functor.isoWhiskerRight e' F = e)

/-- A functor is a pseudomonomorphism in Cat iff it is faithful and full on isomorphisms. -/
theorem main : ∀ {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D),
    Pseudomonic.{w, w'} F ↔ F.Faithful ∧ FullOnIsos F := by
  sorry

end OMA.S_mo_321971
