import Mathlib

/-!
# Compact generators of the full subcategory on a set of compact objects
Source: https://mathoverflow.net/questions/331904

Schwede and Shipley, Definition 2.1.2, require arbitrary coproducts in the
triangulated category itself. The comment on the post points out the issue
for finite modules. We classify exactly when this prerequisite can hold,
even allowing internal coproducts that the inclusion need not preserve.
The argument uses the small-category cardinal obstruction of Freyd.

Take C to be the full subcategory in question, F its inclusion in D and r
the given set of objects. No compactness or generation assumptions on D
are needed. In the module case take D to be the stable module category,
Q the quotient modulo projectives and F the inclusion of the finite part.
The result works for any quotient functor, over any ring, in particular
both group algebras and the dual Hopf algebras for finite group schemes.

In the only possible case every family generates: even closure under
coproducts alone forces the entire category, hence so does localizing
closure. Compactness uses the canonical direct sum map of Definition 2.1.2.
-/

open CategoryTheory CategoryTheory.Limits
universe u v w

namespace OMA.S_mo_331904

variable (C : Type v) [Category.{u} C] [Preadditive C]

open Classical in
def Classification : Prop :=
  (HasCoproducts.{u} C ↔ Nonempty C ∧ ∀ X : C, IsZero X) ∧
  (HasCoproducts.{u} C →
    (∀ (X : C) (I : Type u) (A : I → C) (s : Cofan A), IsColimit s →
      Function.Bijective (fun p : Π₀ i, (X ⟶ A i) =>
        p.sum (fun i g => g ≫ s.inj i))) ∧
    (∀ (G P : Set C), G ⊆ P →
      (∀ (I : Type u) (A : I → C) (s : Cofan A), IsColimit s →
        (∀ i, A i ∈ P) → s.pt ∈ P) → P = Set.univ))

theorem main :
    ∀ (D : Type w) [Category.{u} D] (F : C ⥤ D) [F.Faithful],
    (∀ (I : Type u) (r : I → D),
      (∀ X : C, ∃ i, Nonempty (r i ≅ F.obj X)) → Classification C) ∧
    (∀ (R : Type u) [Ring R] (Q : ModuleCat.{u} R ⥤ D),
      (∀ X : C, ∃ M : ModuleCat.{u} R, Module.Finite R M ∧
        Nonempty (Q.obj M ≅ F.obj X)) → Classification C) := by
  sorry

end OMA.S_mo_331904
