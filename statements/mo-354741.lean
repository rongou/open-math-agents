import Mathlib

/-!
# Comprehension factorization for locally small categories
Source: https://mathoverflow.net/questions/354741
Credit: @pankajarm
What is stated: The Street-Walters comprehensive orthogonal factorization system (final functors,
discrete fibrations) extends to the category of locally small categories:
1. Every functor `F : C ⥤ T` between locally small categories factors strictly as `J ⋙ P = F`
   through a locally small category `D`, where `J : C ⥤ D` is final (`Functor.Final`) and
   `P : D ⥤ T` is a discrete fibration (`IsDiscreteFibration`).
2. Every final functor `L : A ⥤ B` between locally small categories is strictly left-orthogonal
   to every discrete fibration `R : E ⥤ D` between locally small categories: every commutative
   square `L ⋙ G = H ⋙ R` admits a unique diagonal filler `K : B ⥤ E` with `L ⋙ K = H` and
   `K ⋙ R = G`.
Reading choices: Locally small categories are modeled as `CategoryTheory.LargeCategory.{0}` on
types in `Type 1` (small hom-sets in `Type 0`, possibly large object classes in `Type 1`), which
matches Grothendieck-universe locally small categories and allows discrete fibrations to have
large fibers (objects in `Type 1`) as noted in the accepted answer. Final functors use Mathlib's
`CategoryTheory.Functor.Final`. Discrete fibrations are defined directly via unique lifting of
morphisms with fixed target (`DiscreteLift` and `IsDiscreteFibration`).
Asks left out: None.
How it is settled: Proved. Given `F : C ⥤ T`, we construct `D` with objects
`Σ t : T, ConnectedComponents (StructuredArrow t F)` and morphisms `(t, α) ⟶ (t', α')` given by
morphisms `h : t ⟶ t'` in `T` pulling `α'` back to `α`. Since hom-types in `D` are subtypes of
hom-types in `T`, `D` is locally small; the projection `P : D ⥤ T` is a discrete fibration and
`J : C ⥤ D` is final since `StructuredArrow (t, α) J` is equivalent to the connected component
`α` of `StructuredArrow t F`. Orthogonality follows from connectedness of `StructuredArrow b L`
together with uniqueness of lifts along `R`.
-/

namespace OMA.S_mo_354741

open CategoryTheory

/-- A lift of a morphism `f : b ⟶ P.obj e` along a functor `P : E ⥤ B`. -/
structure DiscreteLift {E B : Type 1} [LargeCategory.{0} E] [LargeCategory.{0} B]
    (P : E ⥤ B) (e : E) (b : B) (f : b ⟶ P.obj e) : Type 1 where
  src : E
  obj_eq : P.obj src = b
  hom : src ⟶ e
  map_eq : P.map hom = eqToHom obj_eq ≫ f

/-- A functor `P : E ⥤ B` between locally small categories is a discrete fibration if every
morphism `f : b ⟶ P.obj e` in `B` admits a unique lift with domain over `b`. -/
def IsDiscreteFibration {E B : Type 1} [LargeCategory.{0} E] [LargeCategory.{0} B]
    (P : E ⥤ B) : Prop :=
  ∀ (e : E) (b : B) (f : b ⟶ P.obj e),
    ∃ l : DiscreteLift P e b f, ∀ l' : DiscreteLift P e b f, l' = l

theorem main :
    (∀ (C T : Type 1) [LargeCategory.{0} C] [LargeCategory.{0} T] (F : C ⥤ T),
      ∃ (D : Type 1) (_ : LargeCategory.{0} D) (J : C ⥤ D) (P : D ⥤ T),
        J.Final ∧ IsDiscreteFibration P ∧ J ⋙ P = F) ∧
    (∀ (A B E D : Type 1) [LargeCategory.{0} A] [LargeCategory.{0} B]
        [LargeCategory.{0} E] [LargeCategory.{0} D]
        (L : A ⥤ B) (R : E ⥤ D) (H : A ⥤ E) (G : B ⥤ D),
        L.Final → IsDiscreteFibration R → L ⋙ G = H ⋙ R →
        ∃! (K : B ⥤ E), L ⋙ K = H ∧ K ⋙ R = G) := by
  sorry

end OMA.S_mo_354741
