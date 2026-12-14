import Mathlib
/-! # How to combine the proofs that Cat, Top, Met etc. are not regular?
https://mathoverflow.net/questions/513430
-/
namespace OMA.S_mo_513430
open CategoryTheory Limits
universe u v w
/-- The base-change axiom of regularity. -/
def Stable (D : Type u) [Category.{v} D] : Prop :=
  ∀ {P A C B : D} (i : P ⟶ A) (q : P ⟶ C) (p : A ⟶ B) (j : C ⟶ B),
    IsPullback i q p j → IsRegularEpi p → IsRegularEpi q
/-- An endpoint subobject over which the quotient identifying two middle points has
at most singleton underlying fibers must lift through the quotient as a morphism. -/
theorem main : ∀ {D : Type u} [Category.{v} D] [HasPullbacks D]
    (U : D ⥤ Type w) [U.Faithful], Stable D →
    ∀ {R A B C : D} (a b : R ⟶ A) (p : A ⟶ B) (h : a ≫ p = b ≫ p),
    Nonempty (IsColimit (Cofork.ofπ p h)) → ∀ (j : C ⟶ B) [Mono j],
    (∀ (c : U.obj C) (x y : U.obj A), U.map p x = U.map j c →
      U.map p y = U.map j c → x = y) → ∃ l : C ⟶ A, l ≫ p = j := by sorry
end OMA.S_mo_513430
