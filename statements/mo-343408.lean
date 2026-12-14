import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Colimit of a constant diagram is the coproduct over connected components

Source: https://mathoverflow.net/questions/343408 (question body).

In motivating the question of whether the `∞`-category of derived or spectral schemes admits all
colimits over constant diagrams, the question notes that in a category with small coproducts, the
colimit of any constant diagram `D_S : C ⥤ D` with value `S` is isomorphic to the coproduct of
copies of `S` indexed by the connected components of `C`.

This formalization constructs the canonical cocone `constCocone C S` on `(Functor.const C).obj S`
with point `∐ (fun _ : ConnectedComponents C => S)` and states that it is a colimit cocone (so
the colimit exists and is isomorphic to that coproduct), and that when `C` is connected, this
coproduct is isomorphic to `S`.

Credit: @yhay81

Not stated here: the main question on colimits over constant diagrams in the `∞`-category of
derived or spectral schemes.
-/

namespace OMA.S_mo_343408

open CategoryTheory Limits

/-- The canonical cocone on the constant diagram `(Functor.const C).obj S` with point
`∐ (fun _ : ConnectedComponents C => S)`. -/
noncomputable def constCocone (C : Type) [SmallCategory C] {D : Type} [SmallCategory D]
    [HasCoproducts.{0} D] (S : D) : Cocone ((Functor.const C).obj S) where
  pt := ∐ (fun _ : ConnectedComponents C => S)
  ι :=
    { app := fun j => Sigma.ι (fun _ : ConnectedComponents C => S) (ConnectedComponents.mk j)
      naturality := fun {j₁ j₂} f => by
        have h : ConnectedComponents.mk j₁ = ConnectedComponents.mk j₂ :=
          Quotient.sound' (Relation.ReflTransGen.single (Or.inl ⟨f⟩))
        simp [h] }

/-- For any small category `C`, any small category `D` with small coproducts, and any `S : D`,
the canonical cocone `constCocone C S` with point `∐ (_ : ConnectedComponents C), S` is a colimit
cocone for the constant diagram `(Functor.const C).obj S`; moreover, if `C` is connected, then
this coproduct is isomorphic to `S`. -/
theorem main :
    ∀ {C D : Type} [SmallCategory C] [SmallCategory D] [HasCoproducts.{0} D] (S : D),
      Nonempty (IsColimit (constCocone C S)) ∧
      (IsConnected C → Nonempty ((∐ (fun _ : ConnectedComponents C => S)) ≅ S)) := by
  sorry

end OMA.S_mo_343408
