import Mathlib

/-! # Induced groupoid schemes
https://mathoverflow.net/questions/47622

For base-change-stable properties containing identities, the criterion is containment
of all split epimorphisms. Sufficiency works already for reflexive graphs, and
necessity needs only induction of the identity groupoid. -/
namespace OMA.S_mo_47622
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable abbrev leftLeg {A X Y : Scheme} (s t : A ⟶ X) (f : Y ⟶ X) :=
  pullback.fst (pullback.snd f s ≫ t) f ≫ pullback.fst f s
noncomputable abbrev rightLeg {A X Y : Scheme} (s t : A ⟶ X) (f : Y ⟶ X) :=
  pullback.snd (pullback.snd f s ≫ t) f

theorem main : ∀ (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    [P.ContainsIdentities],
  ((∀ {A X Y : Scheme} (s t : A ⟶ X) (e : X ⟶ A) (f : Y ⟶ X),
    e ≫ s = 𝟙 X → e ≫ t = 𝟙 X → P s → P t →
    P (leftLeg s t f) ∧ P (rightLeg s t f)) ↔
  ∀ {Y X : Scheme} (f : Y ⟶ X) (e : X ⟶ Y), e ≫ f = 𝟙 X → P f) := by sorry
end OMA.S_mo_47622
