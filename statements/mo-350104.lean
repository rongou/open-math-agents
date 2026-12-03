import Mathlib

/-! Morphism in a Verdier quotient. Source: https://mathoverflow.net/questions/350104 -/
namespace OMA.S_mo_350104

open CategoryTheory CategoryTheory.Limits

theorem main : ∀ {T Q : Type*} [Category T] [Category Q]
    [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
    (P : ObjectProperty T) [P.IsTriangulated]
    (L : T ⥤ Q) [L.IsLocalization P.trW]
    (F : T) (hF : P.rightOrthogonal F) (E : T),
    Function.Bijective (L.map : (E ⟶ F) → (L.obj E ⟶ L.obj F)) := by
  sorry

end OMA.S_mo_350104
