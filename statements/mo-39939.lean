import Mathlib

/-! Source: https://mathoverflow.net/questions/39939 -/

namespace OMA.S_mo_39939

open AlgebraicGeometry CategoryTheory Opposite

/-- For an affine scheme X with coordinate ring Γ(X, ⊤), the complement U
of the vanishing set of an ideal I is affine exactly when the restrictions
of the elements of I generate the unit ideal in Γ(X, U). -/
theorem main : ∀ (X : Scheme) [IsAffine X] (I : Ideal Γ(X, ⊤)),
    let U : X.Opens := ⨆ f : I, X.basicOpen (f : Γ(X, ⊤))
    let res := X.presheaf.map ((homOfLE (show U ≤ ⊤ from le_top)).op)
    IsAffineOpen U ↔ Ideal.map res.hom I = ⊤ := by sorry

end OMA.S_mo_39939
