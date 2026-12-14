import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Endomorphism ring of a matrix representation as a subalgebra
Source: https://mathoverflow.net/questions/280625 (question body)

For any group `G`, commutative ring `F`, and matrix representation
`ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ`, the endomorphism set
`{φ : Matrix (Fin n) (Fin n) F | ∀ g : G, (ρ g : Matrix (Fin n) (Fin n) F) * φ = φ * (ρ g : Matrix (Fin n) (Fin n) F)}`
is the underlying set of an `F`-subalgebra of `Matrix (Fin n) (Fin n) F`.

Credit: @yhay81

This formalizes the statement in the question body that the endomorphism set of a
representation forms an algebra over the base field/ring; it does not address the
question's main problem of compatibility of `End(ρ_λ)` across places `λ` in a
compatible system of Galois representations.
-/

namespace OMA.S_mo_280625

theorem main :
    ∀ (G F : Type) [Group G] [CommRing F] (n : ℕ)
      (ρ : G →* (Matrix (Fin n) (Fin n) F)ˣ),
      ∃ A : Subalgebra F (Matrix (Fin n) (Fin n) F),
        (A : Set (Matrix (Fin n) (Fin n) F)) =
          {φ : Matrix (Fin n) (Fin n) F |
            ∀ g : G, (ρ g : Matrix (Fin n) (Fin n) F) * φ = φ * (ρ g : Matrix (Fin n) (Fin n) F)} := by
  sorry

end OMA.S_mo_280625
