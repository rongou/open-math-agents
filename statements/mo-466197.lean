import Mathlib

/-! Source: https://mathoverflow.net/questions/466197 -/

namespace OMA.S_mo_466197

/-- Given algebra generators of A over k, an algebraically independent
tuple a gives a Noether normalization precisely when every generator is
integral over k[a]. Here k[a] is identified with its polynomial ring by
the map evaluating the variables at a. -/
theorem main : ∀ (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (d : ℕ) (a : Fin d → A) (ha : AlgebraicIndependent k a)
    (s : Finset A) (hs : Algebra.adjoin k (s : Set A) = ⊤),
    let f := MvPolynomial.aeval a
    letI : Algebra (MvPolynomial (Fin d) k) A := f.toRingHom.toAlgebra
    (Function.Injective f ∧ Module.Finite (MvPolynomial (Fin d) k) A) ↔
      ∀ x ∈ s, IsIntegral (MvPolynomial (Fin d) k) x := by sorry

end OMA.S_mo_466197
