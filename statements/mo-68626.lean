import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Analog of Peter-Weyl theorem for $G[[t]]$

Source: https://mathoverflow.net/questions/68626 (comment on unanswered question).
Credit: @yhay81

In the comments discussing the coordinate ring of `GL_1`, a commenter notes that the polynomial
ring `ℂ[u]` localized at `u` is the ring of Laurent polynomials `ℂ[u, u⁻¹]`.

We state this ring isomorphism for any commutative ring `R`: the localization
`Localization.Away (Polynomial.X : Polynomial R)` of `Polynomial R` at `Polynomial.X` is
ring-isomorphic to `LaurentPolynomial R`.

Not stated here: reductive group schemes `G[[t]]`, formal power series rings `ℂ[[t]]`, or an
analogue of the Peter-Weyl theorem for `G[[t]]`.
-/

namespace OMA.S_mo_68626

/-- For any commutative ring `R`, the localization of `Polynomial R` away from `Polynomial.X`
is ring-isomorphic to `LaurentPolynomial R`. -/
theorem main :
    ∀ (R : Type) [CommRing R],
      Nonempty (Localization.Away (Polynomial.X : Polynomial R) ≃+* LaurentPolynomial R) := by
  sorry

end OMA.S_mo_68626
