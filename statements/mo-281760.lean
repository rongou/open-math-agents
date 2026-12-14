import Mathlib
/-! # On the preservation of equivariant cohomology in certain quotients
https://mathoverflow.net/questions/281760

Counterexample family: disjoint translates of a cellular circle, with G infinite cyclic
and H=G. There is one free orbit of vertices and one of loop edges, with zero
cellular boundary. In degree one, evaluation on the generating edge identifies
compact cellular cohomology with the Laurent polynomial ring. The quotient is
one circle; summation over the edge fibre is evaluation at 1.
-/
namespace OMA.S_mo_281760
open LaurentPolynomial
noncomputable def transfer (a : LaurentPolynomial ℤ) : ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) a
/-- The proposed preservation, specialized to the above free, locally finite G-CW
complex. Injectivity of the orbit map means the class freely generates its span. -/
theorem main : ∀ a : LaurentPolynomial ℤ,
    Function.Injective (fun r : LaurentPolynomial ℤ => r * a) →
    Function.Injective (fun r : ℤ => r * transfer a) := by sorry
end OMA.S_mo_281760
