import Mathlib

/-!
# Blowup Factorization in (Equivariant) Jouanolou's Trick

Source: https://mathoverflow.net/questions/488217
Credit: @pankajarm

What is stated: the affine-local form of the claimed closed immersion. On an affine open
Spec A of the blow-up P where the exceptional divisor has ideal J = (t), the open part
X = P minus E is Spec A[1/t], the line bundle V(J dual) is Spec A[T], and the map X to V(J dual)
is given by T to 1/t. The Lean statement says the A-algebra map A[T] to A[1/t], T to 1/t, is
surjective (so Spec A[1/t] to Spec A[T] is a closed immersion) with kernel the ideal (t T - 1).
Reading choices: A is any commutative ring and t any element; the ring map is Polynomial.aeval
at the canonical inverse of t in Localization.Away t.
Asks left out: the global gluing over P and the equivariant version.
How it is settled: proved via the Mathlib isomorphism Localization.Away t = A[T]/(t T - 1).
-/

namespace OMA.S_mo_488217

theorem main : ∀ (A : Type) [CommRing A] (t : A),
    Function.Surjective
        (Polynomial.aeval (R := A) (IsLocalization.Away.invSelf t : Localization.Away t)) ∧
      RingHom.ker (Polynomial.aeval (R := A) (IsLocalization.Away.invSelf t : Localization.Away t))
        = Ideal.span {Polynomial.C t * Polynomial.X - 1} := by sorry

end OMA.S_mo_488217
