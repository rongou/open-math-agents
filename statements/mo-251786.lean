import Mathlib

/-!
# Spectral information in the scalar Toeplitz extension

Source: https://mathoverflow.net/questions/251786

The question allows an arbitrary self-adjoint element of the Toeplitz algebra.
Write `q` for the quotient from the bounded operators to the Calkin algebra.
The image `S` of the Toeplitz algebra in the Calkin algebra is closed, and the
given Toeplitz extension identifies `S` with `C(Circle, ℂ)` via `e`. The
Toeplitz algebra is the preimage of `S` because it contains all compact
operators. Thus `e x` is the bulk symbol when `q H = x`, and equality under
`q` is exactly equality of bulk symbols for two lifts of `x`.

The essential spectrum is the range of the symbol. The second conclusion
describes exactly the possible actions of self-adjoint lifts on a prescribed
unit vector. The inner product condition says that its diagonal matrix
element is real. In particular any real eigenvalue can be assigned to the
vector. Prescribing a nonzero orthogonal image instead makes the same vector
cease to be an eigenvector, without changing the bulk symbol.
-/

namespace OMA.S_mo_251786

theorem main :
    ∀ {E Q : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [CStarAlgebra Q] (q : (E →L[ℂ] E) →⋆ₐ[ℂ] Q)
      (hq : ∀ K : E →L[ℂ] E, q K = 0 ↔ IsCompactOperator K)
      (S : StarSubalgebra ℂ Q) [IsClosed (S : Set Q)] (e : S ≃ₐ[ℂ] C(Circle, ℂ))
      (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (x : S) (hx : q H = (x : Q)),
      spectrum ℂ (q H) = Set.range (fun z : Circle => e x z) ∧
      ∀ u w : E, ‖u‖ = 1 →
        ((∃ B : E →L[ℂ] E, q B = q H ∧ IsSelfAdjoint B ∧ B u = w) ↔
          star (inner ℂ u w) = inner ℂ u w) := by sorry

end OMA.S_mo_251786
