import Mathlib

/-!
# A convex intersection criterion for quotient modules
Source: https://mathoverflow.net/questions/489076

We take the unital case explicitly allowed in the question. Semisimplicity
is expressed by separation of points by complex characters. The spectrum
used here is the full character space of A, even for a nonradical ideal.

For each unit coset represented by x, multiply its Gelfand transform by
the transforms of elements of the unit ball of A, then project the resulting
elements to the quotient. A single closed convex set missing zero must meet
every such set of products. This condition involves only pointwise spectral
data, the unit balls and the linear quotient map.
-/

namespace OMA.S_mo_489076

/-- The equivalence onto a subspace realizes the Banach space isomorphism.
The evaluation identity expresses compatibility with the dual module action. -/
theorem main :
    ∀ (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (sep : ∀ x y : A, (∀ χ : A →ₐ[ℂ] ℂ, χ x = χ y) → x = y)
    (I : Ideal A) [IsClosed (I : Set A)],
    (∃ (S : Submodule ℂ (A →L[ℂ] ℂ)) (e : (A ⧸ I) ≃L[ℂ] S),
      ∀ (a : A) (z : A ⧸ I) (b : A),
        (e (Ideal.Quotient.mk I a * z)).val b = (e z).val (a * b)) ↔
    ∃ C : Set (A ⧸ I), IsClosed C ∧ Convex ℝ C ∧ 0 ∉ C ∧
      ∀ x : A, ‖Ideal.Quotient.mk I x‖ = 1 →
        ∃ b y : A, ‖b‖ ≤ 1 ∧ (∀ χ : A →ₐ[ℂ] ℂ, χ y = χ x * χ b) ∧
          Ideal.Quotient.mk I y ∈ C := by sorry

end OMA.S_mo_489076
