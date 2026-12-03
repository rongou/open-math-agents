import Mathlib

/-!
# Saturation by the powers of a polynomial

Source: https://mathoverflow.net/questions/346180
Credit: @marcusbuffett
-/

namespace OMA.S_mo_346180

open Set MvPolynomial

/-- Saturation discards precisely the primary components containing a power of
the saturating element. Over an algebraically closed field its zero locus is
the Zariski closure of the part of the original locus where that element is nonzero.
The closure is written as the zero locus of the vanishing ideal. -/
theorem main :
    (∀ {R : Type*} [CommRing R] (I : Ideal R) (Q : Finset (Ideal R)) (f : R),
      Q.inf id = I → (∀ J ∈ Q, J.IsPrimary) →
      ∀ g : R, (∃ n : ℕ, f ^ n * g ∈ I) ↔
        ∀ J ∈ Q, f ∉ J.radical → g ∈ J) ∧
    (∀ {k σ : Type*} [Field k] [IsAlgClosed k] [Finite σ]
      (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k),
      zeroLocus k (vanishingIdeal k (zeroLocus k I \ {x | aeval x f = 0})) =
        {x : σ → k | ∀ g : MvPolynomial σ k, (∃ n : ℕ, f ^ n * g ∈ I) → aeval x g = 0}) := by
  sorry

end OMA.S_mo_346180
