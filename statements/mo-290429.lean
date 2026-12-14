import Mathlib

namespace OMA.S_mo_290429

/-- For any commutative ring `R` of prime characteristic `p` (an `𝔽_p`-algebra),
the `n`-th power of the absolute Frobenius endomorphism `x ↦ x^(p^n)`:
1. fixes every prime ideal under pullback (`Ideal.comap`), and
2. for `n ≥ 1`, is injective if and only if `R` is reduced. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p],
      (∀ (n : ℕ) (P : Ideal R) [P.IsPrime],
        Ideal.comap (iterateFrobenius R p n) P = P) ∧
      (∀ n : ℕ, 0 < n → (Function.Injective (iterateFrobenius R p n) ↔ IsReduced R)) := by
  sorry

end OMA.S_mo_290429
