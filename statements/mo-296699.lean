import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Distinct primes p ≠ ℓ are units in the ℓ-adic integers ℤ_ℓ

Source: https://mathoverflow.net/questions/296699 (comment on the question).

In discussing whether the geometric Frobenius acts integrally bijectively on `ℓ`-adic étale
cohomology of a smooth projective variety over a finite field of characteristic `p ≠ ℓ`, a comment
notes that `p` is a unit in the ring of `ℓ`-adic integers `ℤ_ℓ` whenever `ℓ ≠ p`.

This formalization states that for any two distinct primes `p` and `ℓ`, the natural number `p`
is a unit in `ℤ_[ℓ]`.

Credit: @yhay81

Not stated here: the main question on integral bijectivity of geometric Frobenius on `ℓ`-adic
étale cohomology and characteristic-0 lifting arguments.
-/

namespace OMA.S_mo_296699

/-- For any two distinct primes `p` and `ℓ`, `p` is a unit in the `ℓ`-adic integers `ℤ_[ℓ]`. -/
theorem main :
    ∀ (p ℓ : ℕ) [Fact ℓ.Prime], p.Prime → p ≠ ℓ → IsUnit (p : ℤ_[ℓ]) := by
  sorry

end OMA.S_mo_296699
