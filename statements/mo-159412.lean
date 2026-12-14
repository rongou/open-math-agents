import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Disproof: K-theory (and K₁ = units) does not commute with completion for local rings
Source: https://mathoverflow.net/questions/159412

Question 1 asks whether the algebraic K-theory spectra `K(A)` and `K(Â)` of a
Noetherian local ring `A` and its maximal-ideal completion `Â` can be homotopy
equivalent. As noted in the comments and acknowledged in the author's edit,
this fails already at `K₁`: for a local ring `R`, `K₁(R) ≅ Rˣ` (and in general
`Rˣ` is a direct summand of `K₁(R)`), yet for the Noetherian local ring
`A = ℤ_(p)` and its `p`-adic completion `Â = ℤ_[p]`, the unit groups `ℤ_(p)ˣ`
and `ℤ_[p]ˣ` are not isomorphic (`ℤ_(p)ˣ` is countable while `ℤ_[p]ˣ` is
uncountable).

We formalize the affirmative claim that for every prime `p`, the unit group of
`Localization.AtPrime (Ideal.span {(p : ℤ)})` is isomorphic to `(ℤ_[p])ˣ`, and
disprove it in `OMA.disproof`.

Credit: @yhay81
-/

namespace OMA.S_mo_159412

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      haveI : (Ideal.span {(p : ℤ)}).IsPrime :=
        (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr
          (Nat.prime_iff_prime_int.mp Fact.out)
      Nonempty ((Localization.AtPrime (Ideal.span {(p : ℤ)}))ˣ ≃* (ℤ_[p])ˣ) := by
  sorry

end OMA.S_mo_159412
