import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas

/-! # Zigzag vs direct rational equivalence for localized abelian groups ℤ_(p) and ℤ_(q)
Source: https://mathoverflow.net/questions/457659

The question asks for a nontrivial example of two simply connected spaces of the
same rational homotopy type connected by a zigzag of rational homotopy equivalences
but with no direct rational homotopy equivalence between them. As noted in the
comment, for distinct primes `p ≠ q` the Eilenberg–MacLane spaces `K(ℤ_(p), n)`
and `K(ℤ_(q), n)` (`n > 1` odd) provide such an example, because homotopy classes
of maps correspond to `Hom_ℤ(ℤ_(p), ℤ_(q))`.

We formalize the underlying algebraic theorem: defining `locAtPrime p : AddSubgroup ℚ`
as `{ r : ℚ | ¬ p ∣ r.den }` (the localization `ℤ_(p)`), for any distinct primes `p ≠ q`:
(1) both inclusions `locAtPrime p →+ ℚ` and `locAtPrime q →+ ℚ` are rational
    equivalences (injective, and every `r : ℚ` has a positive integer multiple in
    the image), giving a 2-step zigzag `ℤ_(p) → ℚ ← ℤ_(q)`;
(2) every additive group homomorphism `locAtPrime p →+ locAtPrime q` and every
    `locAtPrime q →+ locAtPrime p` is identically zero.

Credit: @yhay81
-/

namespace OMA.S_mo_457659

/-- The localization `ℤ_(p)` of `ℤ` at a prime `p`, realized as the additive subgroup
of `ℚ` consisting of rationals whose reduced denominator is not divisible by `p`. -/
def locAtPrime (p : ℕ) (hp : p.Prime) : AddSubgroup ℚ where
  carrier := { r : ℚ | ¬ p ∣ r.den }
  zero_mem' := by
    change ¬ p ∣ (0 : ℚ).den
    simpa using hp.not_dvd_one
  add_mem' := by
    intro a b ha hb
    change ¬ p ∣ (a + b).den
    intro hdvd
    have hmul : p ∣ a.den * b.den := dvd_trans hdvd (Rat.add_den_dvd a b)
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · exact ha h1
    · exact hb h2
  neg_mem' := by
    intro a ha
    change ¬ p ∣ (-a).den
    simpa using ha

theorem main :
    ∀ (p q : ℕ) (hp : p.Prime) (hq : q.Prime),
      p ≠ q →
      (Function.Injective (locAtPrime p hp).subtype ∧
        ∀ r : ℚ, ∃ m : ℕ, 0 < m ∧ ∃ x : locAtPrime p hp, (x : ℚ) = (m : ℚ) * r) ∧
      (Function.Injective (locAtPrime q hq).subtype ∧
        ∀ r : ℚ, ∃ m : ℕ, 0 < m ∧ ∃ y : locAtPrime q hq, (y : ℚ) = (m : ℚ) * r) ∧
      (∀ f : locAtPrime p hp →+ locAtPrime q hq, ∀ x : locAtPrime p hp, f x = 0) ∧
      (∀ g : locAtPrime q hq →+ locAtPrime p hp, ∀ y : locAtPrime q hq, g y = 0) := by
  sorry

end OMA.S_mo_457659
