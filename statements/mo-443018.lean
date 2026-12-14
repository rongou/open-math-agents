import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Looking for analogs of the rational, p-adic, and real numbers in homotopy theory via the passage N → Z → Q → R

Source: https://mathoverflow.net/questions/443018
Credit: @yhay81

The question and comments describe the chain of algebraic universal constructions `pt → ℕ → ℤ → ℚ`:
(1) `ℕ` is the free additive monoid on a point: `f ↦ f 1` is a bijection `(ℕ →+ M) → M` for every
additive monoid `M`;
(2) `ℤ` is the group completion of `ℕ`: precomposition with `Nat.castAddMonoidHom ℤ` is a bijection
`(ℤ →+ G) → (ℕ →+ G)` for every additive group `G`;
(3) `ℚ` is the fraction field of `ℤ`: every injective ring homomorphism `f : ℤ →+* K` into a field
`K` extends uniquely along `Int.castRingHom ℚ` to a ring homomorphism `ℚ →+* K`;
(4) as an additive group, `ℚ` is divisible and an essential extension of `ℤ` (its injective envelope,
as noted in the comments).
-/

namespace OMA.S_mo_443018

theorem main :
    (∀ (M : Type) [AddMonoid M], Function.Bijective (fun f : ℕ →+ M => f 1)) ∧
    (∀ (G : Type) [AddGroup G],
      Function.Bijective (fun f : ℤ →+ G => f.comp (Nat.castAddMonoidHom ℤ))) ∧
    (∀ (K : Type) [Field K] (f : ℤ →+* K),
      Function.Injective f →
      ∃! g : ℚ →+* K, g.comp (Int.castRingHom ℚ) = f) ∧
    ((∀ (n : ℤ), n ≠ 0 → ∀ q : ℚ, ∃ r : ℚ, n • r = q) ∧
      ∀ H : AddSubgroup ℚ, (∃ q ∈ H, q ≠ 0) → ∃ m : ℤ, m ≠ 0 ∧ (m : ℚ) ∈ H) := by
  sorry

end OMA.S_mo_443018
