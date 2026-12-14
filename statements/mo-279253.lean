import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Existence of the Reynolds Operator in Nonmodular Invariant Theory

Source: https://mathoverflow.net/questions/279253 (comment 7 on the question).
In contrasting invariant theory over mixed-characteristic rings with the nonmodular case over
a field, the comment remarks that over fields in the nonmodular case there is a Reynolds
operator (so the invariant ring `R^G` is an `R^G`-module direct summand of `R`).

Conventions: `k` is a field, `R` is a commutative `k`-algebra, `G` is a finite group with
`(Fintype.card G : k) ≠ 0` acting on `R` by `k`-algebra automorphisms
(`[MulSemiringAction G R] [SMulCommClass G k R]`). We state that there exists a Reynolds
operator `ρ : R → R` which is additive, maps `R` into the invariants `{x | ∀ g : G, g • x = x}`,
fixes every invariant (`ρ a = a`), and is `R^G`-linear (`ρ (a * x) = a * ρ x` for invariant `a`).

Credit: @yhay81

Not stated here: modular invariant theory over mixed-characteristic rings and geometric
reductivity.
-/

namespace OMA.S_mo_279253

/-- In nonmodular invariant theory (`(|G| : k) ≠ 0`), there exists a Reynolds operator
`ρ : R → R` projecting `R` onto the invariant ring `R^G` as an `R^G`-module retraction. -/
theorem main :
    ∀ (k R G : Type*) [Field k] [CommRing R] [Algebra k R]
      [Group G] [Fintype G] [MulSemiringAction G R] [SMulCommClass G k R],
      (Fintype.card G : k) ≠ 0 →
        ∃ ρ : R → R,
          (∀ x : R, ∀ g : G, g • ρ x = ρ x) ∧
          (∀ a : R, (∀ g : G, g • a = a) → ρ a = a) ∧
          (∀ x y : R, ρ (x + y) = ρ x + ρ y) ∧
          (∀ a x : R, (∀ g : G, g • a = a) → ρ (a * x) = a * ρ x) := by
  sorry

end OMA.S_mo_279253
