import Mathlib.Algebra.Tropical.Basic
import Mathlib.Data.Real.Basic

/-!
# Tropical algebraic structures

Source: https://mathoverflow.net/questions/320973 (question body).

The question asks about tropical algebraic structures, specifically the role of a negation map
in tropical semialgebras as opposed to classical additive inverses. We formalize the basic
structural properties of the min-tropical semiring `Tropical (WithTop ℝ)` and additively
idempotent semirings that explain why a tropical algebra cannot have classical additive inverses:
1. Addition in `Tropical (WithTop ℝ)` is idempotent (`a + a = a`), and `a + b = 0` implies
   `a = 0 ∧ b = 0` (so no nonzero element has an additive inverse).
2. Any additively idempotent semiring `S` (`∀ x : S, x + x = x`) admitting an injective ring
   homomorphism into a ring `R` is trivial (`∀ x y : S, x = y`).

Conventions: the min-tropical semiring over `ℝ ∪ {∞}` is `Tropical (WithTop ℝ)`, where `0` is
`Tropical.trop ⊤` and `+` is `min`.

Credit: @yhay81

Not stated here: specific constructions of tropical Lie semialgebras or classification of
general algebraic structures with a negation map.
-/

namespace OMA.S_mo_320973

theorem main :
    (∀ a : Tropical (WithTop ℝ), a + a = a) ∧
    (∀ a b : Tropical (WithTop ℝ), a + b = 0 → a = 0 ∧ b = 0) ∧
    (∀ (S R : Type) [Semiring S] [Ring R],
      (∀ x : S, x + x = x) →
      (∃ f : S →+* R, Function.Injective f) →
      ∀ x y : S, x = y) := by
  sorry

end OMA.S_mo_320973
