import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Order.WithBot

/-!
# The Degree-at-Infinity Valuation on Rational Function Fields k(t)

Source: https://mathoverflow.net/questions/343336 (question body).
The question considers an arbitrary field `k` and the rational function field `k(t)` equipped
with the additive valuation sending a ratio of nonzero polynomials `u / v` to `deg v - deg u`.

Conventions: `k(t)` is `RatFunc k`, polynomial degree is `Polynomial.natDegree`, and an
additive valuation taking values in `ℤ ∪ {+∞}` is modeled as `val : RatFunc k → WithTop ℤ`
satisfying `val f = ⊤ ↔ f = 0`, `val (f * g) = val f + val g`,
`min (val f) (val g) ≤ val (f + g)`, and `val (u / w) = (deg w - deg u : ℤ)` for nonzero
polynomials `u, w : Polynomial k`.

Credit: @yhay81

Not stated here: Bruhat-Tits buildings of Chevalley group schemes over the completion of
`k(t)` when `k` is not finite.
-/

namespace OMA.S_mo_343336

/-- For any field `k`, there exists an additive valuation `val : RatFunc k → WithTop ℤ`
sending `u / w` to `deg w - deg u` for all nonzero polynomials `u, w : Polynomial k`. -/
theorem main :
    ∀ (k : Type*) [Field k],
      ∃ val : RatFunc k → WithTop ℤ,
        (∀ f : RatFunc k, val f = ⊤ ↔ f = 0) ∧
        (∀ f g : RatFunc k, val (f * g) = val f + val g) ∧
        (∀ f g : RatFunc k, min (val f) (val g) ≤ val (f + g)) ∧
        (∀ u w : Polynomial k, u ≠ 0 → w ≠ 0 →
          val (algebraMap (Polynomial k) (RatFunc k) u /
               algebraMap (Polynomial k) (RatFunc k) w) =
            (((w.natDegree : ℤ) - (u.natDegree : ℤ)) : WithTop ℤ)) := by
  sorry

end OMA.S_mo_343336
