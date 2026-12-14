import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Star.Module

/-!
# Multiplicativity, unitarity, and additivity of the Bott periodicity loop f_p(z) = 1 + (z - 1)p

Source: https://mathoverflow.net/questions/247923 (question body).

In recalling the Bott periodicity isomorphism for `C*`-algebras, the question maps a projection
`p` to the unitary loop `f_p(z) = 1 + (z - 1) • p` for `z` on the unit circle. We formalize the
algebraic properties of `f_p(z) = 1 + (z - 1) • p` in any unital complex `*-algebra` `A`:
1. `f_p(1) = 1`,
2. `f_p(z * w) = f_p(z) * f_p(w)` for all `z, w : ℂ`,
3. if `star z * z = 1` (i.e., `|z| = 1`), then `f_p(z)` is unitary:
   `star (f_p(z)) * f_p(z) = 1` and `f_p(z) * star (f_p(z)) = 1`,
4. if `p` and `q` are orthogonal projections (`p * q = 0` and `q * p = 0`), then
   `f_{p + q}(z) = f_p(z) * f_q(z)` for all `z : ℂ`.

Conventions: `A` is a complex `*-algebra` (`[Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]`),
and `z` on the unit circle is expressed as `star z * z = 1`.

Credit: @yhay81

Not stated here: unitization `A⁺`, `K₀` and `K₁` groups, topological `K`-theory `K⁰(X)`,
and compatibility of the two Bott periodicity isomorphisms for commutative `C*`-algebras.
-/

namespace OMA.S_mo_247923

theorem main :
    ∀ (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A],
      (∀ p : A, p * p = p → star p = p →
        let f : ℂ → A := fun z => 1 + (z - 1) • p
        f 1 = 1 ∧
        (∀ z w : ℂ, f (z * w) = f z * f w) ∧
        (∀ z : ℂ, star z * z = 1 → star (f z) * f z = 1 ∧ f z * star (f z) = 1)) ∧
      (∀ p q : A, p * p = p → q * q = q → p * q = 0 → q * p = 0 →
        ∀ z : ℂ, 1 + (z - 1) • (p + q) = (1 + (z - 1) • p) * (1 + (z - 1) • q)) := by
  sorry

end OMA.S_mo_247923
