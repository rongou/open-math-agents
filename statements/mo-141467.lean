import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.Support

/-!
# Sheaf cohomology with compact supports (and Verdier duality?)

Source: https://mathoverflow.net/questions/141467
Credit: @yhay81

The question asks whether the cohomology of a differential-operator complex on a manifold is
paired with (and in particular has the same rank as) the compactly supported cohomology of the
formal adjoint complex, as in Poincaré/Verdier duality for the de Rham complex.

As shown by Will Sawin's counterexample in the answer, this fails for differential operators with
singularities: for the first-order operator `L(y)(x) = x y'(x) + (1/2) y(x)` on `C^∞(ℝ)` and its
formal `L²`-adjoint `L*(g)(x) = -(x g'(x) + (1/2) g(x))` on `C_c^∞(ℝ)`, one has `H⁰(L) = ker(L) = 0`
yet `H_c¹(L*) = C_c^∞(ℝ) / im(L*) ≠ 0`. We state the conjectured vanishing implication
`H⁰(L) = 0 → H_c¹(L*) = 0`, which is disproved.
-/

namespace OMA.S_mo_141467

theorem main :
    (∀ y : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) y →
        (∀ x : ℝ, x * deriv y x + (1 / 2 : ℝ) * y x = 0) →
        ∀ x : ℝ, y x = 0) →
    (∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
          ∀ x : ℝ, -(x * deriv g x + (1 / 2 : ℝ) * g x) = f x) := by
  sorry

end OMA.S_mo_141467
