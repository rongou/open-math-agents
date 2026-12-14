import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.ContinuousOn

/-! # Integration-free existence of antiderivatives on compact intervals
Source: https://mathoverflow.net/questions/114075
Credit: @yhay81

In the discussion of whether the de Rham isomorphism can be proved without integration,
a central objection asks how one can even show that every continuous function on a real
interval has an antiderivative without integration. Following Dmitri Pavlov's construction
in the thread, we prove without using integration that every continuous function `f` on
`[a, b]` admits an antiderivative `F` on `(a, b)` with `F a = 0` and `ContinuousOn F [a, b]`:
algebraic polynomial antidifferentiation is Lipschitz in the uniform norm by Lagrange's
mean value theorem, and polynomials are uniformly dense in `C([a, b])` by Weierstrass's
approximation theorem.
-/
namespace OMA.S_mo_114075

theorem main :
    ∀ (a b : ℝ), a < b →
    ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc a b) →
      ∃ F : ℝ → ℝ, F a = 0 ∧ ContinuousOn F (Set.Icc a b) ∧
        ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x := by
  sorry

end OMA.S_mo_114075
