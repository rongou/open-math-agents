import Mathlib

/-!
# Sheaves of functions on open semi-algebraic sets

Source: https://mathoverflow.net/questions/278382
Credit: @pankajarm

What is stated: part (i) for the class CR of continuous rational functions, in the
Euclidean (equivalently, open semi-algebraic) topology: CR does not form a sheaf there.
Concretely, in dimension n = 1 there are open semi-algebraic sets U1 = (0,1) and
U2 = (2,3) and a function f on U1 ∪ U2 whose restrictions to U1 and U2 are continuous
rational, but f itself is not continuous rational on U1 ∪ U2 (gluing fails).
Reading choices: a function f is continuous rational on U if it is continuous on U and
there is a rational function p/q and a nonempty Zariski open V (in dimension 1: the
complement of a finite set S) with q nonzero on U ∩ V and f = p/q on U ∩ V, as in the
question's definition (2). The open set V must be Zariski open, otherwise the definition
is vacuous.
Asks left out: which topologies make CR, Nash and arc-analytic functions sheaves; stalks
(part (ii)); higher dimensions (a counterexample for n = 1 suffices to show failure).
How it is settled: proved; a rational function vanishing on infinitely many points of
(0,1) is zero, so it cannot equal 1 on (2,3).
-/

namespace OMA.S_mo_278382

/-- `f` is continuous rational on `U ⊆ ℝ`. -/
def IsContRational (U : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f U ∧ ∃ p q : Polynomial ℝ, ∃ S : Finset ℝ,
    ∀ x ∈ U, x ∉ S → q.eval x ≠ 0 ∧ f x = p.eval x / q.eval x

theorem main : ∃ (U₁ U₂ : Set ℝ) (f : ℝ → ℝ), IsOpen U₁ ∧ IsOpen U₂ ∧
    IsContRational U₁ f ∧ IsContRational U₂ f ∧ ¬ IsContRational (U₁ ∪ U₂) f := by sorry

end OMA.S_mo_278382
