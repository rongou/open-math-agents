import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# No nonzero global solution to the ODE f' = -f² on ℝ

Source: https://mathoverflow.net/questions/486889 (comment on the question)

A comment on the question notes that there are no (nontrivial) global solutions on `ℝ` to
the local differential equation `f' = -f²`.

We formalize this: any function `f : ℝ → ℝ` satisfying `HasDerivAt f (-(f x)^2) x` for
all `x : ℝ` is identically zero (`∀ x : ℝ, f x = 0`).

Conventions: `HasDerivAt` from Mathlib on `ℝ`.

Credit: @yhay81

Not stated: synthetic differential geometry, Axiom (A19) in Moerdijk–Reyes, and local
Picard–Lindelöf existence theorems.
-/

namespace OMA.S_mo_486889

theorem main :
    ∀ f : ℝ → ℝ, (∀ x : ℝ, HasDerivAt f (-(f x) ^ 2) x) → ∀ x : ℝ, f x = 0 := by
  sorry

end OMA.S_mo_486889
