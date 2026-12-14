import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Continuous Additive Maps ℝ → ℝ Are ℝ-Linear and ℝ → ℚ Are Zero

Source: https://mathoverflow.net/questions/480547 (comment on the question).
In discussing whether a nontrivial additive map `f : ℝ → ℚ` can exist in models where
every additive map `ℝ → ℝ` is measurable (hence `ℝ`-linear), a comment notes that linear
additive maps `ℝ → ℝ` cannot have nontrivial rational image. Here we state the continuous
case:
1. Every continuous additive homomorphism `f : ℝ →+ ℝ` is `ℝ`-linear (`f (c * x) = c * f x`).
2. Every additive homomorphism `f : ℝ →+ ℚ` that is continuous as a map `ℝ → ℝ` is identically
   zero.

Conventions: additive homomorphisms are `AddMonoidHom` (`→+`), and continuity of `f : ℝ →+ ℚ`
is continuity of `fun x => (f x : ℝ)`.

Credit: @yhay81

Not stated here: the full measurability version (every Lebesgue-measurable additive map
`ℝ → ℝ` is `ℝ`-linear) and the ZF question of whether injectivity of `(ℚ, +)` implies
injectivity of `(ℝ, +)`.
-/

namespace OMA.S_mo_480547

/-- Every continuous additive map `ℝ →+ ℝ` is `ℝ`-linear, and every additive map `ℝ →+ ℚ`
that is continuous into `ℝ` is identically zero. -/
theorem main :
    (∀ f : ℝ →+ ℝ, Continuous f → ∀ c x : ℝ, f (c * x) = c * f x) ∧
    (∀ f : ℝ →+ ℚ, Continuous (fun x => (f x : ℝ)) → ∀ x : ℝ, f x = 0) := by
  sorry

end OMA.S_mo_480547
