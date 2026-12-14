import Mathlib

/-!
# A non-separable complex manifold

Source: MathOverflow question 211971, https://mathoverflow.net/questions/211971

Question: is there a non-separable complex manifold?

Every Riemann surface is second countable (Radó), so an example must have complex dimension at
least `2`. The non-paracompact complex surfaces of Calabi and Rosenlicht are separable, since they
contain a dense copy of an open subset of `ℂ^2`. The question also asks whether a non-separable
complex manifold can be normal or non-normal, and whether a separable normal non-paracompact
complex manifold exists; `main` formalizes the first question only, stating that a non-separable
complex manifold exists.

Formalization. A complex manifold of dimension `n` is a Hausdorff manifold modelled on `ℂ^n` (as
`EuclideanSpace ℂ (Fin n)`) with holomorphic transition maps, that is, `IsManifold` for the model
`𝓘(ℂ, ℂ^n)` (over `ℂ`, transition maps of any positive smoothness are holomorphic, and holomorphic
maps are analytic, so the choice `⊤` is no restriction). The manifold is required to be connected:
a disjoint union of uncountably many copies of `ℂ` would trivially be non-separable. No countability
or paracompactness assumption is made, since the question is about manifolds without them.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_211971

open scoped Manifold

theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℂ (Fin n)) M)
      (_ : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ⊤ M),
      T2Space M ∧ ConnectedSpace M ∧ ¬ TopologicalSpace.SeparableSpace M := by
  sorry

end OMA.S_mo_211971
