import Mathlib

/-!
# A compact complex manifold containing every compact complex surface

Source: MathOverflow question 372786, https://mathoverflow.net/questions/372786

Question: is there a closed complex manifold into which every closed complex surface embeds?

Every projective surface embeds in `ℂP^5`, but non-algebraic surfaces (for instance surfaces of
class VII) do not embed in any projective variety, and the comments on the question (including a
remark attributed to Buchdahl) explain why no such universal manifold is known. `main` states that
one exists.

Formalization. A complex manifold of dimension `n` is a manifold modelled on `ℂ^n` (as
`EuclideanSpace ℂ (Fin n)`) with holomorphic transition maps, that is, `IsManifold` for the model
`𝓘(ℂ, ℂ^n)` (over `ℂ`, transition maps of any positive smoothness are holomorphic, and holomorphic
maps are analytic, so the choice `⊤` is no restriction). Closed means compact and Hausdorff (the
model has no boundary). A closed complex surface is in addition connected and of complex dimension
`2`. An embedding is a holomorphic injective immersion: holomorphic (`MDifferentiable` over `ℂ`),
injective, with injective complex differential at every point; since the surface is compact and
the target is Hausdorff, such a map is a homeomorphism onto a closed complex submanifold.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_372786

open scoped Manifold

/-- The model space `ℂ^n`. -/
abbrev Cn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- The complex surface `S` admits a holomorphic embedding into the `n`-dimensional complex
manifold `M`. -/
def EmbedsHolomorphically (S : Type) [TopologicalSpace S] [ChartedSpace (Cn 2) S]
    (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Cn n) M] : Prop :=
  ∃ f : S → M, MDifferentiable 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn n) f ∧ Function.Injective f ∧
    ∀ x : S, Function.Injective (mfderiv 𝓘(ℂ, Cn 2) 𝓘(ℂ, Cn n) f x)

theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (Cn n) M)
      (_ : IsManifold 𝓘(ℂ, Cn n) ⊤ M), CompactSpace M ∧ T2Space M ∧
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (Cn 2) S] [IsManifold 𝓘(ℂ, Cn 2) ⊤ S]
        [CompactSpace S] [T2Space S] [ConnectedSpace S], EmbedsHolomorphically S n M := by
  sorry

end OMA.S_mo_372786
