import Mathlib.Topology.Constructions

/-!
# Non-density of bijections in endomorphisms (fiberwise density for the object classifier)

Source: https://mathoverflow.net/questions/485341
Credit: @yhay81

The question asks whether the inclusion of an étale complete localic groupoid
`G` into its localic category `γ G` is dense over `G_0`. As explained in the
second comment, fiberwise density fails: for the object classifier, a point
corresponds to a set `X` (with the discrete topology), its locale of
endomorphisms is the product space `X → X`, and its locale of automorphisms
is the subspace of bijections `X → X`. Because the set of injective functions
`X → X` is closed in the product topology, the set of bijections is never
dense in `X → X` whenever `|X| ≥ 2`.

We state the claim that there exists a nontrivial discrete space `X` for which
`{f : X → X | Function.Bijective f}` is dense in `X → X`, and disprove it
(`OMA.disproof`).
-/

namespace OMA.S_mo_485341

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : DiscreteTopology X) (_ : Nontrivial X),
      Dense {f : X → X | Function.Bijective f} := by
  sorry

end OMA.S_mo_485341
