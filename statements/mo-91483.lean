import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Existence of a 6-vertex rigid (asymmetric) simple graph

Source: https://mathoverflow.net/questions/91483 (question body).

The question considers the class `GNA` of rigid (asymmetric) simple graphs—graphs whose only
automorphism is the identity—and asks about proof/certificate complexity lower bounds for
certifying graph asymmetry. Here we formalize the smallest nontrivial witness of a rigid simple
graph on `6` vertices (it is classical that no nontrivial simple graph on `2, 3, 4,` or `5`
vertices is rigid): there exists a simple graph `G : SimpleGraph (Fin 6)` with trivial
automorphism group (`∀ φ : G ≃g G, φ = SimpleGraph.Iso.refl`), realized explicitly by the
6-vertex graph with edges `{0,1}, {1,2}, {2,3}, {3,4}, {2,5}, {3,5}`.

Credit: @yhay81

Not stated here: non-existence of rigid graphs on 2..5 vertices, computational complexity of
`GA` / `GNA`, proof complexity lower bounds for asymmetry certificates, and coNP analogues of ETH.
-/

namespace OMA.S_mo_91483

/-- There exists a 6-vertex rigid (asymmetric) simple graph, i.e. a simple graph on `Fin 6`
whose only graph automorphism is the identity. -/
theorem main :
    ∃ G : SimpleGraph (Fin 6), ∀ φ : G ≃g G, φ = SimpleGraph.Iso.refl := by
  sorry

end OMA.S_mo_91483
