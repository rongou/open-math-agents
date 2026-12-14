import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Real.Basic

/-!
# Small Configurations in Random Hypergraphs

Source: https://mathoverflow.net/questions/93135 (comment on the question by the asker: the graph
analogy comparing global edge density `|E(A)| / |E(Γ)|` with the average local neighborhood ratio
`(1 / |V|) * ∑ x, deg_A(x) / deg_Γ(x)`, which coincide whenever `Γ` is regular).
Credit: @yhay81

For a nonempty finite vertex set `V` (`[Fintype V] [Nonempty V] [DecidableEq V]`), a `d`-regular
simple graph `Γ : SimpleGraph V` (`d ≥ 1`, `∀ v, Γ.degree v = d`), and any subgraph `A ≤ Γ`, we
state that the average local vertex density
`((Fintype.card V : ℝ)⁻¹) * ∑ v : V, (A.degree v : ℝ) / (Γ.degree v : ℝ)`
equals the global edge density `(A.edgeFinset.card : ℝ) / (Γ.edgeFinset.card : ℝ)`.

Not stated here: the random `k`-uniform hypergraph concentration question in the question body.
-/

namespace OMA.S_mo_93135

theorem main :
    ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
      (Γ A : SimpleGraph V) [DecidableRel Γ.Adj] [DecidableRel A.Adj]
      (d : ℕ), 0 < d →
      (∀ v : V, Γ.degree v = d) →
      A ≤ Γ →
      ((Fintype.card V : ℝ)⁻¹) *
        (∑ v : V, (A.degree v : ℝ) / (Γ.degree v : ℝ)) =
      (A.edgeFinset.card : ℝ) / (Γ.edgeFinset.card : ℝ) := by
  sorry

end OMA.S_mo_93135
