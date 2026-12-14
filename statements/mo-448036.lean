import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Can global fields be defined as certain topological fields like local fields?

Source: https://mathoverflow.net/questions/448036, the first sentence of the question body:
local fields can be defined as non-discrete, Hausdorff (equivalently non-indiscrete), locally
compact topological fields. The parenthetical claim, that for a topological field being
Hausdorff is equivalent to not carrying the indiscrete topology, is the statement here. It is a
remark beside the question's point; the question has no answer.
Credit: @yhay81

Conventions. A topological field is a field `K` with a topology making it a topological ring
(`IsTopologicalRing K`: addition, negation and multiplication are continuous; continuity of
inversion is not assumed, so the statement covers the source's notion). Hausdorff is
`T2Space K`, indiscrete is Mathlib's `IndiscreteTopology K`.

Not stated here: the question itself (an axiomatic characterization of global fields as
topological fields without absolute values) and the other properties in the quoted definition
of local fields (non-discreteness, local compactness).
-/

namespace OMA.S_mo_448036

/-- A topological field is Hausdorff exactly when its topology is not indiscrete. -/
theorem main :
    ∀ (K : Type) [Field K] [TopologicalSpace K] [IsTopologicalRing K],
      T2Space K ↔ ¬ IndiscreteTopology K := by
  sorry

end OMA.S_mo_448036
