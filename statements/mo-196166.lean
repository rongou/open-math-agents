import Mathlib.Topology.Constructions

/-!
# Local Criterion for Closedness of the Diagonal on an Open Cover

Source: https://mathoverflow.net/questions/196166 (comment by the question author).
In discussing decidability of separatedness, the author states: if `X = ⋃ U_i` is an open
cover, then the diagonal `Δ` is closed in `X × X` if and only if `Δ ∩ (U_i × U_j)` is closed
in `U_i × U_j` for all `i, j`.

Conventions: `X` is a `TopologicalSpace`, `{U i}` is an open cover (`∀ i, IsOpen (U i)` and
`⋃ i, U i = Set.univ`), the diagonal is `Set.diagonal X`, and closedness of `Δ ∩ (U_i × U_j)`
in the subspace topology of `U_i ×ˢ U_j` is `IsClosed (((↑) : (U i ×ˢ U j) → X × X) ⁻¹' Set.diagonal X)`.

Credit: @yhay81

Not stated here: decidability of properness or separatedness of finite-type `k`-schemes.
-/

namespace OMA.S_mo_196166

/-- For an open cover `{U i}` of a topological space `X`, the diagonal is closed in `X × X`
if and only if its preimage in each `U i ×ˢ U j` is closed in the subspace topology. -/
theorem main :
    ∀ (X ι : Type*) [TopologicalSpace X] (U : ι → Set X),
      (∀ i, IsOpen (U i)) →
      (⋃ i, U i) = Set.univ →
        (IsClosed (Set.diagonal X) ↔
          ∀ i j : ι, IsClosed (((↑) : (U i ×ˢ U j) → X × X) ⁻¹' Set.diagonal X)) := by
  sorry

end OMA.S_mo_196166
