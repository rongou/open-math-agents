import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Baire.Lemmas

/-!
# Choice and the Baire property in non-separable complete metric spaces

Source: https://mathoverflow.net/questions/244271 (question body: proper linear subspaces of a
Banach space in relation to meagerness and the Baire property).
Credit: @yhay81

For any normed `ℝ`-vector space `B` (`[NormedAddCommGroup B] [NormedSpace ℝ B]`) and any proper
`ℝ`-linear subspace `E : Submodule ℝ B` (`E ≠ ⊤`), we state:
1. `interior (E : Set B) = ∅`.
2. If `IsClosed (E : Set B)`, then `IsNowhereDense (E : Set B)`.

Not stated here: consistency with ZF+DC of the Baire property for all subsets of non-separable
complete metric spaces, or whether the countable-range subspace of `ℓ^∞(A)` is meager.
-/

namespace OMA.S_mo_244271

theorem main :
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (E : Submodule ℝ B),
      E ≠ ⊤ →
      interior (E : Set B) = ∅ ∧
      (IsClosed (E : Set B) → IsNowhereDense (E : Set B)) := by
  sorry

end OMA.S_mo_244271
