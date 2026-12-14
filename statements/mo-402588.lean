import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Set.Finite.Basic

/-!
# A locally constant map on a compact product takes finitely many values

Source: https://mathoverflow.net/questions/402588 (second comment on the question).

The comment observes that for a compact topological space `G` (such as a profinite Galois group),
any locally constant function `a : G × G → A` (such as a continuous 2-cocycle into a discrete
Galois module) takes only finitely many values.
Here `G` is a `CompactSpace`, `IsLocallyConstant a` expresses local constancy on `G × G` with
the product topology, and finiteness of the values is `(Set.range a).Finite`.

Credit: @yhay81

Not stated: the inflation to a finite Galois extension and the explicit crossed-product
construction of the corresponding central simple algebra in `Br(ℚ)`.
-/

namespace OMA.S_mo_402588

/-- A locally constant function on the square `G × G` of a compact topological space `G`
has finite range. -/
theorem main :
    ∀ {G A : Type*} [TopologicalSpace G] [CompactSpace G] (a : G × G → A),
      IsLocallyConstant a → (Set.range a).Finite := by
  sorry

end OMA.S_mo_402588
