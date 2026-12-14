import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Finiteness

/-!
# The infinite-dimensional torus `(S¹)^ℕ` and non-finite generation of `ℤ^ℕ`

Source: https://mathoverflow.net/questions/323430 (eleventh comment on the question noting
that `(S¹)^ℕ` is a compact Hausdorff space by Tychonoff's theorem whose fundamental group
`ℤ^ℕ` is not finitely generated, showing that not every compact Hausdorff space is weakly
homotopy equivalent to a finite CW complex).
Credit: @yhay81

We model `(S¹)^ℕ` as `ℕ → Circle` with the product topology and `π₁((S¹)^ℕ) ≅ ℤ^ℕ` as the
additive group `ℕ → ℤ`. We state that:
1. `ℕ → Circle` is compact (`CompactSpace`), Hausdorff (`T2Space`), and path-connected
   (`PathConnectedSpace`);
2. The additive group `ℕ → ℤ` is not finitely generated (`¬ AddGroup.FG (ℕ → ℤ)`).

Not stated here: the isomorphism `π₁((S¹)^ℕ) ≅ ℤ^ℕ` in algebraic topology, and the main
question comparing real topological K-theory `KO^i(X)` of finite CW complexes with finitely
generated algebraic K-theory groups `K^i_alg(R)`.
-/

namespace OMA.S_mo_323430

theorem main :
    CompactSpace (ℕ → Circle) ∧
    T2Space (ℕ → Circle) ∧
    PathConnectedSpace (ℕ → Circle) ∧
    ¬ AddGroup.FG (ℕ → ℤ) := by
  sorry

end OMA.S_mo_323430
