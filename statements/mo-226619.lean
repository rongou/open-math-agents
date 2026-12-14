import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Positive semidefiniteness and kernel of the affine type A_n Cartan matrix

Source: https://mathoverflow.net/questions/226619 (comment on the question:
"the Cartan matrix has to be positive semidefinit with kernel dimension 1").

For `n ≥ 2`, the affine type `A_n` Cartan matrix is the `(n + 1) × (n + 1)`
symmetric matrix indexed by `ZMod (n + 1)` with `2` on the diagonal, `-1` on
the two cyclic off-diagonals `j = i ± 1`, and `0` elsewhere (equivalently, the
graph Laplacian of the cycle `C_{n+1}`). We match this to `Matrix (ZMod (n + 1))
(ZMod (n + 1)) ℝ`, `Matrix.IsSymm`, `dotProduct`, `Matrix.mulVec`,
`LinearMap.ker (Matrix.toLin' A)`, and `Module.finrank ℝ`.

Credit: @yhay81

Not stated: the full classification of Coxeter presentations arising from
affine reflection groups, or the other affine Kac-Moody Cartan matrices.
-/

open scoped Matrix

namespace OMA.S_mo_226619

/-- The affine type `A_n` Cartan matrix on `ZMod (n + 1)`. -/
def affineCartanA (n : ℕ) : Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℝ :=
  fun i j => if i = j then 2 else if j = i + 1 ∨ j = i - 1 then -1 else 0

/-- For `n ≥ 2`, the affine type `A_n` Cartan matrix is symmetric, positive
semidefinite, and its kernel is 1-dimensional, spanned by the all-ones vector. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (affineCartanA n).IsSymm ∧
      (∀ v : ZMod (n + 1) → ℝ, 0 ≤ dotProduct v (affineCartanA n *ᵥ v)) ∧
      LinearMap.ker (Matrix.toLin' (affineCartanA n)) =
        Submodule.span ℝ ({fun _ => (1 : ℝ)} : Set (ZMod (n + 1) → ℝ)) ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (affineCartanA n))) = 1 := by
  sorry

end OMA.S_mo_226619
