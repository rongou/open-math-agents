import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# How far can one get by counting spaces of solutions this way?

Source: https://mathoverflow.net/questions/453509 (comment on the question: a Fredholm map's
index `dim(ker f) - dim(coker f)` measures the relative dimensions of the two spaces).
Credit: @yhay81

For any field `k`, finite-dimensional `k`-vector spaces `V` and `W`, and any `k`-linear map
`f : V →ₗ[k] W`, we state the finite-dimensional Fredholm index identity:
`(Module.finrank k (LinearMap.ker f) : ℤ) - (Module.finrank k (W ⧸ LinearMap.range f) : ℤ) = (Module.finrank k V : ℤ) - (Module.finrank k W : ℤ)`.

Not stated here: infinite-dimensional Fredholm operators on Banach/Hilbert spaces or heuristic
function-counting for moduli spaces of PDE solutions.
-/

namespace OMA.S_mo_453509

theorem main :
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
      [AddCommGroup W] [Module k W] [Module.Finite k W] (f : V →ₗ[k] W),
      (Module.finrank k (LinearMap.ker f) : ℤ) -
        (Module.finrank k (W ⧸ LinearMap.range f) : ℤ) =
      (Module.finrank k V : ℤ) - (Module.finrank k W : ℤ) := by
  sorry

end OMA.S_mo_453509
