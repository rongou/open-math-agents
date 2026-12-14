import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Squared Vandermonde determinant factor in the GUE eigenvalue joint density

Source: https://mathoverflow.net/questions/199109 (question body on the squared Vandermonde
determinant factor appearing in the joint eigenvalue density of an `N × N` GUE matrix).
Credit: @yhay81

For any `N : ℕ` and vector of real eigenvalues `x : Fin N → ℝ`, let
`Δ(x) = Matrix.det (Matrix.vandermonde x)`. We state the three basic properties of the
GUE Vandermonde squared factor `Δ(x)^2`:
1. `Δ(x) = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)`;
2. `0 ≤ Δ(x)^2`, with `0 < Δ(x)^2 ↔ Function.Injective x` (eigenvalue repulsion: the density
   vanishes whenever two eigenvalues coincide);
3. For every permutation `σ : Equiv.Perm (Fin N)`, `Δ(x ∘ σ)^2 = Δ(x)^2` (permutation
   symmetry of the joint eigenvalue density).

Not stated here: a non-computational explanation of why local eigenvalue statistics of
GUE(`N`) and CUE(`N`) both converge to the sine-kernel determinantal point process (the
question's open inquiry).
-/

namespace OMA.S_mo_199109

theorem main :
    ∀ (N : ℕ) (x : Fin N → ℝ),
      Matrix.det (Matrix.vandermonde x) =
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) ∧
      0 ≤ (Matrix.det (Matrix.vandermonde x)) ^ 2 ∧
      (0 < (Matrix.det (Matrix.vandermonde x)) ^ 2 ↔ Function.Injective x) ∧
      (∀ σ : Equiv.Perm (Fin N),
        (Matrix.det (Matrix.vandermonde (x ∘ σ))) ^ 2 =
          (Matrix.det (Matrix.vandermonde x)) ^ 2) := by
  sorry

end OMA.S_mo_199109
