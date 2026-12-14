import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Transitive action of SO(n) on the unit sphere S^{n-1}
Source: https://mathoverflow.net/questions/404634 (question body)

For every `n ≥ 2`, the special orthogonal group
`SO(n) = {Q : Matrix (Fin n) (Fin n) ℝ | Q.transpose * Q = 1 ∧ Q.det = 1}`
preserves the Euclidean unit sphere `S^{n-1} = {v : Fin n → ℝ | ∑ i, (v i) ^ 2 = 1}`
and acts transitively on it: for every unit vector `v : Fin n → ℝ`, there exists
`Q ∈ SO(n)` mapping the first standard basis vector `Pi.single ⟨0, _⟩ 1` to `v`.

Credit: @yhay81

This formalizes the transitive action of `SO(n)` on `S^{n-1}` underlying the
identification `SO(n)/SO(n-1) ≃ S^{n-1}` cited as motivation in the question body; it
does not address the question's main problem on the homogeneous spaces `E₈/E₇` and
`E₇/E₆`.
-/

namespace OMA.S_mo_404634

theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n),
      (∀ (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
        Q.transpose * Q = 1 →
        ∑ i : Fin n, (Q.mulVec v i) ^ 2 = ∑ i : Fin n, (v i) ^ 2) ∧
      (∀ v : Fin n → ℝ,
        ∑ i : Fin n, (v i) ^ 2 = 1 →
        ∃ Q : Matrix (Fin n) (Fin n) ℝ,
          Q.transpose * Q = 1 ∧ Q.det = 1 ∧
          Q.mulVec (Pi.single ⟨0, by omega⟩ 1) = v) := by
  sorry

end OMA.S_mo_404634
