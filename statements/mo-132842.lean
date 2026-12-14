import Mathlib

/-! # "Spectral decomposition" action on the unitary group
Source: https://mathoverflow.net/questions/132842
-/
namespace OMA.S_mo_132842

/-- In every positive dimension the eigenvector rule fails to determine even
 the spectrum of the first iterate, so it does not define the proposed orbits. -/
theorem main : ∀ (n : ℕ), 0 < n →
    ∃ U V W : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      (V ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        ∀ j, ∃ z : ℂ, U.mulVec (fun i => V i j) = z • (fun i => V i j)) ∧
      (W ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        ∀ j, ∃ z : ℂ, U.mulVec (fun i => W i j) = z • (fun i => W i j)) ∧
      V ≠ W ∧ spectrum ℂ V = {1} ∧ spectrum ℂ W = {-1} ∧
      spectrum ℂ V ≠ spectrum ℂ W := by sorry

end OMA.S_mo_132842
