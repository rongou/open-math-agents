import Mathlib

/-!
# Growth of norm of curvature under direct sum or existence of universal connection

Source: https://mathoverflow.net/questions/225490
Credit: @marcusbuffett

For the direct sum of copies of one unitary connection, each curvature
operator is a block diagonal matrix with identical blocks. The theorem
gives the pointwise curvature estimate in orthonormal coordinates,
using the Euclidean operator norm. Taking the supremum over unit
bivectors and the infimum over connections gives K(E^n) ≤ K(E) for
every positive n, ruling out linear growth regardless of the Chern
numbers of E.
-/

open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_225490

noncomputable def traceFree {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  A - (A.trace / Fintype.card ι) • 1

theorem main :
    ∀ (r n : ℕ), 0 < r → 0 < n → ∀ (A : Matrix (Fin r) (Fin r) ℂ),
      ‖traceFree (Matrix.blockDiagonal (fun _ : Fin n => A))‖ ≤ ‖traceFree A‖ := by
  sorry

end OMA.S_mo_225490
