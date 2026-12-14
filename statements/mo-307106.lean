import Mathlib

/-!
# The Jarlskog invariant of a 3 × 3 unitary matrix is well defined

Source: https://mathoverflow.net/questions/307106

For a `3 × 3` unitary matrix `U = (u_ij)` and indices with `i ≠ j` and `k ≠ ℓ`, the question
considers `J_{ij,kℓ} = Im (u_ik * u_jℓ * conj u_iℓ * conj u_jk)` and recalls that it is
antisymmetric under exchanging `i` with `j` or `k` with `ℓ`, symmetric under exchanging the pair
`(i, j)` with `(k, ℓ)`, and, less obviously, unchanged when `i` and `j` are translated mod `3` or
when `k` and `ℓ` are, so that up to sign there is just one such quantity, the Jarlskog invariant.
We state exactly these five properties (addition in `Fin 3` is translation mod `3`).
-/

namespace OMA.S_mo_307106

/-- The quantity `J_{ij,kℓ} = Im (u_ik * u_jℓ * conj u_iℓ * conj u_jk)` of the question. -/
noncomputable def J (U : Matrix (Fin 3) (Fin 3) ℂ) (i j k l : Fin 3) : ℝ :=
  (U i k * U j l * (starRingEnd ℂ) (U i l) * (starRingEnd ℂ) (U j k)).im

theorem main : ∀ U : Matrix (Fin 3) (Fin 3) ℂ, U ∈ Matrix.unitaryGroup (Fin 3) ℂ →
    ∀ i j k l : Fin 3, i ≠ j → k ≠ l →
      J U j i k l = -J U i j k l ∧
      J U i j l k = -J U i j k l ∧
      J U k l i j = J U i j k l ∧
      (∀ t : Fin 3, J U (i + t) (j + t) k l = J U i j k l) ∧
      (∀ t : Fin 3, J U i j (k + t) (l + t) = J U i j k l) := by
  sorry

end OMA.S_mo_307106
