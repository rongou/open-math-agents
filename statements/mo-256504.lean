import Mathlib

namespace OMA.S_mo_256504

/-- The diagonal geodesic flow matrix `diag(e^t, e^(-t))` on `ℝ² ≃ ℂ`. -/
noncomputable def flowMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp t, 0; 0, Real.exp (-t)]

/-- A unimodular lattice represented by `M ∈ SL₂(ℝ)` is preserved by `flowMat t`
if `flowMat t * M = M * A` for some integer unimodular matrix `A ∈ SL₂(ℤ)`. -/
def HasClosedOrbitAt (M : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M.det = 1 ∧ A.det = 1 ∧ flowMat t * M = M * A.map (Int.cast : ℤ → ℝ)

/-- Characterization of closed orbits of the geodesic flow `f_t = diag(e^t, e^(-t))`
on the space of unimodular lattices in `ℂ ≃ ℝ²`:
1. If a unimodular lattice `M` is fixed by `f_t` (`t > 0`) via `A ∈ SL₂(ℤ)`, then `tr(A) > 2`.
2. Conversely, every hyperbolic `A ∈ SL₂(ℤ)` with `tr(A) > 2` arises as the return map
   of a closed orbit at some `t > 0` for some unimodular lattice `M ∈ SL₂(ℝ)`. -/
theorem main :
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℤ),
      0 < t → HasClosedOrbitAt M t A → 2 < A.trace) ∧
    (∀ (A : Matrix (Fin 2) (Fin 2) ℤ),
      A.det = 1 → 2 < A.trace →
      ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ), 0 < t ∧ HasClosedOrbitAt M t A) := by
  sorry

end OMA.S_mo_256504
