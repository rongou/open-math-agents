import Mathlib

/-! Source: https://mathoverflow.net/questions/230455 -/

namespace OMA.S_mo_230455

open Matrix

def UnitaryMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

noncomputable def frobeniusSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖^2

/-- Hoffman–Wielandt perturbation for normal complex matrices.
Write the two normal matrices in unitary spectral form with eigenvalues
λ and ν, counted with multiplicity. Some matching has total squared
eigenvalue error at most the squared Frobenius perturbation. -/
theorem main :
    ∀ (n : ℕ) (U V : Matrix (Fin n) (Fin n) ℂ) (lams ν : Fin n → ℂ),
      UnitaryMatrix U → UnitaryMatrix V →
      ∃ π : Equiv.Perm (Fin n),
        (∑ i, ‖lams i - ν (π i)‖^2) ≤
          frobeniusSq (U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ) := by sorry

end OMA.S_mo_230455
