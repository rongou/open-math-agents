import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Positive-semidefinite Hermitian trace pairing for finite-dimensional representations

Source: https://mathoverflow.net/questions/312163 (question body).
Credit: @yhay81

The question states that in the Plancherel decomposition the semi-positive Hermitian form
associated to a representation `π` has the form `(f₁, f₂)_π = tr(π(f₁) π(f₂)*)`.

Here, for a complex algebra `A` and a finite-dimensional algebra representation
`π : A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ`, we define
`tracePairing π f₁ f₂ := Matrix.trace (π f₁ * (π f₂).conjTranspose)`. We state that
`tracePairing π` is `ℂ`-linear in the first argument, conjugate-linear in the second,
Hermitian, and positive-semidefinite (`0 ≤ (tracePairing π f f).re` and
`(tracePairing π f f).im = 0`), and that for `M : Matrix (Fin n) (Fin n) ℂ` we have
`Matrix.trace (M * M.conjTranspose) = 0 ↔ M = 0`.

Not stated here: the Plancherel measure for `p`-adic groups and the factorization through
`Hom_G(C_c^∞(G), π)* ⊗ π`.
-/

namespace OMA.S_mo_312163

/-- The trace pairing `(f₁, f₂)_π = tr(π(f₁) π(f₂)ᴴ)` of a finite-dimensional representation. -/
def tracePairing {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]
    (π : A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (f₁ f₂ : A) : ℂ :=
  Matrix.trace (π f₁ * (π f₂).conjTranspose)

theorem main :
    (∀ (n : ℕ) (A : Type) [Ring A] [Algebra ℂ A]
        (π : A →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      (∀ f₁ f₁' f₂ : A, tracePairing π (f₁ + f₁') f₂ = tracePairing π f₁ f₂ + tracePairing π f₁' f₂) ∧
      (∀ (c : ℂ) (f₁ f₂ : A), tracePairing π (c • f₁) f₂ = c * tracePairing π f₁ f₂) ∧
      (∀ f₁ f₂ f₂' : A, tracePairing π f₁ (f₂ + f₂') = tracePairing π f₁ f₂ + tracePairing π f₁ f₂') ∧
      (∀ (c : ℂ) (f₁ f₂ : A), tracePairing π f₁ (c • f₂) = star c * tracePairing π f₁ f₂) ∧
      (∀ f₁ f₂ : A, tracePairing π f₂ f₁ = star (tracePairing π f₁ f₂)) ∧
      (∀ f : A, 0 ≤ (tracePairing π f f).re ∧ (tracePairing π f f).im = 0)) ∧
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
      Matrix.trace (M * M.conjTranspose) = 0 ↔ M = 0) := by
  sorry

end OMA.S_mo_312163
