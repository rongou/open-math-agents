import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic

/-!
# Group cohomology of "twisted" projective SU(N) with various coefficients

Source: https://mathoverflow.net/questions/319770 (question body: the complex-conjugation
involution `a ↦ a*` on `SU(N)` / `PSU(N)` defining the semidirect product `PSU(N) ⋊ ℤ/2`).
Credit: @yhay81

For any `n : ℕ`, we state:
1. Entrywise complex conjugation `A ↦ A.map (starRingEnd ℂ)` defines an involutive group
   automorphism `φ : MulAut (Matrix.specialUnitaryGroup (Fin n) ℂ)` (`φ (φ A) = A`).
2. For `n = 2`, this automorphism is inner: there exists `J : Matrix.specialUnitaryGroup (Fin 2) ℂ`
   such that for every `A : Matrix.specialUnitaryGroup (Fin 2) ℂ`,
   `((J * A * J⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = (A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)`.

Not stated here: the group cohomology `H^k(PSU(N) ⋊ ℤ/2, A)` for `k = 1, 2, 3, 4`.
-/

namespace OMA.S_mo_319770

theorem main :
    (∀ n : ℕ, ∃ φ : MulAut (Matrix.specialUnitaryGroup (Fin n) ℂ),
      (∀ A, ((φ A : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        (A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ)) ∧
      (∀ A, φ (φ A) = A)) ∧
    (∃ J : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∀ A : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ((J * A * J⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          (A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)) := by
  sorry

end OMA.S_mo_319770
