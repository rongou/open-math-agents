import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Defs

namespace OMA.S_mo_218485

/--
MathOverflow 218485: Is the Jacobian of a curve self-dual?

A complex abelian variety `ℂ^g / Λ` (`Λ ≅ ℤ^{2g}`) is principally polarized when
it admits a unimodular alternating Riemann form `E : Λ × Λ → ℤ`, which induces a
lattice isomorphism `φ_E : Λ ≃ₗ[ℤ] Hom_ℤ(Λ, ℤ)` and hence self-duality `A ≅ A^∨`.
In particular, the Jacobian `J(C)` of any smooth projective curve of genus `g` is
principally polarized by its theta divisor (whose Riemann form in a symplectic basis
is the standard symplectic matrix `J_{2g} = [[0, I_g], [-I_g, 0]]`) and is therefore
self-dual.

This theorem formalizes both parts:
1. (Unimodular characterization of lattice self-duality) For any `n : ℕ` and any
   integral bilinear form matrix `E : Matrix (Fin n) (Fin n) ℤ`, the induced map
   `φ_E : (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)` given by
   `φ_E(x)(y) = dotProduct x (E.mulVec y)` is bijective (giving a `ℤ`-linear
   isomorphism `Λ ≃ₗ[ℤ] Λ^∨`) if and only if `E.det = 1 ∨ E.det = -1`.
2. (Principal polarization & self-duality of Jacobians) For every genus `g : ℕ`,
   the standard symplectic matrix `J = Matrix.fromBlocks (0 : Matrix (Fin g) (Fin g) ℤ) 1 (-1) 0`
   is alternating (`Jᵀ = -J` and `∀ x, dotProduct x (J.mulVec x) = 0`), satisfies
   `J * J = -1` and `J.det = 1`, and induces a canonical `ℤ`-linear isomorphism
   `(Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (Fin g ⊕ Fin g → ℤ)`.

Credit: @yhay81
-/
theorem main :
    (∀ (n : ℕ) (E : Matrix (Fin n) (Fin n) ℤ),
      let phi : (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ) :=
        { toFun := fun x =>
            { toFun := fun y => dotProduct x (E.mulVec y)
              map_add' := fun y₁ y₂ => by
                rw [Matrix.mulVec_add, dotProduct_add]
              map_smul' := fun c y => by
                simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y =>
            add_dotProduct x₁ x₂ (E.mulVec y)
          map_smul' := fun c x => LinearMap.ext fun y => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_dotProduct,
              smul_eq_mul, RingHom.id_apply] }
      Function.Bijective phi ↔ E.det = 1 ∨ E.det = -1) ∧
    (∀ (g : ℕ),
      let J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
        Matrix.fromBlocks 0 1 (-1) 0
      J.transpose = -J ∧
      (∀ x : Fin g ⊕ Fin g → ℤ, dotProduct x (J.mulVec x) = 0) ∧
      J * J = -1 ∧
      J.det = 1 ∧
      Nonempty ((Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (Fin g ⊕ Fin g → ℤ))) := by
  sorry

end OMA.S_mo_218485
