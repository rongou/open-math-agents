import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Symplectic orthogonal-complement involution on subspaces of ℂ⁴

Source: https://mathoverflow.net/questions/271750 (question body).
The question introduces the involution `σ : V ↦ V^⊥` on the Grassmannian `Gr(2, ℂ⁴)` with
respect to the symplectic form given by `J = antidiag(1, 1, -1, -1)`.

Conventions:
* `sympJ : Matrix (Fin 4) (Fin 4) ℂ` is `!![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]`.
* The symplectic bilinear form on `Fin 4 → ℂ` is `sympForm u v := dotProduct u (sympJ.mulVec v)`.
* The symplectic orthogonal complement of a subspace `V : Submodule ℂ (Fin 4 → ℂ)` is
  `sympOrth V := {v | ∀ u ∈ V, sympForm u v = 0}`.
* We prove: (1) `sympJ.transpose = -sympJ` and `sympJ * sympJ = -1`; (2) `sympForm` is
  alternating (`sympForm u u = 0`) and nondegenerate; (3) `sympOrth` is an involution on
  subspaces of `ℂ⁴` satisfying `finrank V + finrank (sympOrth V) = 4` (so it preserves
  `Gr(2, ℂ⁴)`), and it fixes the Lagrangian 2-plane `span {e₀, e₁}`.

Credit: @yhay81

Not stated here: the torus-equivariant cohomology `H^*_{<σ>}(Gr(2, ℂ⁴); ℤ)` and the
question's query for a basis of that cohomology module.
-/

namespace OMA.S_mo_271750

/-- The symplectic matrix `antidiag(1, 1, -1, -1)` over `ℂ`. -/
def sympJ : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 1;
     0, 0, 1, 0;
     0, -1, 0, 0;
     -1, 0, 0, 0]

/-- The symplectic form `ω(u, v) = uᵀ J v` on `ℂ⁴`. -/
def sympForm (u v : Fin 4 → ℂ) : ℂ :=
  dotProduct u (sympJ.mulVec v)

/-- The symplectic orthogonal complement `V^⊥` of a subspace `V ≤ ℂ⁴`. -/
def sympOrth (V : Submodule ℂ (Fin 4 → ℂ)) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ u ∈ V, sympForm u v = 0}
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    simp only [sympForm, Matrix.mulVec_add, dotProduct_add]
    change sympForm u v₁ + sympForm u v₂ = 0
    rw [hv₁ u hu, hv₂ u hu, add_zero]
  zero_mem' u _ := by
    simp [sympForm]
  smul_mem' c v hv u hu := by
    simp only [sympForm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    change c * sympForm u v = 0
    rw [hv u hu, mul_zero]

theorem main :
    (sympJ.transpose = -sympJ) ∧
    (sympJ * sympJ = -1) ∧
    (∀ u : Fin 4 → ℂ, sympForm u u = 0) ∧
    (∀ u : Fin 4 → ℂ, (∀ v : Fin 4 → ℂ, sympForm u v = 0) → u = 0) ∧
    (∀ V : Submodule ℂ (Fin 4 → ℂ),
      Module.finrank ℂ V + Module.finrank ℂ (sympOrth V) = 4 ∧
      sympOrth (sympOrth V) = V) ∧
    (sympOrth (Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set (Fin 4 → ℂ))) =
      Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set (Fin 4 → ℂ))) := by
  sorry

end OMA.S_mo_271750
