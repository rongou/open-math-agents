import Mathlib

namespace OMA.S_mo_256274

open Matrix

/-- The Atiyah difference-bundle tensor product block matrix for two trivial-bundle
morphisms `A : Matrix (Fin m) (Fin m) ℂ` and `B : Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def atiyahTensor {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n ⊕ Fin m × Fin n) (Fin m × Fin n ⊕ Fin m × Fin n) ℂ :=
  Matrix.fromBlocks
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) B)
    (Matrix.kroneckerMap (· * ·) A.conjTranspose (1 : Matrix (Fin n) (Fin n) ℂ))
    (Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin n) (Fin n) ℂ))
    (-Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) B.conjTranspose)

/-- Bare-hands Atiyah tensor product formula for trivial difference bundles:
its Gram matrix `Cᴴ * C` is block-diagonal with blocks
`I ⊗ (Bᴴ * B) + (Aᴴ * A) ⊗ I` and `(A * Aᴴ) ⊗ I + I ⊗ (B * Bᴴ)`,
and if either `A` or `B` is invertible, then `atiyahTensor A B` is invertible. -/
theorem main :
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ),
      (atiyahTensor A B).conjTranspose * atiyahTensor A B =
        Matrix.fromBlocks
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) (B.conjTranspose * B) +
            Matrix.kroneckerMap (· * ·) (A.conjTranspose * A) (1 : Matrix (Fin n) (Fin n) ℂ))
          0
          0
          (Matrix.kroneckerMap (· * ·) (A * A.conjTranspose) (1 : Matrix (Fin n) (Fin n) ℂ) +
            Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) (B * B.conjTranspose)) ∧
      ((IsUnit A ∨ IsUnit B) → IsUnit (atiyahTensor A B)) := by
  sorry

end OMA.S_mo_256274
