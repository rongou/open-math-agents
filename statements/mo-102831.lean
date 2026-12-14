import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Congruence action of GL_d(R) on symmetric matrices and equivariance of the Gram map

Source: https://mathoverflow.net/questions/102831 (comment on the question).

In a comment reformulating the quotient `GL(d) \\ (M_d)^n // O(d)^n` of the Grassmannian by
`O_d^n`, a commenter notes that `M_d // O(d)` maps to symmetric (Gram) matrices `M ↦ M Mᵀ`, on
which `GL(d)` acts by congruence `g · S = g S gᵀ`. Here we formalize these algebraic properties
over any commutative ring `R` and any dimension `d : ℕ`:
1. Congruence `congAct g S = g.val * S * g.valᵀ` preserves symmetry (`S.IsSymm → (congAct g S).IsSymm`),
   satisfies the left group action axioms (`congAct 1 S = S` and `congAct (g₁ * g₂) S = congAct g₁ (congAct g₂ S)`),
   and scales determinants by `(det g)²`.
2. The Gram map `M ↦ M * Mᵀ` lands in symmetric matrices, is `GL_d(R)`-equivariant with respect
   to left multiplication and congruence (`(g.val * M) * (g.val * M)ᵀ = congAct g (M * Mᵀ)`), and
   is right-invariant under orthogonal matrices (`U * Uᵀ = 1 → (M * U) * (M * U)ᵀ = M * Mᵀ`).

Credit: @yhay81

Not stated here: GIT quotients `G // H`, Grassmannian `G(d, nd)`, and generators of the invariant
ring for the diagonal congruence action on `n` symmetric matrices.
-/

namespace OMA.S_mo_102831

open Matrix

/-- The congruence action of `GL_d(R)` on `d × d` matrices: `g · S = g S gᵀ`. -/
def congAct {R : Type*} [CommRing R] {d : ℕ}
    (g : GeneralLinearGroup (Fin d) R) (S : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin d) (Fin d) R :=
  g.val * S * g.valᵀ

/-- Congruence `g · S = g S gᵀ` is a symmetry-preserving group action of `GL_d(R)` scaling
determinants by `(det g)²`, and the Gram map `M ↦ M Mᵀ` is symmetric, `GL_d(R)`-equivariant,
and right `O_d(R)`-invariant. -/
theorem main :
    ∀ {R : Type*} [CommRing R] (d : ℕ)
      (g g₁ g₂ : GeneralLinearGroup (Fin d) R)
      (S M U : Matrix (Fin d) (Fin d) R),
      (S.IsSymm → (congAct g S).IsSymm) ∧
      congAct (1 : GeneralLinearGroup (Fin d) R) S = S ∧
      congAct (g₁ * g₂) S = congAct g₁ (congAct g₂ S) ∧
      (congAct g S).det = g.val.det ^ 2 * S.det ∧
      (M * Mᵀ).IsSymm ∧
      (g.val * M) * (g.val * M)ᵀ = congAct g (M * Mᵀ) ∧
      (U * Uᵀ = 1 → (M * U) * (M * U)ᵀ = M * Mᵀ) := by
  sorry

end OMA.S_mo_102831
