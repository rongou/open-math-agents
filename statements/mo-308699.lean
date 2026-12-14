import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Borel conjugation invariance of the Hessenberg subspace of `gl_n`

Source: https://mathoverflow.net/questions/308699 (question body).

In defining the family of Hessenberg varieties
`g̃_h = {(g, γ) ∈ GL_n / B × gl_n | g⁻¹ γ g ∈ h}` where `B ⊂ GL_n` is the Borel subgroup
of upper-triangular invertible matrices and `h ⊂ gl_n` is the Hessenberg subspace
(upper-triangular matrices plus the first subdiagonal), well-definedness on cosets `GL_n / B`
relies on `h` being invariant under conjugation by `B`.

Here we formalize this invariance over any commutative ring `k` and any `n : ℕ`:
1. If `g : Matrix.GeneralLinearGroup (Fin n) k` is upper triangular (`j < i → (g : Matrix _ _ k) i j = 0`),
   then its inverse `g⁻¹` is also upper triangular.
2. For any upper-triangular `g : Matrix.GeneralLinearGroup (Fin n) k` and any matrix `X` in the
   Hessenberg subspace `isHessenberg X` (`j.val + 1 < i.val → X i j = 0`), the conjugate
   `(g⁻¹ : Matrix (Fin n) (Fin n) k) * X * (g : Matrix (Fin n) (Fin n) k)` lies in the
   Hessenberg subspace.

Credit: @yhay81

Not stated here: the geometry of Hessenberg varieties, the pushforward sheaf `π_* Q_ℓ`,
or the full-support question for its perverse summands.
-/

namespace OMA.S_mo_308699

/-- Upper-triangular predicate on `n × n` matrices. -/
def isUpperTri {k : Type} [Zero k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j : Fin n, j < i → M i j = 0

/-- Hessenberg subspace predicate: entries strictly below the first subdiagonal vanish. -/
def isHessenberg {k : Type} [Zero k] {n : ℕ} (X : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j : Fin n, j.val + 1 < i.val → X i j = 0

theorem main :
    ∀ (k : Type) [CommRing k] (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) k),
      isUpperTri (g : Matrix (Fin n) (Fin n) k) →
      isUpperTri ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) ∧
      ∀ X : Matrix (Fin n) (Fin n) k,
        isHessenberg X →
        isHessenberg (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) * X *
          (g : Matrix (Fin n) (Fin n) k)) := by
  sorry

end OMA.S_mo_308699
