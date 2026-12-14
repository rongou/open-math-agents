import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Plücker relations and GL₂-equivariance for 2 × n Grassmannian minors

Source: https://mathoverflow.net/questions/492773 (question body).

In discussing integral points on Grassmannians `Gr(2, 4)` (1 Plücker relation) and `Gr(2, 5)`
(5 Plücker relations), the question uses the Plücker embedding of `Gr(2, n)` via the `2 × 2`
minors `p_{i,j}(A) = A_{0,i} A_{1,j} - A_{0,j} A_{1,i}` of a `2 × n` matrix `A`.
We formalize that over any commutative ring `R`, the `2 × 2` minors of any `2 × n` matrix `A`
are skew-symmetric (`p i j = -p j i`), scale by `det g` under left multiplication by any
`2 × 2` matrix `g` (`minor2 (g * A) i j = g.det * minor2 A i j`), and satisfy all four-index
Plücker relations `p i j * p k l - p i k * p j l + p i l * p j k = 0` (in particular the
Plücker relation for `Gr(2, 4)` and all 5 Plücker relations for `Gr(2, 5)`).

Credit: @yhay81

Not stated: counting primitive rank-`k` sublattices of `ℤⁿ` of determinant `≤ H` via Siegel
modular forms.
-/

namespace OMA.S_mo_492773

/-- The `(i, j)`-th `2 × 2` minor of a `2 × n` matrix `A`. -/
def minor2 {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin 2) (Fin n) R) (i j : Fin n) : R :=
  A 0 i * A 1 j - A 0 j * A 1 i

/-- For any commutative ring `R`, `n : ℕ`, and `2 × n` matrix `A`, the `2 × 2` minors are
skew-symmetric, transform by `g.det` under left multiplication `g * A`, and satisfy all
four-index Plücker relations. -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ) (A : Matrix (Fin 2) (Fin n) R),
      (∀ i j : Fin n, minor2 A i j = -minor2 A j i) ∧
      (∀ (g : Matrix (Fin 2) (Fin 2) R) (i j : Fin n),
        minor2 (g * A) i j = g.det * minor2 A i j) ∧
      (∀ i j k l : Fin n,
        minor2 A i j * minor2 A k l - minor2 A i k * minor2 A j l +
          minor2 A i l * minor2 A j k = 0) := by
  sorry

end OMA.S_mo_492773
