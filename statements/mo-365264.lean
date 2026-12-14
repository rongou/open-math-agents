import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-!
# Superdiagonal sum is a homomorphism on upper unitriangular matrices

Source: https://mathoverflow.net/questions/365264 (question body: definition of the generic
character $\theta_\psi((u_{i,j})_{1 \le i,j \le n}) = \psi(\sum_{i=1}^{n-1} u_{i,i+1})$ on the
group $U$ of upper-triangular matrices with $1$ on the diagonal).

For a commutative ring `R` and `n : ℕ`, `IsUnitriangular u` states that the `(n + 1) × (n + 1)`
matrix `u : Matrix (Fin (n + 1)) (Fin (n + 1)) R` has `1` on the diagonal and `0` strictly below
the diagonal. `superdiagSum u` is the sum $\sum_{i=0}^{n-1} u_{i, i+1}$ of its superdiagonal
entries. The theorem states that upper unitriangular matrices are closed under matrix
multiplication and that `superdiagSum` is additive on them (so composing with any additive
character $\psi$ yields a multiplicative character $\theta_\psi$ on $U$).

Credit: @yhay81

Not stated here: the main question about compactly induced representations and Whittaker models
for $GL_n(F)$ over a non-archimedean locally compact field.
-/

namespace OMA.S_mo_365264

/-- A square matrix over `R` is upper unitriangular if all diagonal entries are `1` and all
entries strictly below the diagonal are `0`. -/
def IsUnitriangular {R : Type} [CommRing R] {n : ℕ}
    (u : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop :=
  (∀ i, u i i = 1) ∧ (∀ i j, j < i → u i j = 0)

/-- The sum of the superdiagonal entries `u i (i + 1)` of an `(n + 1) × (n + 1)` matrix. -/
def superdiagSum {R : Type} [CommRing R] {n : ℕ}
    (u : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : R :=
  ∑ i : Fin n, u i.castSucc i.succ

/-- Upper unitriangular matrices are closed under multiplication, and the superdiagonal sum is
additive on them. -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ) (u v : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
      IsUnitriangular u → IsUnitriangular v →
      IsUnitriangular (u * v) ∧ superdiagSum (u * v) = superdiagSum u + superdiagSum v := by
  sorry

end OMA.S_mo_365264
