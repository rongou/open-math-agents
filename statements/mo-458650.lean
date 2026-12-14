import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Natural embedding of general linear Lie algebras gl_k ↪ gl_{k+1}

Source: https://mathoverflow.net/questions/458650 (question body).

The question starts from the natural chain of embeddings of general linear Lie algebras
`gl_1 ⊂ gl_2 ⊂ ... ⊂ gl_n` (by padding a `k × k` matrix with a zero last row and column).
Here `gl_k(R)` is `Matrix (Fin k) (Fin k) R` with the commutator Lie bracket `[A, B] = A * B - B * A`
over a commutative ring `R`, and we show that zero-padding defines an injective `R`-linear map
preserving the Lie bracket.

Credit: @yhay81

Not stated: the Gelfand–Tsetlin subalgebra of `U(gl_n)` and its maximal commutativity or
polynomial generation properties.
-/

namespace OMA.S_mo_458650

/-- Pad a `k × k` matrix with a zero last row and column to obtain a `(k + 1) × (k + 1)` matrix. -/
def padMatrix {R : Type} [Zero R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  fun i j =>
    if hi : i.val < k then
      if hj : j.val < k then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Zero-padding defines an injective `R`-linear Lie algebra homomorphism
`gl_k(R) → gl_{k+1}(R)` preserving the commutator bracket `[A, B] = A * B - B * A`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (k : ℕ),
      ∃ ι : Matrix (Fin k) (Fin k) R →ₗ[R] Matrix (Fin (k + 1)) (Fin (k + 1)) R,
        (∀ A, ι A = padMatrix A) ∧
        (∀ A B, ι (A * B - B * A) = ι A * ι B - ι B * ι A) ∧
        Function.Injective ι := by
  sorry

end OMA.S_mo_458650
