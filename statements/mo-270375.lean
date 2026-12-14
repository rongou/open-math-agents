import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Anti-unitary decomposition and Kramers even-dimension theorem

Source: https://mathoverflow.net/questions/270375 (question body remark that an anti-unitary
operator `g` decomposes as a unitary matrix composed with complex conjugation, and second
comment on Kramers doublets when an anti-unitary operator satisfies `g^2 = -1`).
Credit: @yhay81

On `ℂ^n = Fin n → ℂ` with the standard Hermitian inner product
`hermInner u v = ∑ i, star (u i) * v i`, an operator `g : (Fin n → ℂ) → (Fin n → ℂ)` is
anti-unitary if it is additive, conjugate-linear (`g (c • v) = star c • g v`), and satisfies
`hermInner (g u) (g v) = hermInner v u`. We state that:
1. There exists a unique unitary matrix `U : Matrix (Fin n) (Fin n) ℂ` (`Uᴴ * U = 1` and
   `U * Uᴴ = 1`) such that `∀ v, g v = U *ᵥ (star v)`;
2. If in addition `∀ v, g (g v) = -v` (Kramers involution), then:
   * `∀ v, hermInner v (g v) = 0` (Kramers orthogonality),
   * `Uᵀ = -U` (skew-symmetry of `U`), and
   * `Even n` (Kramers degeneracy forces even dimension).

Not stated here: the cohomology groups `H²(SO(N), U(1))` and `H²(SO(N) × Z₂^T, U(1))`
classifying projective representations of `SO(N)` and `SO(N) × Z₂^T` (the question's open
inquiry).
-/

namespace OMA.S_mo_270375

open Matrix

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ i, conj(u i) * v i` on `ℂ^n`. -/
def hermInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, star (u i) * v i

theorem main :
    ∀ (n : ℕ) (g : (Fin n → ℂ) → (Fin n → ℂ)),
      (∀ u v, g (u + v) = g u + g v) →
      (∀ (c : ℂ) v, g (c • v) = star c • g v) →
      (∀ u v, hermInner (g u) (g v) = hermInner v u) →
      (∃! U : Matrix (Fin n) (Fin n) ℂ,
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ v, g v = U *ᵥ (star v)) ∧
      ((∀ v, g (g v) = -v) →
        (∀ v, hermInner v (g v) = 0) ∧
        (∀ U : Matrix (Fin n) (Fin n) ℂ, (∀ v, g v = U *ᵥ (star v)) → Uᵀ = -U) ∧
        Even n) := by
  sorry

end OMA.S_mo_270375
