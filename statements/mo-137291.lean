import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Explicit matrix formula for the ring product `K^0(X) ⊗ K^{-1}(X) → K^{-1}(X)`

Source: https://mathoverflow.net/questions/137291
Credit: @yhay81

The question asks for an explicit description of the ring product
`K^0(X) ⊗ K^{-1}(X) → K^{-1}(X)` when elements of `K^{-1}(X)` are represented by
automorphisms `L : X × ℂ^k → X × ℂ^k` (invertible matrices `L ∈ GL_k(C(X))`) and elements
of `K^0(X)` are represented by vector bundles `E` (idempotent projections
`P ∈ M_m(C(X))` with `P^2 = P`).

Over any commutative ring `R` (such as `R = C(X, ℂ)`), the product `[P] · [L]` is
explicitly represented by the block/Kronecker matrix
`M(P, L) = P ⊗_K L + (1 - P) ⊗_K 1` in `M_{m×k}(R)` (acting as `id_E ⊗ L` on `E ⊗ R^k`
and as the identity on `E^⊥ ⊗ R^k`).

We formalize all core K-theoretic properties of `M(P, L)`:
1. **Identity & multiplicativity in `L`:** For any idempotent `P` (`P * P = P`),
   `M(P, 1) = 1` and `M(P, L₁) * M(P, L₂) = M(P, L₁ * L₂)`.
2. **Invertibility (`M(P, L) ∈ GL_{mk}(R)`):** If `L * L_inv = 1` and `L_inv * L = 1`,
   then `M(P, L) * M(P, L_inv) = 1` and `M(P, L_inv) * M(P, L) = 1`.
3. **Additivity in `P` (bilinearity):** For orthogonal idempotents `P₁, P₂`
   (`P₁^2 = P₁`, `P₂^2 = P₂`, `P₁ * P₂ = 0`, `P₂ * P₁ = 0`),
   `M(P₁ + P₂, L) = M(P₁, L) * M(P₂, L)`, and `M(0, L) = 1`.
4. **Similarity invariance:** If `U * U_inv = 1` and `V * V_inv = 1`, then
   `M(U * P * U_inv, V * L * V_inv) = (U ⊗_K V) * M(P, L) * (U_inv ⊗_K V_inv)`,
   so the class of `M(P, L)` depends only on the isomorphism classes of `P` and `L`.
-/

namespace OMA.S_mo_137291

open scoped Kronecker

/-- The explicit K-theory product matrix `M(P, L) = P ⊗_K L + (1 - P) ⊗_K 1` representing
`[P] · [L] ∈ K^{-1}(X)` for an idempotent `P` and invertible matrix `L`. -/
def kTheoryProd {R : Type*} [CommRing R] {m k : ℕ}
    (P : Matrix (Fin m) (Fin m) R) (L : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin m × Fin k) (Fin m × Fin k) R :=
  P ⊗ₖ L + (1 - P) ⊗ₖ (1 : Matrix (Fin k) (Fin k) R)

theorem main :
    ∀ (R : Type) [CommRing R] (m k : ℕ),
      (∀ (P : Matrix (Fin m) (Fin m) R) (L₁ L₂ : Matrix (Fin k) (Fin k) R),
        P * P = P →
        kTheoryProd P (1 : Matrix (Fin k) (Fin k) R) = 1 ∧
        kTheoryProd P L₁ * kTheoryProd P L₂ = kTheoryProd P (L₁ * L₂)) ∧
      (∀ (P : Matrix (Fin m) (Fin m) R) (L L_inv : Matrix (Fin k) (Fin k) R),
        P * P = P → L * L_inv = 1 → L_inv * L = 1 →
        kTheoryProd P L * kTheoryProd P L_inv = 1 ∧
        kTheoryProd P L_inv * kTheoryProd P L = 1) ∧
      (∀ (P₁ P₂ : Matrix (Fin m) (Fin m) R) (L : Matrix (Fin k) (Fin k) R),
        P₁ * P₁ = P₁ → P₂ * P₂ = P₂ → P₁ * P₂ = 0 → P₂ * P₁ = 0 →
        kTheoryProd (0 : Matrix (Fin m) (Fin m) R) L = 1 ∧
        kTheoryProd (P₁ + P₂) L = kTheoryProd P₁ L * kTheoryProd P₂ L) ∧
      (∀ (P U U_inv : Matrix (Fin m) (Fin m) R) (L V V_inv : Matrix (Fin k) (Fin k) R),
        U * U_inv = 1 → V * V_inv = 1 →
        kTheoryProd (U * P * U_inv) (V * L * V_inv) =
          (U ⊗ₖ V) * kTheoryProd P L * (U_inv ⊗ₖ V_inv)) := by
  sorry

end OMA.S_mo_137291
