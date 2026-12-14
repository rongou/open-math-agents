import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Quadratic Koszul Duality Between Polynomial and Exterior Algebras

Source: https://mathoverflow.net/questions/478267

The question states that the Koszul dual of the polynomial algebra
`A = k[x_1, ..., x_n]` is the exterior algebra `A^! = Λ(x_1, ..., x_n)`.
For a quadratic algebra `T(V) / ⟨R⟩` on `V = k^n`, its Koszul dual is
`T(V^*) / ⟨R^⊥⟩`, where `R ⊆ V ⊗ V ≅ M_n(k)` and `R^⊥` is the orthogonal
complement with respect to the canonical Frobenius pairing
`⟨A, B⟩ = ∑ i, ∑ j, A i j * B i j`.

The quadratic relations of `k[x_1, ..., x_n]` are the skew-symmetric matrices
`I_Sym = {A : M_n(k) | Aᵀ = -A}` (spanned by `e_i ⊗ e_j - e_j ⊗ e_i`), while
the quadratic relations of `Λ(x_1, ..., x_n)` are the symmetric matrices
`I_Ext = {B : M_n(k) | Bᵀ = B}` (spanned by `e_i ⊗ e_j + e_j ⊗ e_i`).
Over any field `k` with `char(k) ≠ 2`, we prove:
1. `I_Ext` is the exact orthogonal complement of `I_Sym` under `⟨·, ·⟩`;
2. `I_Sym` is the exact orthogonal complement of `I_Ext` under `⟨·, ·⟩`;
3. Every `M ∈ M_n(k)` decomposes uniquely as `M = A + B` with `A ∈ I_Sym` and `B ∈ I_Ext`.

Credit: @yhay81
-/

namespace OMA.S_mo_478267

/-- The canonical bilinear pairing on `M_n(K) ≅ K^n ⊗ K^n`. -/
def frobPairing {K : Type} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) : K :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Skew-symmetric matrices: quadratic relations of the polynomial algebra `Sym(K^n)`. -/
def isSkewSymm {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  A.transpose = -A

/-- Symmetric matrices: quadratic relations of the exterior algebra `Λ(K^n)`. -/
def isSymm {K : Type} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K) : Prop :=
  B.transpose = B

theorem main :
    ∀ (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ),
      (∀ B : Matrix (Fin n) (Fin n) K,
        isSymm B ↔ ∀ A : Matrix (Fin n) (Fin n) K, isSkewSymm A → frobPairing A B = 0) ∧
      (∀ A : Matrix (Fin n) (Fin n) K,
        isSkewSymm A ↔ ∀ B : Matrix (Fin n) (Fin n) K, isSymm B → frobPairing A B = 0) ∧
      (∀ M : Matrix (Fin n) (Fin n) K,
        ∃! p : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K,
          isSkewSymm p.1 ∧ isSymm p.2 ∧ p.1 + p.2 = M) := by
  sorry

end OMA.S_mo_478267
