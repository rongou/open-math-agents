import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index

namespace OMA.S_mo_489009

/-- A matrix `A ∈ SL_N(ℤ)` (with `N = ∑ i, l i`) belongs to the block lower-triangular group
`H_Γ` associated to a directed acyclic transitive graph `E` on `Fin n` (ordered so `E i j → i < j`)
and vertex labels `l : Fin n → ℕ` if:
1. every strict upper block `(j, i)` with `j < i` vanishes,
2. every strict lower block `(j, i)` with `i < j` and `¬ E i j` vanishes, and
3. every diagonal block `(i, i)` lies in `SL_{l i}(ℤ)` (determinant `1`). -/
def IsBlockLowerTriangular {n : ℕ} (E : Fin n → Fin n → Prop) (l : Fin n → ℕ)
    (A : Matrix.SpecialLinearGroup (Σ i : Fin n, Fin (l i)) ℤ) : Prop :=
  (∀ i j : Fin n, j < i → ∀ (a : Fin (l j)) (b : Fin (l i)), A.1 ⟨j, a⟩ ⟨i, b⟩ = 0) ∧
  (∀ i j : Fin n, i < j → ¬ E i j → ∀ (a : Fin (l j)) (b : Fin (l i)), A.1 ⟨j, a⟩ ⟨i, b⟩ = 0) ∧
  (∀ i : Fin n, Matrix.det (fun (a b : Fin (l i)) => A.1 ⟨i, a⟩ ⟨i, b⟩) = 1)

/-- **MathOverflow 489009** (*Algebraic fibring of a certain group of block lower triangular
matrices*):
Let `Γ` be a transitively closed directed acyclic graph on `Fin n` (so `E i j → i < j`) with vertex
labels `l : Fin n → ℕ` satisfying `l i ≥ 2` for all `i` and `l i = 2` for a unique vertex `i`.
Then the block lower-triangular matrices with diagonal blocks in `SL_{l i}(ℤ)` and nonzero lower
blocks allowed only along edges of `Γ` form a subgroup `H_Γ ≤ SL_N(ℤ)` that does **not**
virtually fibre: there is no finite-index subgroup `L ≤ H_Γ` admitting a surjective homomorphism
`φ : L →* Multiplicative ℤ` with finitely generated kernel. -/
theorem main :
    ∀ {n : ℕ} (E : Fin n → Fin n → Prop)
      (_ : ∀ i j, E i j → i < j)
      (_ : ∀ i j k, E i j → E j k → E i k)
      (l : Fin n → ℕ) (_ : ∀ i, 2 ≤ l i) (_ : ∃! i, l i = 2),
      ∃ (H : Subgroup (Matrix.SpecialLinearGroup (Σ i : Fin n, Fin (l i)) ℤ)),
        (∀ A, A ∈ H ↔ IsBlockLowerTriangular E l A) ∧
        ¬ ∃ (L : Subgroup H) (_ : L.FiniteIndex) (φ : L →* Multiplicative ℤ),
            Function.Surjective φ ∧ φ.ker.FG := by
  sorry

end OMA.S_mo_489009
