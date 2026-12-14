import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic

/-!
# Orthogonal-group decomposition of symmetric matrices into scalar and traceless subspaces

Source: https://mathoverflow.net/questions/339154 (question body).

In asking how Schur modules `S_λ V` decompose as `O(n)`-representations for `V = ℝⁿ`, the
question gives the motivating example that `Sym² V` is not irreducible as an `O(n)`-module: it
decomposes as the direct sum of scalar multiples of the identity matrix and traceless symmetric
matrices.

This formalization defines the `ℝ`-submodules `symMat n` (symmetric `n × n` real matrices),
`scalarMat n` (`ℝ · 1`), and `tracelessSym n` (traceless symmetric `n × n` real matrices), and
states for every `n ≥ 2`:
1. `scalarMat n ⊔ tracelessSym n = symMat n` and `scalarMat n ⊓ tracelessSym n = ⊥`;
2. `scalarMat n ≠ ⊥` and `tracelessSym n ≠ ⊥` (so `Sym²(ℝⁿ)` is reducible as an `O(n)`-module);
3. Both `scalarMat n` and `tracelessSym n` (as well as `symMat n`) are invariant under the
   conjugation action `A ↦ Q * A * Qᵀ` of `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ`.

Credit: @yhay81

Not stated here: the main question on general decomposition rules for arbitrary Schur modules
`S_λ V` over `O(n)`.
-/

namespace OMA.S_mo_339154

/-- The `ℝ`-submodule of symmetric `n × n` real matrices. -/
def symMat (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | A.transpose = A}
  zero_mem' := Matrix.transpose_zero
  add_mem' {a b} ha hb := by
    change (a + b).transpose = a + b
    rw [Matrix.transpose_add, ha, hb]
  smul_mem' c A hA := by
    change (c • A).transpose = c • A
    rw [Matrix.transpose_smul, hA]

/-- The `ℝ`-submodule of scalar multiples of the identity matrix `ℝ · 1`. -/
def scalarMat (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Submodule.span ℝ {(1 : Matrix (Fin n) (Fin n) ℝ)}

/-- The `ℝ`-submodule of traceless symmetric `n × n` real matrices. -/
def tracelessSym (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | A.transpose = A ∧ A.trace = 0}
  zero_mem' := ⟨Matrix.transpose_zero, Matrix.trace_zero _ _⟩
  add_mem' {a b} ha hb := ⟨by
    change (a + b).transpose = a + b
    rw [Matrix.transpose_add, ha.1, hb.1], by
    change (a + b).trace = 0
    rw [Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  smul_mem' c A hA := ⟨by
    change (c • A).transpose = c • A
    rw [Matrix.transpose_smul, hA.1], by
    change (c • A).trace = 0
    rw [Matrix.trace_smul, hA.2, smul_zero]⟩

/-- For every `n ≥ 2`, `symMat n` splits as the direct sum of the two nonzero `O(n)`-invariant
submodules `scalarMat n` and `tracelessSym n`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      scalarMat n ⊔ tracelessSym n = symMat n ∧
      scalarMat n ⊓ tracelessSym n = ⊥ ∧
      scalarMat n ≠ ⊥ ∧
      tracelessSym n ≠ ⊥ ∧
      ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        (∀ A ∈ scalarMat n, Q.1 * A * Q.1.transpose ∈ scalarMat n) ∧
        (∀ A ∈ tracelessSym n, Q.1 * A * Q.1.transpose ∈ tracelessSym n) ∧
        (∀ A ∈ symMat n, Q.1 * A * Q.1.transpose ∈ symMat n) := by
  sorry

end OMA.S_mo_339154
