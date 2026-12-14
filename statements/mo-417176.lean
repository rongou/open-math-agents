import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Subalgebras of `su(N)` and `su(2^n)` (`mo-417176`)

We formalize fundamental structural theorems on the real Lie algebra
`su(N) = {A ∈ M_N(ℂ) : Aᴴ = -A ∧ tr(A) = 0}` and its subalgebras (including the
`n`-qubit Lie algebras `su(2^n)`):
1. **Lie algebra structure, Cartan subalgebra, and `so(N)`**: For every finite index type `ι`,
   `IsSu` is a real Lie subalgebra of `Matrix ι ι ℂ` under the matrix commutator `[A, B] = A*B - B*A`;
   the diagonal purely imaginary traceless matrices `IsCartanSu` form a maximal abelian
   (Cartan) Lie subalgebra of `su(ι)`; and the real skew-symmetric matrices `IsSo` form a
   canonical Lie subalgebra of `su(ι)`.
2. **No 2-dimensional Lie subalgebra of `su(2)`** (1-qubit case `N = 2^1`): For any two
   `ℝ`-linearly independent elements `A, B ∈ su(2)`, their commutator `[A, B]` does not lie
   in the `ℝ`-linear span of `A` and `B`. Consequently, every proper nonzero real Lie
   subalgebra of `su(2)` is 1-dimensional.
3. **Recursive `n`-qubit Kronecker subalgebra embeddings `su(ι) ⊕ su(κ) ↪ su(ι × κ)`**:
   For any nonempty finite index types `ι, κ` (in particular `Fin (2^n)` and `Fin (2^m)`),
   the tensor embeddings `A ↦ A ⊗ I` and `B ↦ I ⊗ B` are injective Lie algebra homomorphisms
   into `su(ι × κ)` with commuting images and trivial intersection on `su`, so their sum
   forms a real Lie subalgebra of `su(ι × κ)`.
-/

namespace OMA.S_mo_417176

/-- The matrix commutator `[A, B] = A * B - B * A`. -/
def matComm {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

/-- Membership in the special unitary Lie algebra `su(ι)`: skew-Hermitian and traceless. -/
def IsSu {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  A.conjTranspose = -A ∧ A.trace = 0

/-- A predicate `S` on `Matrix ι ι ℂ` is a real Lie subalgebra of `su(ι)`. -/
def IsRealLieSubalgebraSu {ι : Type} [Fintype ι] (S : Matrix ι ι ℂ → Prop) : Prop :=
  (∀ A, S A → IsSu A) ∧
  S 0 ∧
  (∀ A B, S A → S B → S (A + B)) ∧
  (∀ (r : ℝ) A, S A → S ((r : ℂ) • A)) ∧
  (∀ A B, S A → S B → S (matComm A B))

/-- The diagonal Cartan subalgebra of `su(ι)`. -/
def IsCartanSu {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  IsSu A ∧ ∀ i j, i ≠ j → A i j = 0

/-- The real skew-symmetric orthogonal subalgebra `so(ι) ⊆ su(ι)`. -/
def IsSo {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  A.transpose = -A ∧ ∀ i j, (A i j).im = 0

/-- Left and right Kronecker embeddings into `Matrix (ι × κ) (ι × κ) ℂ`. -/
def kronLeft {ι κ : Type} [DecidableEq κ] (A : Matrix ι ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.kroneckerMap (· * ·) A (1 : Matrix κ κ ℂ)

def kronRight {ι κ : Type} [DecidableEq ι] (B : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) B

theorem main :
    -- (1) su(ι) is a real Lie algebra, IsCartanSu is a maximal abelian subalgebra, and so(ι) is a subalgebra.
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      IsRealLieSubalgebraSu (IsSu (ι := ι)) ∧
      IsRealLieSubalgebraSu (IsCartanSu (ι := ι)) ∧
      (∀ A B : Matrix ι ι ℂ, IsCartanSu A → IsCartanSu B → matComm A B = 0) ∧
      (∀ B : Matrix ι ι ℂ, IsSu B → (∀ A : Matrix ι ι ℂ, IsCartanSu A → matComm A B = 0) → IsCartanSu B) ∧
      IsRealLieSubalgebraSu (IsSo (ι := ι))) ∧
    -- (2) No 2-dimensional real Lie subalgebra of su(2): if A, B ∈ su(2) are ℝ-linearly independent,
    --     then [A, B] is outside span_ℝ{A, B}.
    (∀ A B : Matrix (Fin 2) (Fin 2) ℂ, IsSu A → IsSu B →
      (∀ r s : ℝ, (r : ℂ) • A + (s : ℂ) • B = 0 → r = 0 ∧ s = 0) →
      ∀ r s : ℝ, matComm A B ≠ (r : ℂ) • A + (s : ℂ) • B) ∧
    -- (3) Recursive n-qubit Kronecker subalgebra embedding su(ι) ⊕ su(κ) ↪ su(ι × κ).
    (∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ],
      (∀ A : Matrix ι ι ℂ, IsSu A → IsSu (kronLeft (κ := κ) A)) ∧
      (∀ B : Matrix κ κ ℂ, IsSu B → IsSu (kronRight (ι := ι) B)) ∧
      (∀ A₁ A₂ : Matrix ι ι ℂ, kronLeft (κ := κ) (matComm A₁ A₂) = matComm (kronLeft A₁) (kronLeft A₂)) ∧
      (∀ B₁ B₂ : Matrix κ κ ℂ, kronRight (ι := ι) (matComm B₁ B₂) = matComm (kronRight B₁) (kronRight B₂)) ∧
      Function.Injective (kronLeft (ι := ι) (κ := κ)) ∧
      Function.Injective (kronRight (ι := ι) (κ := κ)) ∧
      (∀ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), matComm (kronLeft A) (kronRight B) = 0) ∧
      (∀ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), IsSu A → IsSu B → kronLeft A = kronRight B → A = 0 ∧ B = 0) ∧
      IsRealLieSubalgebraSu (fun M : Matrix (ι × κ) (ι × κ) ℂ =>
        ∃ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), IsSu A ∧ IsSu B ∧ M = kronLeft A + kronRight B)) := by
  sorry

end OMA.S_mo_417176
