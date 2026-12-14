import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.S_mo_361507

/-- A square integer matrix is a generalized Cartan matrix in the sense of Kac. -/
def IsGeneralizedCartanMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, A i i = 2) ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧ (∀ i j, A i j = 0 ↔ A j i = 0)

/-- A generalized Cartan matrix is indecomposable if its Dynkin graph is connected. -/
def IsIndecomposable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ S : Fin n → Prop, (∃ i, S i) → (∃ j, ¬ S j) → ∃ i j, S i ∧ ¬ S j ∧ A i j ≠ 0

/-- A positive integer vector `d` symmetrizes `A` if `diag(d) * A` is symmetric. -/
def IsSymmetrizer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) : Prop :=
  (∀ i, 0 < d i) ∧ (∀ i j, d i * A i j = d j * A j i)

/-- The symmetrized Cartan quadratic form `x ↦ xᵀ (diag(d) * A) x`. -/
def cartanForm {n : ℕ} (d : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, d i * A i j * x i * x j

/-- Finite type (finite-dimensional simple Lie algebra): positive-definite Cartan form. -/
def IsFiniteType {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) : Prop :=
  IsSymmetrizer A d ∧ ∀ x : Fin n → ℤ, (∃ i, x i ≠ 0) → 0 < cartanForm d A x

/-- Affine type (affine Kac-Moody algebra): positive-semidefinite form with positive nullvector. -/
def IsAffineType {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) : Prop :=
  IsSymmetrizer A d ∧
    (∀ x : Fin n → ℤ, 0 ≤ cartanForm d A x) ∧
    (∃ u : Fin n → ℤ, (∀ i, 0 < u i) ∧ ∀ i, ∑ j, A i j * u j = 0)

/-- Indefinite type (indefinite Kac-Moody algebra): Cartan form attains negative values. -/
def IsIndefiniteType {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) : Prop :=
  IsSymmetrizer A d ∧ ∃ x : Fin n → ℤ, cartanForm d A x < 0

/-- The `F_n` generalized Cartan matrix (`n ≥ 4`), extending `F_4` by a simply-laced tail. -/
def cartanF (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if i.val = j.val then 2
  else if i.val + 1 = j.val then -1
  else if j.val + 1 = i.val then
    if i.val + 2 = n then -2 else -1
  else 0

/-- Canonical positive integer symmetrizer for `cartanF n`. -/
def symF (n : ℕ) : Fin n → ℤ := fun i =>
  if i.val + 2 < n then 2 else 1

/-- The `G_n` generalized Cartan matrix (`n ≥ 2`), extending `G_2` by a simply-laced tail. -/
def cartanG (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if i.val = j.val then 2
  else if i.val + 1 = j.val then -1
  else if j.val + 1 = i.val then
    if i.val + 1 = n then -3 else -1
  else 0

/-- Canonical positive integer symmetrizer for `cartanG n`. -/
def symG (n : ℕ) : Fin n → ℤ := fun i =>
  if i.val + 1 < n then 3 else 1

/--
Existence and Kac-Moody trichotomy of the `F_n` (`n ≥ 4`) and `G_n` (`n ≥ 2`) families,
together with the strict isolation of `F_4` and `G_2` among finite-dimensional simple
Lie algebras:
1. Each `cartanF n` (`n ≥ 4`) is an indecomposable symmetrizable generalized Cartan matrix
   with determinant `5 - n`, finite iff `n = 4`, affine iff `n = 5`, and indefinite iff `n ≥ 6`.
2. Each `cartanG n` (`n ≥ 2`) is an indecomposable symmetrizable generalized Cartan matrix
   with determinant `3 - n`, finite iff `n = 2`, affine iff `n = 3`, and indefinite iff `n ≥ 4`.
3. No finite-type indecomposable symmetrizable generalized Cartan matrix of rank `≥ 5`
   contains `F_4` as a principal submatrix.
4. No finite-type indecomposable symmetrizable generalized Cartan matrix of rank `≥ 3`
   contains `G_2` as a principal submatrix.
-/
theorem main :
    (∀ n : ℕ, 4 ≤ n →
      IsGeneralizedCartanMatrix (cartanF n) ∧
      IsIndecomposable (cartanF n) ∧
      (cartanF n).det = 5 - (n : ℤ) ∧
      (IsFiniteType (cartanF n) (symF n) ↔ n = 4) ∧
      (IsAffineType (cartanF n) (symF n) ↔ n = 5) ∧
      (IsIndefiniteType (cartanF n) (symF n) ↔ 6 ≤ n)) ∧
    (∀ n : ℕ, 2 ≤ n →
      IsGeneralizedCartanMatrix (cartanG n) ∧
      IsIndecomposable (cartanG n) ∧
      (cartanG n).det = 3 - (n : ℤ) ∧
      (IsFiniteType (cartanG n) (symG n) ↔ n = 2) ∧
      (IsAffineType (cartanG n) (symG n) ↔ n = 3) ∧
      (IsIndefiniteType (cartanG n) (symG n) ↔ 4 ≤ n)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (e : Fin 4 → Fin n),
      5 ≤ n →
      IsGeneralizedCartanMatrix A →
      IsIndecomposable A →
      Function.Injective e →
      (∀ a b : Fin 4, A (e a) (e b) = cartanF 4 a b) →
      ¬ IsFiniteType A d) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (e : Fin 2 → Fin n),
      3 ≤ n →
      IsGeneralizedCartanMatrix A →
      IsIndecomposable A →
      Function.Injective e →
      (∀ a b : Fin 2, A (e a) (e b) = cartanG 2 a b) →
      ¬ IsFiniteType A d) := by
  sorry

end OMA.S_mo_361507
