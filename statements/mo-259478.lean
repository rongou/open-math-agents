/-
MathOverflow 259478: Diagonalization of real symmetric matrices with symplectic matrices
https://mathoverflow.net/questions/259478
-/

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Ring.Defs

namespace OMA.S_mo_259478

/-- The standard `2n × 2n` symplectic form `J = [[0, I], [-I, 0]]`. -/
def J (n : ℕ) (K : Type 0) [Ring K] :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- A `2n × 2n` matrix `R` is symplectic if `Rᵀ J R = J`. -/
def IsSymplectic {n : ℕ} {K : Type 0} [Ring K]
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Prop :=
  R.transpose * J n K * R = J n K

/-- A `2n × 2n` matrix `H` is Hamiltonian if `J H + Hᵀ J = 0`. -/
def IsHamiltonian {n : ℕ} {K : Type 0} [Ring K]
    (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Prop :=
  J n K * H + H.transpose * J n K = 0

/-- A `2n × 2n` matrix is block-diagonal if its off-diagonal `n × n` blocks vanish. -/
def IsBlockDiag {n : ℕ} {K : Type 0} [Zero K]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Prop :=
  ∃ (A' D' : Matrix (Fin n) (Fin n) K), M = Matrix.fromBlocks A' 0 0 D'

/-- A `2n × 2n` matrix is symplectically diagonalizable if `Rᵀ M R` is diagonal for some symplectic `R`. -/
def IsSympDiag {n : ℕ} {K : Type 0} [Ring K]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Prop :=
  ∃ (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (a d : Fin n → K),
    IsSymplectic R ∧
    R.transpose * M * R = Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal d)

/-- A `2n × 2n` matrix is symplectically block-diagonalizable if `Rᵀ M R` is block-diagonal for some symplectic `R`. -/
def IsSympBlockDiag {n : ℕ} {K : Type 0} [Ring K]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) : Prop :=
  ∃ (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K),
    IsSymplectic R ∧ IsBlockDiag (R.transpose * M * R)

/-- The `2 × 2` off-diagonal block `[[1, 1], [-1, 1]]` of the indefinite `4 × 4` counterexample. -/
def counterexampleB (K : Type 0) [Ring K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => if i = 0 then 1 else if j = 0 then -1 else 1

/-- The indefinite `4 × 4` symmetric matrix `[[0, B], [Bᵀ, 0]]` whose Hamiltonian `J M` has
eigenvalues `±1 ± i`, separating symplectic diagonalizability from symplectic block-diagonalizability. -/
def counterexampleM (K : Type 0) [Ring K] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K :=
  Matrix.fromBlocks 0 (counterexampleB K) (counterexampleB K).transpose 0

/-- Complete algebraic and algorithmic characterization for symplectic (block-)diagonalization of
symmetric `2n × 2n` matrices `M = [[A, B], [Bᵀ, D]]`:
1. Every Hamiltonian matrix has trace `0`, so no symmetric matrix of nonzero trace is similar to a
   Hamiltonian matrix.
2. Instead, `J M` is automatically Hamiltonian; symplectic congruence `M ↦ Rᵀ M R` corresponds to
   symplectic similarity `J (Rᵀ M R) = R⁻¹ (J M) R` with `R⁻¹ = -J Rᵀ J`; and `J M`-eigenvectors
   satisfy `(λ + μ) (uᵀ J v) = 0`.
3. Cartan-subalgebra algorithm: if `R ∈ Sp_{2n}` conjugates `J M` into `diag(λ, -λ)` and `2 s² = 1`,
   then `M` is explicitly symplectically diagonalized to `diag(λ, -λ)`.
4. Williamson algorithm (positive-definite / factorized case): if `M = Lᵀ L` with `L` invertible
   and `Q` orthogonally puts `L⁻ᵀ J L⁻¹` into skew-Schur form `[[0, S⁻²], [-S⁻², 0]]`, then
   `R = L⁻¹ Q diag(S, S)` is symplectic and diagonalizes `M` to `diag(S², S²)`.
5. Symplectic shear Schur-complement block-diagonalization: if `A` is symmetric invertible and
   `A⁻¹ B` is symmetric, then `M = [[A, B], [Bᵀ, D]]` is symplectically block-diagonalizable.
6. Indefinite `4 × 4` separation: over every ordered field `K`, `counterexampleM K` is symmetric
   with `(J M)⁴ = -4 I₄`, is NOT symplectically diagonalizable, yet IS symplectically
   block-diagonalizable.
7. Complete `2 × 2` (`n = 1`) diagonalization: over any ordered field `K` closed under square
   roots of nonnegative elements, every symmetric `2 × 2` matrix is symplectically diagonalizable. -/
theorem main :
    -- (1) Hamiltonian trace obstruction to similarity
    (∀ (n : ℕ) (K : Type 0) [CommRing K]
       (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K),
       IsHamiltonian H → H.trace = 0) ∧
    (∀ (n : ℕ) (K : Type 0) [CommRing K]
       (M P Pinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K),
       M.trace ≠ 0 → P * Pinv = 1 → Pinv * P = 1 →
       ¬ IsHamiltonian (Pinv * M * P)) ∧
    -- (2) J M is Hamiltonian, symplectic congruence = symplectic similarity, and J-orthogonality
    (∀ (n : ℕ) (K : Type 0) [CommRing K]
       (A B D : Matrix (Fin n) (Fin n) K),
       A.transpose = A → D.transpose = D →
       let M := Matrix.fromBlocks A B B.transpose D
       IsHamiltonian (J n K * M) ∧
       (∀ R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K,
         IsSymplectic R →
         let Rinv := -(J n K) * R.transpose * J n K
         Rinv * R = 1 ∧
         J n K * (R.transpose * M * R) = Rinv * (J n K * M) * R) ∧
       (∀ (u v : Fin n ⊕ Fin n → K) (lam mu : K),
         (J n K * M).mulVec u = lam • u →
         (J n K * M).mulVec v = mu • v →
         (lam + mu) * dotProduct u ((J n K).mulVec v) = 0)) ∧
    -- (3) Explicit Cartan-subalgebra-to-diagonalization algorithm
    (∀ (n : ℕ) (K : Type 0) [CommRing K]
       (M R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
       (lam : Fin n → K) (s : K),
       IsSymplectic R →
       2 * s * s = 1 →
       (-(J n K) * R.transpose * J n K) * (J n K * M) * R =
         Matrix.fromBlocks (Matrix.diagonal lam) 0 0 (Matrix.diagonal (fun i => -lam i)) →
       let U := Matrix.fromBlocks (s • (1 : Matrix (Fin n) (Fin n) K))
                  (-(s • (1 : Matrix (Fin n) (Fin n) K)))
                  (s • (1 : Matrix (Fin n) (Fin n) K))
                  (s • (1 : Matrix (Fin n) (Fin n) K))
       IsSymplectic (R * U) ∧
       (R * U).transpose * M * (R * U) =
         Matrix.fromBlocks (Matrix.diagonal lam) 0 0 (Matrix.diagonal (fun i => -lam i))) ∧
    -- (4) Explicit Williamson diagonalization algorithm
    (∀ (n : ℕ) (K : Type 0) [CommRing K]
       (L Linv Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
       (s sInv : Fin n → K),
       L * Linv = 1 → Linv * L = 1 →
       Q.transpose * Q = 1 →
       (∀ i, s i * sInv i = 1) →
       Q.transpose * (Linv.transpose * J n K * Linv) * Q =
         Matrix.fromBlocks 0 (Matrix.diagonal (fun i => sInv i * sInv i))
           (-Matrix.diagonal (fun i => sInv i * sInv i)) 0 →
       let R := Linv * Q * Matrix.fromBlocks (Matrix.diagonal s) 0 0 (Matrix.diagonal s)
       IsSymplectic R ∧
       R.transpose * (L.transpose * L) * R =
         Matrix.fromBlocks (Matrix.diagonal (fun i => s i * s i)) 0 0
           (Matrix.diagonal (fun i => s i * s i))) ∧
    -- (5) Explicit symplectic shear Schur-complement block-diagonalization
    (∀ (n : ℕ) (K : Type 0) [CommRing K]
       (A Ainv B D : Matrix (Fin n) (Fin n) K),
       A.transpose = A → A * Ainv = 1 → Ainv * A = 1 →
       (Ainv * B).transpose = Ainv * B →
       IsSympBlockDiag (Matrix.fromBlocks A B B.transpose D)) ∧
    -- (6) Indefinite 4 x 4 separation: not symplectically diagonalizable, yet block-diagonalizable
    (∀ (K : Type 0) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
       (counterexampleM K).transpose = counterexampleM K ∧
       (J 2 K * counterexampleM K) ^ 4 = (-4 : K) • 1 ∧
       ¬ IsSympDiag (counterexampleM K) ∧
       IsSympBlockDiag (counterexampleM K)) ∧
    -- (7) Complete 2 x 2 (n = 1) symplectic diagonalization over ordered fields with square roots
    (∀ (K : Type 0) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
       (∀ x : K, 0 ≤ x → ∃ y : K, y * y = x) →
       ∀ (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K),
         M.transpose = M → IsSympDiag M) := by
  sorry

end OMA.S_mo_259478
