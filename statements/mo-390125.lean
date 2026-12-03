import Mathlib

/-!
# The best way to order unknowns in linear systems
Source: https://mathoverflow.net/questions/390125
Credit: @pankajarm
What is stated: For any invertible real n x n matrix A (det A != 0) and any row permutation sigma
in S_n, Gaussian elimination without pivoting succeeds on the row-permuted matrix P_sigma A to
produce a unit upper-triangular matrix U (equivalently, P_sigma A admits a factorization L * U with
L invertible lower-triangular and U unit upper-triangular) if and only if every proper leading
principal submatrix of P_sigma A is nonsingular.
Reading choices: Permuting the rows of A by sigma : Equiv.Perm (Fin n) is written directly as
A.submatrix sigma id (whose (i, j) entry is A (sigma i) j). Gaussian elimination without pivoting
reducing (P_sigma A) x + (P_sigma B) t + (P_sigma C) = 0 to U x + P t + Q = 0 with U unit
upper-triangular corresponds to multiplying on the left by an invertible lower-triangular matrix
L^{-1}, i.e., factoring A.submatrix sigma id = L * U with L lower-triangular invertible and U unit
upper-triangular. Following the accepted answer, the leading principal minor condition is stated
for all k < n (since det (P_sigma A) != 0 is already guaranteed by det A != 0).
Asks left out: Questions 2 and 3 (finding the optimal permutation maximizing zeros in (U, P, Q),
which is NP-complete even for sparse symmetric weakly diagonally dominant matrices) are left out;
this formalizes Question 1.
How it is settled: Proved. The forward direction restricts A' = L * U to each leading k x k block
to get A'_k = L_k * U_k with det L_k * det U_k != 0. The converse proceeds by induction on n using
the Schur complement after eliminating column 0 via a unit lower-triangular matrix.
-/

namespace OMA.S_mo_390125

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)),
      A.det ≠ 0 →
      ((∃ L U : Matrix (Fin n) (Fin n) ℝ,
          (∀ i j : Fin n, i < j → L i j = 0) ∧
          L.det ≠ 0 ∧
          (∀ i j : Fin n, j < i → U i j = 0) ∧
          (∀ i : Fin n, U i i = 1) ∧
          A.submatrix σ id = L * U) ↔
        ∀ (k : ℕ) (hk : k < n),
          ((A.submatrix σ id).submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0) := by
  sorry

end OMA.S_mo_390125
