import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Data.Matrix.Basic

/-!
# MathOverflow 349436: First- and second-order Taylor expansions of quantum R-matrices at q = 1 + ε

Formalizes the first- and second-order Taylor / Vassiliev expansion of a diagonalizable
quantum R-matrix `R(q) = P diag(s_i q^{c_i}) P⁻¹` (`s_i ∈ {1, -1}`, `c_i ∈ ℤ`) at `q = 1 + ε`,
matching OP's `G_2` defining-representation calculation and Comment [0]'s second-order
chord-diagram operator:

1. For `q ≠ 0`, `S(q) = P diag(s_i q^{-c_i}) P⁻¹` is the matrix inverse of `R(q)`, and at `q = 1`
   we have `R(1)^2 = I` (involutive / virtual crossing).
2. First-order limit: `(R(1 + ε) - S(1 + ε)) / ε → A = P diag(2 s_i c_i) P⁻¹` entrywise as `ε → 0`.
3. Second-order Vassiliev chord-diagram limit:
   `(R(1+ε) ⊗ R(1+ε) + S(1+ε) ⊗ S(1+ε) - R(1+ε) ⊗ S(1+ε) - S(1+ε) ⊗ R(1+ε)) / ε^2 → A ⊗ A`
   entrywise as `ε → 0`.
4. For the `G_2` defining representation `7` with eigenvalues `(1, -2), (-1, 6), (1, 12), (-1, 0)`,
   the first-order limit eigenvalues `2 s_i c_i` are `-4, -12, 24, 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_349436

/-- Kronecker product of two `n × n` real matrices. -/
def kronecker {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  fun p q => M p.1 q.1 * N p.2 q.2

/-- Diagonalizable quantum R-matrix `R(q) = P diag(s_i q^{c_i}) P⁻¹`. -/
noncomputable def Rmat {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (c : Fin n → ℤ) (q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P * Matrix.diagonal (fun i => s i * q ^ (c i)) * Pinv

/-- Inverse R-matrix `S(q) = P diag(s_i q^{-c_i}) P⁻¹`. -/
noncomputable def Smat {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (c : Fin n → ℤ) (q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P * Matrix.diagonal (fun i => s i * q ^ (-c i)) * Pinv

/-- First-order infinitesimal limit matrix `A = P diag(2 s_i c_i) P⁻¹`. -/
def Amat {n : ℕ} (P Pinv : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (c : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  P * Matrix.diagonal (fun i => 2 * s i * (c i : ℝ)) * Pinv

theorem main :
    (∀ (n : ℕ) (P Pinv : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (c : Fin n → ℤ),
      P * Pinv = 1 → Pinv * P = 1 → (∀ i, s i = 1 ∨ s i = -1) →
      (∀ q : ℝ, q ≠ 0 → Rmat P Pinv s c q * Smat P Pinv s c q = 1) ∧
      Rmat P Pinv s c 1 * Rmat P Pinv s c 1 = 1 ∧
      (∀ i j : Fin n,
        Filter.Tendsto
          (fun ε : ℝ => ((Rmat P Pinv s c (1 + ε) - Smat P Pinv s c (1 + ε)) i j) / ε)
          (nhdsWithin 0 {0}ᶜ) (nhds (Amat P Pinv s c i j))) ∧
      (∀ p q : Fin n × Fin n,
        Filter.Tendsto
          (fun ε : ℝ =>
            ((kronecker (Rmat P Pinv s c (1 + ε)) (Rmat P Pinv s c (1 + ε)) +
              kronecker (Smat P Pinv s c (1 + ε)) (Smat P Pinv s c (1 + ε)) -
              kronecker (Rmat P Pinv s c (1 + ε)) (Smat P Pinv s c (1 + ε)) -
              kronecker (Smat P Pinv s c (1 + ε)) (Rmat P Pinv s c (1 + ε))) p q) / ε ^ 2)
          (nhdsWithin 0 {0}ᶜ)
          (nhds (kronecker (Amat P Pinv s c) (Amat P Pinv s c) p q)))) ∧
    (2 * (1 : ℝ) * ((-2 : ℤ) : ℝ) = -4 ∧
     2 * (-1 : ℝ) * ((6 : ℤ) : ℝ) = -12 ∧
     2 * (1 : ℝ) * ((12 : ℤ) : ℝ) = 24 ∧
     2 * (-1 : ℝ) * ((0 : ℤ) : ℝ) = 0) := by
  sorry

end OMA.S_mo_349436
