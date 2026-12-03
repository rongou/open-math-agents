import Mathlib

/-!
# Number of Matrices with bounded determinant

Source: https://mathoverflow.net/questions/176951
Credit: @bufoproover

Let k, B, and C be positive integers with B < C. Give an upper bound for the
number of k × k integer matrices whose entries have modulus at most B and
whose determinant is strictly greater than C.

Rows and columns are indexed by 0 through k − 1. Each entry lies in the
inclusive integer interval [−B, B], and each distinct matrix is counted once.
The threshold applies to the signed determinant, not its absolute value.
The uniform upper bound stated here is
(2B + 1)^(k²) / 2 times min(1, k! · (B(B + 1) / 3)^k / (C + 1)²),
with all divisions performed in the rationals.
-/

namespace OMA.S_mo_176951

noncomputable def boundedMatrices (k B : ℕ) : Finset (Matrix (Fin k) (Fin k) ℤ) :=
  (Fintype.piFinset (fun _ : Fin k =>
    Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) (B : ℤ)))).map
      Matrix.of.toEmbedding

def Claim : Prop := ∀ (k B C : ℕ), 0 < k → 0 < B → 0 < C → B < C →
    (((boundedMatrices k B).filter
      (fun A : Matrix (Fin k) (Fin k) ℤ => (C : ℤ) < A.det)).card : ℚ) ≤
      ((2 * (B : ℚ) + 1) ^ (k ^ 2) / 2) *
        min 1 ((Nat.factorial k : ℚ) *
          ((B : ℚ) * ((B : ℚ) + 1) / 3) ^ k / ((C : ℚ) + 1) ^ 2)


theorem main : Claim := by
  sorry

end OMA.S_mo_176951
