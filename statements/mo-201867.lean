import Mathlib

/-! Source: https://mathoverflow.net/questions/201867 -/

namespace OMA.S_mo_201867

open Matrix

/-- Entries lying on the same diagonal agree. -/
def Toeplitz {n k : ℕ} (T : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∀ i j i' j', (i.val : ℤ) - j.val = (i'.val : ℤ) - j'.val →
    T i j = T i' j'

def Orthogonal {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) : Prop := Qᵀ * Q = 1

/-- Squaring the Frobenius norm preserves the minimizers. -/
def loss {n k : ℕ} (D T : Matrix (Fin n) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∑ i, ∑ j, (T i j - (D * Q) i j)^2

/-- The optimum with the orthogonal matrix unknown is attained.
All entries of either matrix can be searched in an explicit box computed from D.
The constraints in that box are polynomial, including the bound on the squared
loss. The minimum and a minimizing pair can be specified by a real-closed-field
formula over the entries of D, so quantifier elimination is an exact search
method for algebraic input data. -/
theorem main :
    ∀ (n k : ℕ), k < n → ∀ D : Matrix (Fin n) (Fin k) ℝ,
      ∃ (T : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ),
        Toeplitz T ∧ Orthogonal Q ∧
        (∀ i j, |T i j| ≤
          (∑ a, ∑ b, (D a b)^2) + (∑ a, ∑ b, |D a b|) + 1) ∧
        (∀ i j, |Q i j| ≤ 1) ∧
        ∀ U V, Toeplitz U → Orthogonal V → loss D T Q ≤ loss D U V := by sorry

end OMA.S_mo_201867
