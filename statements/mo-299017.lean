import Mathlib

namespace OMA.S_mo_299017

/-- Squared Frobenius norm of a real `p × q` matrix. For an unbiased linear
estimator `B` of `x ∈ ℝ^n` from `y = A x + ξ` with `ξ ~ N(0, I_m)`, the mean
squared error `E[‖x - B y‖₂²]` equals `frobSq B`. -/
def frobSq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin q, (M i j) ^ 2

/-- Each row of the linear measurement operator `A ∈ ℝ^{m × n}` has `ℓ₂`-norm
at most `1`. -/
def rowNormLeOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j : Fin m, ∑ i : Fin n, (A j i) ^ 2 ≤ 1

/-- Core linear-estimation theorem for MO 299017 ("Optimal linear measurement
operator"):

1. For any `m, n ≥ 1`, any linear measurement matrix `A ∈ ℝ^{m × n}` whose rows
   have `ℓ₂`-norm at most `1`, and any unbiased linear estimator `B ∈ ℝ^{n × m}`
   (`B * A = 1`), the mean squared error `frobSq B = tr(B Bᵀ)` is at least
   `n² / m`.
2. This lower bound is sharp whenever `n ∣ m`: there exist a unit-row-norm
   measurement operator `A` and an unbiased linear estimator `B` achieving
   `frobSq B = n² / m` (realized by repeating an orthonormal basis `m / n`
   times). -/
theorem main :
    (∀ (m n : ℕ), 0 < m → 0 < n →
      ∀ (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        rowNormLeOne A → B * A = 1 →
        ((n : ℝ) ^ 2 / (m : ℝ)) ≤ frobSq B) ∧
    (∀ (m n : ℕ), 0 < m → 0 < n → n ∣ m →
      ∃ (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        rowNormLeOne A ∧ B * A = 1 ∧ frobSq B = (n : ℝ) ^ 2 / (m : ℝ)) := by
  sorry

end OMA.S_mo_299017
