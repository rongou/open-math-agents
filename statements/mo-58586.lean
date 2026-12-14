import Mathlib

/-! Source: https://mathoverflow.net/questions/58586 -/

namespace OMA.S_mo_58586

open Matrix
open scoped BigOperators

/-- Indices at most one away from a given row. -/
def neighbors {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1

/-- The row rowResidual after setting the variables outside the support to zero. -/
def rowResidual {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (S : Finset (Fin n)) (x : S → ℝ) (i : Fin n) : ℝ :=
  q i + ∑ j : S, if j.val ∈ neighbors i then M i j.val * x j else 0

/-- Tridiagonal linear complementarity is decided by feasibility of finitely many local linear systems indexed by supports. -/
theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ),
    (∀ i j, j ∉ neighbors i → M i j = 0) →
    ((∃ z : Fin n → ℝ,
        (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (M *ᵥ z) i + q i) ∧
        z ⬝ᵥ (fun i => (M *ᵥ z) i + q i) = 0) ↔
      ∃ (S : Finset (Fin n)) (x : S → ℝ),
        (∀ j, 0 ≤ x j) ∧ (∀ i ∈ S, rowResidual M q S x i = 0) ∧
        (∀ i ∉ S, 0 ≤ rowResidual M q S x i)) := by sorry

end OMA.S_mo_58586
