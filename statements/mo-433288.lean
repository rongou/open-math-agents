import Mathlib

/-! Source: https://mathoverflow.net/questions/433288 -/

namespace OMA.S_mo_433288

open scoped InnerProductSpace

/-- Objective before squaring its modulus. -/
noncomputable def quadraticValue {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) : ℂ :=
  inner ℂ x (Matrix.toEuclideanLin A x)

/-- The minimum quadratic-form modulus is obtained by maximizing a scalar subject to a disk constraint and a positive-semidefinite constraint. -/
theorem main : ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix n n ℂ),
  ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
    (∀ y : EuclideanSpace ℂ n, ‖y‖ = 1 → ‖quadraticValue A x‖ ^ 2 ≤ ‖quadraticValue A y‖ ^ 2) ∧
    IsGreatest {d : ℝ | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ y : EuclideanSpace ℂ n,
      d * ‖y‖ ^ 2 ≤ (star z * quadraticValue A y).re} ‖quadraticValue A x‖ := by sorry

end OMA.S_mo_433288
