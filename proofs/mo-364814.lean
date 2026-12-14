import OMAStatements.S_mo_364814
import Mathlib

-- The n-th iterate is C c ^ n * (n-th derivative of p); the derivative of order
-- natDegree p + 1 vanishes.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_364814.main := by
  intro c p
  have key : ∀ (n : ℕ) (q : Polynomial (Polynomial ℂ)),
      (fun x : Polynomial (Polynomial ℂ) => C c * derivative x)^[n] q
        = C c ^ n * derivative^[n] q := by
    intro n
    induction n with
    | zero => intro q; simp
    | succ n ih =>
      intro q
      rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply,
        iterate_derivative_C_mul, pow_succ]
      ring
  refine ⟨p.natDegree + 1, ?_⟩
  rw [key, iterate_derivative_eq_zero (Nat.lt_succ_self _), mul_zero]
