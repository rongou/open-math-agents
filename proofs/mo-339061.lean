import OMAStatements.S_mo_339061
import Mathlib

open MvPolynomial

private noncomputable def collapse : MvPolynomial ℕ ℤ →ₐ[ℤ] Polynomial ℤ :=
  aeval (fun _ : ℕ => (Polynomial.X : Polynomial ℤ))

private lemma collapse_D (P : MvPolynomial ℕ ℤ) :
    collapse (OMA.S_mo_339061.D P) = Polynomial.X * Polynomial.derivative (collapse P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [collapse]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add]
  | mul_X p n hp =>
    have hDx : OMA.S_mo_339061.D (X n) = X (n + 1) := by
      simp [OMA.S_mo_339061.D]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      hp, hDx]
    simp only [collapse, aeval_X, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
    ring

private lemma collapse_T (P : MvPolynomial ℕ ℤ) :
    collapse (OMA.S_mo_339061.T P) = Polynomial.X ^ 2 * Polynomial.derivative (collapse P) := by
  unfold OMA.S_mo_339061.T
  rw [map_mul, collapse_D]
  simp only [collapse, aeval_X]
  ring

private lemma collapse_iter (n : ℕ) :
    collapse (OMA.S_mo_339061.T^[n] (X 0)) = (n.factorial : Polynomial ℤ) * Polynomial.X ^ (n + 1) := by
  induction n with
  | zero =>
    simp [collapse]
  | succ n ih =>
    rw [Function.iterate_succ_apply', collapse_T, ih]
    rw [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    simp only [Polynomial.C_eq_natCast]
    push_cast [Nat.factorial_succ]
    ring

private lemma eval_one_eq_collapse (P : MvPolynomial ℕ ℤ) :
    eval (fun _ => (1 : ℤ)) P = Polynomial.eval 1 (collapse P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [collapse]
  | add p q hp hq =>
    simp [hp, hq]
  | mul_X p n hp =>
    simp [collapse, hp]

theorem OMA.solution : type_of% @OMA.S_mo_339061.main := by
  intro n
  rw [eval_one_eq_collapse, collapse_iter]
  simp
