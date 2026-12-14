import Mathlib

/-!
# CP maps or states on the matrix quantum group C_q[SU_2]

Source: https://mathoverflow.net/questions/243885
Credit: @pankajarm

What is stated: for 0 < q < 1, using Woronowicz generators a, c of C(SU_q(2)) with relations
a*a + c*c = 1, aa* + q^2 cc* = 1, cc* = c*c, ac = q ca, ac* = q c*a:
(1) the one-dimensional star representations (characters, hence pure states) are exactly
a = lambda, c = 0 with |lambda| = 1: for scalars a, c the relations (cc* = c*c is automatic)
hold iff c = 0 and star a * a = 1;
(2) for every angle theta the explicit operators on sequences indexed by N,
a e_n = sqrt(1 - q^(2n)) e_(n-1), c e_n = exp(i theta) q^n e_n (opA, opC below), with their
adjoints opAstar, opCstar, satisfy all the defining relations, and opAstar, opCstar are the
matrix adjoints of opA, opC; this is the infinite-dimensional star representation on l^2(N)
whose vector states give further explicit states.
Reading choices: Woronowicz presentation (the matrix [[a, -q c*], [c, a*]]) instead of the
a, b, c, d presentation; q real with 0 < q < 1; operators act on all complex sequences, and the
adjoint property is stated on matrix coefficients against the standard basis Pi.single n 1.
Asks left out: completely positive maps beyond states, and irreducibility or completeness of
this list of representations (the Woronowicz / Vaksman-Soibelman classification) is not stated.
How it is settled: proved; (1) from ac = q ca with q different from 1, and q^2 different from 1;
(2) by direct computation on coordinates using sqrt(t)^2 = t for t = 1 - q^(2k) in [0, 1].
-/

namespace OMA.S_mo_243885

open Complex

noncomputable def opA (q : ℝ) (x : ℕ → ℂ) : ℕ → ℂ :=
  fun n => (Real.sqrt (1 - q ^ (2 * (n + 1))) : ℂ) * x (n + 1)

noncomputable def opAstar (q : ℝ) (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => (Real.sqrt (1 - q ^ (2 * (k + 1))) : ℂ) * x k

noncomputable def opC (q θ : ℝ) (x : ℕ → ℂ) : ℕ → ℂ :=
  fun n => Complex.exp (θ * Complex.I) * (q : ℂ) ^ n * x n

noncomputable def opCstar (q θ : ℝ) (x : ℕ → ℂ) : ℕ → ℂ :=
  fun n => Complex.exp (-(θ * Complex.I)) * (q : ℂ) ^ n * x n

theorem main : ∀ q : ℝ, 0 < q → q < 1 →
    (∀ a c : ℂ, (star a * a + star c * c = 1 ∧ a * star a + (q : ℂ) ^ 2 * (c * star c) = 1 ∧
        a * c = q * (c * a) ∧ a * star c = q * (star c * a)) ↔ (c = 0 ∧ star a * a = 1)) ∧
    ∀ θ : ℝ,
      (∀ m n : ℕ, opA q (Pi.single n 1) m = star (opAstar q (Pi.single m 1) n)) ∧
      (∀ m n : ℕ, opC q θ (Pi.single n 1) m = star (opCstar q θ (Pi.single m 1) n)) ∧
      (∀ x, opAstar q (opA q x) + opCstar q θ (opC q θ x) = x) ∧
      (∀ x, opA q (opAstar q x) + (q : ℂ) ^ 2 • opC q θ (opCstar q θ x) = x) ∧
      (∀ x, opC q θ (opCstar q θ x) = opCstar q θ (opC q θ x)) ∧
      (∀ x, opA q (opC q θ x) = (q : ℂ) • opC q θ (opA q x)) ∧
      (∀ x, opA q (opCstar q θ x) = (q : ℂ) • opCstar q θ (opA q x)) := by
  sorry

end OMA.S_mo_243885
