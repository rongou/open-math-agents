import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MathOverflow 471361
Source: https://mathoverflow.net/questions/471361
Credit: @agi2029

After restricting the quartic to a candidate line, take coefficients in
descending powers of u, without binomial factors. Eliminate all three
unknown coefficients of the quadratic in the first question.
-/

namespace OMA.S_mo_471361

def SquareForm {K : Type*} [Field K] (a b c d e : K) : Prop :=
  ∃ x y z : K, a = x^2 ∧ b = 2*x*y ∧ c = y^2 + 2*x*z ∧ d = 2*y*z ∧ e = z^2

def Test {K : Type*} [Field K] (a b c d e : K) : Prop :=
  (a ≠ 0 ∧ 8*a^2*d = b*(4*a*c-b^2) ∧ 64*a^3*e = (4*a*c-b^2)^2) ∨
  (a = 0 ∧ b = 0 ∧ d^2 = 4*c*e)

theorem main : ∀ {K : Type*} [Field K] [CharZero K] [IsAlgClosed K],
    ∀ a b c d e : K, SquareForm a b c d e ↔ Test a b c d e := by
  sorry

end OMA.S_mo_471361
