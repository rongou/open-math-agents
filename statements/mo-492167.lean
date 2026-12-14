import Mathlib.Algebra.Ring.Defs

/-!
# Deformation theoretic meaning of Deligne's conjecture

Source: https://mathoverflow.net/questions/492167 (comment on the question: the commutator
`[x, y] = x * y - y * x` turns an associative algebra `A` into a Lie algebra acting on `A` by
derivations).
Credit: @yhay81

For any associative ring `A`, define the commutator bracket `comm x y := x * y - y * x`. We
state that `comm` is alternating (`comm x x = 0`), skew-symmetric (`comm x y = -comm y x`),
biadditive, satisfies the Jacobi identity
`comm x (comm y z) + comm y (comm z x) + comm z (comm x y) = 0`, and acts on `A` by derivations
(`comm x (y * z) = comm x y * z + y * comm x z`).

Not stated here: the Swiss cheese operad action on Hochschild cochains, formal moduli stacks, and
the main question asking for other formal moduli problems where `g_B` acts on `B`.
-/

namespace OMA.S_mo_492167

/-- The commutator bracket `[x, y] = x * y - y * x` on an associative ring `A`. -/
def comm {A : Type} [Ring A] (x y : A) : A := x * y - y * x

theorem main :
    ∀ (A : Type) [Ring A] (x y z : A),
      comm x x = 0 ∧
      comm x y = -comm y x ∧
      comm (x + y) z = comm x z + comm y z ∧
      comm x (y + z) = comm x y + comm x z ∧
      comm x (comm y z) + comm y (comm z x) + comm z (comm x y) = 0 ∧
      comm x (y * z) = comm x y * z + y * comm x z := by
  sorry

end OMA.S_mo_492167
