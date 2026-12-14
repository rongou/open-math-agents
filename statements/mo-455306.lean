import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Rat.Defs

/-! # Formal groups and L-functions (Honda's multiplicative formal group law and formal logarithm)
Source: https://mathoverflow.net/questions/455306
Credit: @yhay81

MO 455306 discusses formal group laws associated with L-functions, including
Honda's multiplicative formal group law `F(x, y) = x + y + c * x * y` and its
formal logarithm `f(X) = ∑_{n ≥ 1} ((-c)^(n - 1) / n) * X^n ∈ ℚ[[X]]`.

We formalize these algebraic properties:
1. Over any commutative ring `R` and any `c : R`, `F(x, y) = x + y + c * x * y`
   satisfies the commutative formal group law axioms (left/right identity `0`,
   commutativity, associativity) and the multiplicative linearization
   `1 + c * F(x, y) = (1 + c * x) * (1 + c * y)`.
2. Over `ℚ` for any `c : ℚ`, the formal logarithm
   `formalLog c = PowerSeries.mk (fun n => if n = 0 then 0 else (-c) ^ (n - 1) / (n : ℚ))`
   has formal derivative coefficients `(-c) ^ k` and satisfies
   `(1 + PowerSeries.C c * PowerSeries.X) * PowerSeries.derivative ℚ (formalLog c) = 1`.
-/
namespace OMA.S_mo_455306

def multFGL {R : Type} [CommRing R] (c x y : R) : R :=
  x + y + c * x * y

noncomputable def formalLog (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if n = 0 then 0 else (-c) ^ (n - 1) / (n : ℚ))

theorem main :
    (∀ (R : Type) [CommRing R] (c x y z : R),
      multFGL c x 0 = x ∧
      multFGL c 0 y = y ∧
      multFGL c x y = multFGL c y x ∧
      multFGL c (multFGL c x y) z = multFGL c x (multFGL c y z) ∧
      1 + c * multFGL c x y = (1 + c * x) * (1 + c * y)) ∧
    (∀ (c : ℚ),
      (∀ k : ℕ, PowerSeries.coeff k (PowerSeries.derivative ℚ (formalLog c)) = (-c) ^ k) ∧
      (1 + PowerSeries.C c * PowerSeries.X) * PowerSeries.derivative ℚ (formalLog c) = 1) := by
  sorry

end OMA.S_mo_455306
