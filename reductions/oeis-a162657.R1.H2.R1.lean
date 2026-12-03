import OMAReductions.R_oeis_a162657_R1
import Mathlib

-- Reduction oeis-a162657.R1.H2.R1 of step oeis-a162657.R1.H2
-- Credit: @PetrouilFan

/-!
# Arithmetic-function form of the two-prime-power step

The step's denominator is built from the divisor sum `∑ d ∈ m.divisors, d`.
By the upstream-proved `sigma_eq` of the parent reduction (R1.lean:184), this
divisor sum equals `ArithmeticFunction.sigma 1 m`.

`H1` states the step with the divisor sum replaced by the arithmetic function
`ArithmeticFunction.sigma 1 m`; it is the genuine open core. `H2` is the
upstream-proved bridge. The glue rewrites the core witness back to the
divisor-sum form with the bridge. Neither hypothesis restates the target and
neither depends on an answer.
-/

namespace OMA.R_oeis_a162657_R1_H2_R1

/-- Open core: the two-prime-power step written with `ArithmeticFunction.sigma`. -/
def H1 : Prop := ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b → 3 ≤ a + b →
  ∃ m : ℕ, 0 < m ∧ (((ArithmeticFunction.sigma 1 m : ℕ) : ℚ) / (m : ℚ)).den = p ^ a * q ^ b

/-- Upstream-proved bridge (R1.lean:184 `sigma_eq`). -/
def H2 : Prop := ∀ m : ℕ, (∑ d ∈ m.divisors, d) = ArithmeticFunction.sigma 1 m

theorem main : H1 → H2 → OMA.R_oeis_a162657_R1.H2 := by
  intro hOpen hBridge p q a b hp hq hpq ha hb hab
  obtain ⟨m, hm, hden⟩ := hOpen p q a b hp hq hpq ha hb hab
  refine ⟨m, hm, ?_⟩
  simpa [hBridge m] using hden

end OMA.R_oeis_a162657_R1_H2_R1
