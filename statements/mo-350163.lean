import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MathOverflow 350163
Source: https://mathoverflow.net/questions/350163
Credit: @agi2029

Four real powers on a positive bracket. Use one bracket per positive
root. Multiply all coefficients, including the constant, by any common
nonzero scale before applying the test. This allows decreasing branches.
The derivative bounds are finite endpoint tests, not interval oracles.
-/

namespace OMA.S_mo_350163

noncomputable section

def value (a k : Fin 4 → ℝ) (e x : ℝ) := (∑ i, a i * x ^ k i) + e
def term (a k : Fin 4 → ℝ) (i : Fin 4) (x : ℝ) := a i * k i * x ^ (k i - 1)
def step (a k : Fin 4 → ℝ) (e L U x : ℝ) :=
  max L (min U (x - value a k e x))

end

theorem main : ∀ (a k : Fin 4 → ℝ) (e L U q : ℝ), 0 < L → L ≤ U →
    0 ≤ q → q < 1 → value a k e L ≤ 0 → 0 ≤ value a k e U →
    1 - q ≤ (∑ i, min (term a k i L) (term a k i U)) →
    (∑ i, max (term a k i L) (term a k i U)) ≤ 1 + q →
    ∃ r ∈ Set.Icc L U, value a k e r = 0 ∧
      (∀ y ∈ Set.Icc L U, value a k e y = 0 → y = r) ∧
      ∀ x ∈ Set.Icc L U, ∀ n : ℕ,
        (step a k e L U)^[n] x ∈ Set.Icc L U ∧
        |(step a k e L U)^[n] x - r| ≤ q^n * |x-r| := by
  sorry

end OMA.S_mo_350163
