import Mathlib.MeasureTheory.Measure.Prod

/-!
The optimality conjecture for the Carter–Reyes strategy in the two-player
infinite hat game. Each player observes the other player's stack. White is
represented by true, and the lowest hat has index zero.

Source: https://oeis.org/A345255
Credit: @cphysics2001
-/

namespace OMA.S_oeis_a345255

open MeasureTheory
open scoped ENNReal

abbrev Stack := ℕ → Bool

/-- At round k the OEIS algorithm retains the lowest bit and reads two
new bits at indices 2k+1 and 2k+2. Monochromatic triples continue. -/
def roundOutput (h : Stack) (k : ℕ) : Option ℕ :=
  match h 0, h (2*k+1), h (2*k+2) with
  | true, false, _ => some (2*k+1)
  | _, true, false => some 0
  | false, _, true => some (2*k+2)
  | _, _, _ => none

/-- The first terminating round selects the hat. Choosing zero when the
algorithm runs forever completes the strategy on an event of probability zero. -/
noncomputable def carterReyes (h : Stack) : ℕ := by
  classical
  exact if hstop : ∃ k, (roundOutput h k).isSome then
    (roundOutput h (Nat.find hstop)).getD 0 else 0

/-- Every specified pair of n-bit prefixes has probability 4⁻ⁿ. These
cylinder probabilities determine the independent fair-coin product law. -/
def FairStacks (μ : Measure (Stack × Stack)) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → Bool),
    μ {s | ∀ i : Fin n, s.1 i = a i ∧ s.2 i = b i} = (1 / 4 : ℝ≥0∞) ^ n

def win (f g : Stack → ℕ) : Set (Stack × Stack) :=
  {s | s.1 (f s.2) = true ∧ s.2 (g s.1) = true}

theorem main : ∀ μ : Measure (Stack × Stack), FairStacks μ →
    ∀ f g : Stack → ℕ, Measurable f → Measurable g →
      μ (win f g) ≤ μ (win carterReyes carterReyes) := by
  sorry

end OMA.S_oeis_a345255
