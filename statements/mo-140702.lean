import Mathlib

/-!
# Identification of a curious function

Source: https://mathoverflow.net/questions/140702
Credit: @marcusbuffett

The series in the question is the distribution function, in binary
lexicographic order, of a sequence obtained by first choosing a
Bernoulli parameter uniformly in [0,1] and then tossing independent
coins with that parameter. At each 1-bit in position n + 1 there are
exactly k earlier 1-bits, so its coefficient is the question's
1 / ((n + 2) * choose (n + 1) k). This formulation also gives
the finite sums for terminating binary expansions.
-/

namespace OMA.S_mo_140702

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

def earlierOnes (w : ℕ → Bool) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => w i = true).card

def lexBelow (w : ℕ → Bool) : Set (ℕ → Bool) :=
  {v | ∃ n, v n = false ∧ w n = true ∧ ∀ j < n, v j = w j}

noncomputable def biasedDigits (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ =>
    bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)

theorem main :
  ∀ w : ℕ → Bool,
    (∑' n : ℕ, if w n = true then
      ((↑(n + 2) : ℝ≥0∞) * ↑((n + 1).choose (earlierOnes w n)))⁻¹ else 0) =
    ∫⁻ p in Ioc (0 : ℝ) 1, biasedDigits p (lexBelow w) := by
  sorry

end OMA.S_mo_140702
