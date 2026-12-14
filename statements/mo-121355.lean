import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hyperbolic continued fractions with two shifts per block

Source: https://mathoverflow.net/questions/121355 (MathOverflow, CC BY-SA).
Credit: @gearashi

Equations (i) and (i') give the continued fractions of rational translates
of the hyperbolic tangent and cotangent for all positive integral parameters.
The word for p/q has odd length. Splitting its last digit gives v. Applying
the same operation to the reversed word gives v*. Both limits use every
successive convergent, including those ending inside a block. The continuant
recurrence accommodates zero digits before they are collapsed.

The later formulas about fractional parameters and the question about a
classification of all such expansions are outside these two identities.
-/

namespace OMA.S_mo_121355

/-- Numerator and denominator of the continued fraction with integer part zero. -/
def continuant (word : List ℕ) : ℕ × ℕ :=
  word.foldr (fun d x => (x.2, d * x.2 + x.1)) (0, 1)

/-- Replace the last digit d of a nonempty word by the digits d - 1 and 1. -/
def splitLast (word : List ℕ) : List ℕ :=
  word.dropLast ++ [word.getLastD 1 - 1, 1]

/-- The nth convergent with integer part b and successive blocks indexed from zero. -/
noncomputable def convergent (b : ℕ) (blocks : ℕ → List ℕ) (n : ℕ) : ℝ :=
  let part := continuant (((List.range n).flatMap blocks).take n)
  (b : ℝ) + (part.1 : ℝ) / (part.2 : ℝ)

theorem main :
    ∀ (p q s t : ℕ) (word : List ℕ), 0 < p → p < q → Nat.Coprime p q →
      0 < s → 0 < t → Odd word.length → (∀ d ∈ word, 0 < d) →
      continuant word = (p, q) →
      let v := splitLast word
      let vStar := splitLast word.reverse
      let argument : ℝ := 1 / (q * Real.sqrt ((s : ℝ) * t))
      let scale : ℝ := Real.sqrt ((t : ℝ) / s) / q
      Filter.Tendsto (convergent 0 (fun j =>
        v ++ [s * (4 * j + 1) - 1] ++ vStar ++ [t * (4 * j + 3) - 1]))
        Filter.atTop (nhds ((p : ℝ) / q + scale * Real.tanh argument)) ∧
      Filter.Tendsto (convergent t (fun j =>
        v ++ [s * (4 * j + 3) - 1] ++ vStar ++ [t * (4 * j + 5) - 1]))
        Filter.atTop (nhds ((p : ℝ) / q + scale / Real.tanh argument)) := by
  sorry

end OMA.S_mo_121355
