import Mathlib

/-!
# Alternative pure-strategy equilibrium in the two-number guessing game

Source: https://mathoverflow.net/questions/90464
Credit: @harryxo

Two independent uniform draws from [0,1] form an unordered pair. Alice reveals
one draw and Bob guesses whether that draw is larger or smaller than the other.
The question asks whether the equilibrium that reveals the draw closer to 1/2
and guesses larger above 1/2 admits a distinct pure-strategy equilibrium.

Formalization notes:
* A selector on ordered inputs represents a strategy on unordered pairs when it
  is invariant under swapping and returns one of the coordinates. Functions
  extend to all reals. Only input and observation values in [0,1] count when
  comparing strategies.
* Strategies are measurable so their win probabilities are defined. True
  denotes a guess of larger and false a guess of smaller.
* When the input draws are equidistant from 1/2, the reference selector chooses
  the larger. For equal draws neither strict comparison is correct.
* The game is zero-sum. Alice minimizes and Bob maximizes the probability of a
  correct guess. The source compares functions pointwise.
* A disproof would say every pure equilibrium agrees with the displayed
  strategies at every in-domain input and observation.
-/

namespace OMA.S_mo_90464

open Set MeasureTheory
open scoped ENNReal

def ValidSelector (a : ℝ × ℝ → ℝ) : Prop :=
  Measurable a ∧
    (∀ p, a p = p.1 ∨ a p = p.2) ∧
    (∀ p, a p.swap = a p)

def CorrectGuess (b : ℝ → Bool) (shown hidden : ℝ) : Prop :=
  (b shown = true ∧ hidden < shown) ∨ (b shown = false ∧ shown < hidden)

noncomputable def draw : Measure ℝ := volume.restrict (Icc 0 1)

noncomputable def winningProbability (a : ℝ × ℝ → ℝ) (b : ℝ → Bool) : ℝ≥0∞ :=
  (draw.prod draw) {p | (a p = p.1 ∧ CorrectGuess b p.1 p.2) ∨
    (a p = p.2 ∧ CorrectGuess b p.2 p.1)}

def IsEquilibrium (a : ℝ × ℝ → ℝ) (b : ℝ → Bool) : Prop :=
  ValidSelector a ∧ Measurable b ∧
    (∀ a', ValidSelector a' → winningProbability a b ≤ winningProbability a' b) ∧
    (∀ b', Measurable b' → winningProbability a b' ≤ winningProbability a b)

noncomputable def closer (p : ℝ × ℝ) : ℝ :=
  if p.1 + p.2 ≤ 1 then max p.1 p.2 else min p.1 p.2

noncomputable def threshold (x : ℝ) : Bool :=
  if 1 / 2 < x then true else false

theorem main : ∃ (a : ℝ × ℝ → ℝ) (b : ℝ → Bool), IsEquilibrium a b ∧
    ((∃ p ∈ (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1), a p ≠ closer p) ∨
      (∃ x ∈ Icc (0 : ℝ) 1, b x ≠ threshold x)) := by
  sorry

end OMA.S_mo_90464
