import Mathlib

/-!
# Assumption of equal prior message probabilities in the standard proofs of the converse of Shannon's theorem

Source: https://mathoverflow.net/questions/179309
Credit: @marcusbuffett
-/

namespace OMA.S_mo_179309

open scoped BigOperators

open Finset

/-- With one possible channel output and a decoder that always guesses message zero,
arbitrarily large finite message sets can have arbitrarily small prior-averaged
error, even when all messages have positive probability. In contrast, a bound
on every conditional error also bounds their average under the uniform prior. -/
theorem main :
    (∀ (n : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
      ∃ μ : Fin (n + 2) → ℝ,
        (∀ i, 0 < μ i) ∧ (∑ i, μ i) = 1 ∧
        (∑ i, if i = 0 then 0 else μ i) ≤ ε) ∧
    (∀ (n : ℕ) (err : Fin (n + 1) → ℝ) (ε : ℝ),
      (∀ i, err i ≤ ε) → ((∑ i, err i) / (n + 1 : ℝ)) ≤ ε) := by sorry

end OMA.S_mo_179309
