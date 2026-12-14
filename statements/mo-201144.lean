import Mathlib

/-!
# Trigonometric sine series in Lip α (MathOverflow #201144)

For `1/2 < α < 1`, if `f(x) = ∑_{n=1}^∞ a_n sin(nx)` belongs to `Lip α`, then
`g(x) = ∑_{n=1}^∞ |a_n| sin(nx)` belongs to `Lip (α - 1/2)`. The question asks whether the
exponent can be improved to some `β > α - 1/2` depending on `α`.
-/

namespace OMA.S_mo_201144

open scoped NNReal

/-- Claim that for every `1/2 < α < 1`, there exists `β > α - 1/2` (`β < 1`) such that
whenever `f(x) = ∑_{n≥1} a_n sin(nx)` is `α`-Hölder, `g(x) = ∑_{n≥1} |a_n| sin(nx)` is
`β`-Hölder. (Refuted by Rudin-Shapiro sine series.) -/
theorem main :
    ∀ α : ℝ≥0, (1 / 2 : ℝ) < α → (α : ℝ) < 1 →
      ∃ β : ℝ≥0, (α : ℝ) - 1 / 2 < β ∧ (β : ℝ) < 1 ∧
        ∀ (a : ℕ → ℝ) (f : ℝ → ℝ),
          (∀ x, HasSum (fun n : ℕ => a (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) (f x)) →
          MemHolder α f →
          ∃ g : ℝ → ℝ,
            (∀ x, HasSum (fun n : ℕ => |a (n + 1)| * Real.sin (((n + 1 : ℕ) : ℝ) * x)) (g x)) ∧
            MemHolder β g := by
  sorry

end OMA.S_mo_201144
