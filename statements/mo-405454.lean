import Mathlib

/-!
# Is the lattice of bounded Henstock Kurzweil integrable functions countably complete?

Source: https://mathoverflow.net/questions/405454
Credit: @marcusbuffett
-/

namespace OMA.S_mo_405454

open scoped BigOperators

open BoxIntegral

abbrev Line := Fin 1 → ℝ

abbrev HK (I : Box (Fin 1)) (f : Line → ℝ) : Prop :=
  BoxIntegral.Integrable I IntegrationParams.Henstock f BoxAdditiveMap.volume

/-- Using the lattice and monotone convergence properties in the question,
every nonempty countable family with a common integrable upper bound has
an integrable pointwise supremum. A bound above alone gives no corresponding
existence of a countable infimum. -/
theorem main :
    ∀ (I : Box (Fin 1)) (u : Line → ℝ), HK I u →
      (∀ f g : Line → ℝ, HK I f → HK I g → f ≤ u → g ≤ u → HK I (f ⊔ g)) →
      (∀ f : ℕ → Line → ℝ, Monotone f → (∀ n, HK I (f n) ∧ f n ≤ u) →
        HK I (fun x => ⨆ n, f n x)) →
      (∀ f : ℕ → Line → ℝ, (∀ n, HK I (f n) ∧ f n ≤ u) →
        ∃ g : Line → ℝ, HK I g ∧ g ≤ u ∧ IsLUB (Set.range f) g) ∧
      (∃ f : ℕ → Line → ℝ, (∀ n, HK I (f n) ∧ f n ≤ u) ∧
        ¬ BddBelow (Set.range f)) := by sorry

end OMA.S_mo_405454
