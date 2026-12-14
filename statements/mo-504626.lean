import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Commutativity of nearby cycle functors and closed immersions under transversality condition

Source: https://mathoverflow.net/questions/504626

For a regular function `f : X → ℂ` on a smooth complex variety `X`, a closed subvariety
`Z ⊆ X`, and `x ∈ Z ∩ f⁻¹(0)`, the stalk of the 0-th nearby cycles cohomology
`H⁰(ψ_f(ℂ_X)_x)` is nonzero if and only if the Milnor fiber `B_δ(x) ∩ f⁻¹(ε)` is nonempty
for all small `δ > 0` and `0 < ‖ε‖ ≪ δ`. Without a transversality hypothesis between `Z`
and `X₀ = f⁻¹(0)`, commutativity `ψ_{f ∘ i}(i* ℂ_X) = i₀* ψ_f(ℂ_X)` fails: for
`X = ℂⁿ` (`n ≥ 1`), `f(x) = ∏ j, x j`, and `Z = X₀ = f⁻¹(0)`, the Milnor fiber of `f` at
`0` is nonempty for all small `δ > 0` and `0 < ‖ε‖ < (δ/2)ⁿ`, whereas the restricted
Milnor fiber `B_δ(0) ∩ Z ∩ f⁻¹(ε)` is empty for every `ε ≠ 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_504626

/-- Does the nonemptiness of Milnor fibers (equivalently nonvanishing of `H⁰` of nearby
cycles stalks) always commute with restriction to a closed subset `Z ⊆ ℂⁿ` without
transversality between `Z` and `f⁻¹(0)`? -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : (Fin n → ℂ) → ℂ) (Z : Set (Fin n → ℂ)) (x : Fin n → ℂ),
        Continuous f →
        IsClosed Z →
        x ∈ Z →
        f x = 0 →
        (∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
          ∀ ε : ℂ, 0 < ‖ε‖ → ‖ε‖ < η →
            ((Metric.ball x δ ∩ f ⁻¹' {ε}).Nonempty ↔
             (Metric.ball x δ ∩ Z ∩ f ⁻¹' {ε}).Nonempty)) := by
  sorry

end OMA.S_mo_504626
