import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Exponential exact sequence as a nontrivial element of Ext¹(ℂˣ, ℤ)
Source: https://mathoverflow.net/questions/52516

The question notes that `exp : ℂ → ℂˣ` gives an element of `Ext¹(ℂˣ, ℤ)`,
meaning it fits into a short exact sequence of abelian groups
`0 → ℤ → ℂ → ℂˣ → 1`. We formalize that the period homomorphism
`k ↦ 2πi k` and the exponential homomorphism `z ↦ exp z` form an exact
sequence of abelian groups which does not split (hence defines a nontrivial
class in `Ext¹(ℂˣ, ℤ)`).

Credit: @yhay81
-/

namespace OMA.S_mo_52516

theorem main :
    ∃ (i : ℤ →+ ℂ) (p : Multiplicative ℂ →* ℂˣ),
      (∀ k : ℤ, i k = (2 * Real.pi * k : ℂ) * Complex.I) ∧
      (∀ z : ℂ, (p (Multiplicative.ofAdd z) : ℂ) = Complex.exp z) ∧
      Function.Injective i ∧
      Function.Surjective p ∧
      (∀ z : ℂ, p (Multiplicative.ofAdd z) = 1 ↔ ∃ k : ℤ, i k = z) ∧
      ¬ ∃ s : ℂˣ →* Multiplicative ℂ, ∀ u : ℂˣ, p (s u) = u := by
  sorry

end OMA.S_mo_52516
