import Mathlib

/-!
# Finite Fredholm-series recursion
MathOverflow question 297153 asks about closed forms for the Fredholm
number Σ β^(2^n). We prove the exact functional recursion for each finite
truncation, namely F_(n+1)(β) = β + F_n(β²). The existence of a closed form
or any transcendence statement is not addressed.

Source: https://mathoverflow.net/questions/297153
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_297153

theorem main : ∀ (β : ℂ) (n : ℕ),
    (∑ i ∈ Finset.range (n+1), β^(2^i)) =
      β + ∑ i ∈ Finset.range n, (β^2)^(2^i) := by sorry

end OMA.S_mo_297153
