import Mathlib
/-! # Error bounds for eigenvalue expansion of the Mathieu equation
https://mathoverflow.net/questions/214368
-/
namespace OMA.S_mo_214368
/-- Normalized Fourier coefficients of a periodic Mathieu mode with reflection sign s. -/
def Mode (s q a : ℝ) : Prop := ∃ c : ℤ → ℝ, (∀ k, c (-k) = s*c k) ∧ (∀ k, |c k| ≤ 1) ∧ (∃ k, |c k| = 1) ∧ ∀ k : ℤ, (a - (k:ℝ)^2)*c k = q*(c (k-2)+c (k+2))
noncomputable def correction (s : ℝ) (n : ℕ) (q : ℝ) : ℝ := if n = 1 then s*q else q^2 * ((if n = 2 then 1+s else 1) / ((n:ℝ)^2-((n:ℝ)-2)^2) + 1 / ((n:ℝ)^2-((n:ℝ)+2)^2))
theorem main : ∀ (s : ℝ) (n : ℕ) (q a : ℝ), (s=1 ∨ s= -1) → |q| < 1/4 → |a-(n:ℝ)^2| < 1/2 → Mode s q a → |a-((n:ℝ)^2+correction s n q)| ≤ (if n = 1 then 4*|q|^2 else 24*|q|^3) := by sorry
end OMA.S_mo_214368
