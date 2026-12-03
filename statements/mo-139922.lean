import Mathlib
/-! # Hasse diagrams of trees of height ω²
https://mathoverflow.net/questions/139922 -/
namespace OMA.S_mo_139922
open Ordinal
def grid (i j : ℕ) : ℕ ×ₗ ℕ := toLex (i,j)
theorem main : Ordinal.type (α := ℕ ×ₗ ℕ) (· < ·) = Ordinal.omega0 ^ 2 ∧
  ∀ i j k l : ℕ, (grid i j ⋖ grid k l) ↔ k = i ∧ l = j + 1 := by sorry
end OMA.S_mo_139922
