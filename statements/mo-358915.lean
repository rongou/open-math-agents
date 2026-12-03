import Mathlib

/-! # How wealthy are canonical inner models?
https://mathoverflow.net/questions/358915
-/
namespace OMA.S_mo_358915

abbrev W := Set.Iio (Ordinal.omega 1 : Ordinal.{0})

def Club (C : Set W) : Prop := IsClosed C ∧ ∀ a : W, ∃ b ∈ C, a < b

def Diamond (d : W → Set W) : Prop := (∀ a, d a ⊆ Set.Iio a) ∧
  ∀ X : Set W, ∀ C, Club C → ∃ a ∈ C, d a = X ∩ Set.Iio a

/-- In any universe with diamond (in particular internally in L), changing the
sequence at a fixed subset of indices preserves the diamond property. -/
theorem main : ∀ d : W → Set W, Diamond d → ∃ F : Set W → W → Set W,
    (∀ X, Diamond (F X)) ∧ ∀ X Y, X ≠ Y → ¬ ∃ C, Club C ∧ ∀ a ∈ C, F X a = F Y a := by sorry
end OMA.S_mo_358915
