import OMAStatements.S_mo_162901
import Mathlib

open OMA.S_mo_162901 in
-- The defect at (x, y, x) is 2 d x y; the second claim uses the sandwich and nonnegativity of defects.
theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  intro X d d₀ α β ⟨hz, hs, _⟩ ⟨hz0, hs0, ht0⟩ ⟨hα, hαβ, hrel⟩
  have hdxx : ∀ x, d x x = 0 := fun x => (hz x x).mpr rfl
  have hd0xx : ∀ x, d₀ x x = 0 := fun x => (hz0 x x).mpr rfl
  constructor
  · intro x y
    obtain ⟨h1, h2⟩ := hrel x y x
    unfold defect at h1 h2
    rw [hdxx, hs y x] at h1 h2
    rw [hd0xx, hs0 y x] at h1 h2
    constructor <;> linarith
  · intro x y z
    obtain ⟨h1, h2⟩ := hrel x y z
    have hnn : 0 ≤ defect d₀ x y z := by
      unfold defect; linarith [ht0 x y z]
    constructor
    · intro h
      rw [h] at h1
      have : defect d₀ x y z ≤ 0 := by
        by_contra hc
        push_neg at hc
        nlinarith
      linarith
    · intro h
      rw [h] at h1 h2
      linarith
