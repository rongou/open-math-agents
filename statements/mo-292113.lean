import Mathlib

/-! Source: https://mathoverflow.net/questions/292113 -/

namespace OMA.S_mo_292113

open Set MeasureTheory
open scoped ENNReal

/-- The squared-radius ball cut by the unit cube, with unrestricted center. -/
def cut (n : ℕ) (s : ℝ) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | (∀ i, z i ∈ Icc 0 1) ∧ ∑ i, (z i - x i) ^ 2 ≤ s}

/-- Lebesgue volume of the cut ball. The squared-radius parameter can be negative in a slice. -/
noncomputable def cutVolume (n : ℕ) (s : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  volume (cut n s x)

/-- A one-dimensional slicing recurrence computes the volume of a ball intersected with the unit cube for every radius and center. -/
theorem main : (∀ (s : ℝ) (x : Fin 0 → ℝ), cutVolume 0 s x = if 0 ≤ s then 1 else 0) ∧
(∀ (n : ℕ) (s : ℝ) (x : Fin (n + 1) → ℝ),
    cutVolume (n + 1) s x =
      ∫⁻ t in Icc (0 : ℝ) 1, cutVolume n (s - (t - x 0) ^ 2) (Fin.tail x)) := by sorry

end OMA.S_mo_292113
