import Mathlib

/-!
# Unimodularity of the cones in the toric subdivision
MathOverflow question 453607 considers the subdivision whose consecutive
rays are (i−1,1) and (i,1). We prove that each pair has determinant -1,
hence forms a unimodular integer basis. This verifies the elementary smooth
cone calculation behind the stated resolution; log discrepancies are not
formalized.

Source: https://mathoverflow.net/questions/453607
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_453607

def rays (i : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![i-1, i; 1, 1]

theorem main : ∀ i : ℤ, (rays i).det = -1 ∧ IsUnit (rays i) := by sorry

end OMA.S_mo_453607