import Mathlib
/-! # Classification of coregular spaces
https://mathoverflow.net/questions/284800

Use the split reductive torus Gₘ² acting diagonally on four coordinates with
weights (1,0), (-9,0), (0,1), (0,-14). Fixedness is written coefficientwise,
with the negative powers cleared. -/
namespace OMA.S_mo_284800
open MvPolynomial
abbrev P := MvPolynomial (Fin 4) ℂ
def fixed (p : P) : Prop := ∀ (a b : ℂˣ) (d : Fin 4 →₀ ℕ),
  (a : ℂ) ^ d 0 * (b : ℂ) ^ d 2 * coeff d p =
  (a : ℂ) ^ (9 * d 1) * (b : ℂ) ^ (14 * d 3) * coeff d p
theorem main : ∃ (u v : P), u.IsHomogeneous 10 ∧ v.IsHomogeneous 15 ∧
  u.totalDegree = 10 ∧ v.totalDegree = 15 ∧
  ∀ p : P, fixed p ↔ ∃! q : MvPolynomial (Fin 2) ℂ, aeval ![u,v] q = p := by sorry
end OMA.S_mo_284800
