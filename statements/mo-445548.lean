import Mathlib
/-! # Can distinct meridians commute in a knot group?
https://mathoverflow.net/questions/445548

Concrete hyperbolic example: the figure-eight knot, the closure of the braid
(σ₁ σ₂⁻¹)², with one Reidemeister-I curl in the first closure strand.
Number the braid's horizontal slices from top to bottom. The arc labels
at the slices (left to right) are 012, 302, 321, 431, 412. The curl
on the closure takes incoming label 4 to outgoing label 0 with overpass 4.
Negative crossings are encoded by reversing the under-arc pair.
-/
namespace OMA.S_mo_445548
abbrev x (i : Fin 5) := FreeGroup.of i
def crossing (i o j : Fin 5) := x o * x i * (x o)⁻¹ * (x j)⁻¹
def figureEightWithCurl : Set (FreeGroup (Fin 5)) :=
  {crossing 1 0 3, crossing 1 2 0, crossing 2 3 4, crossing 2 1 3, crossing 4 4 0}
abbrev mer (i : Fin 5) := PresentedGroup.of (rels := figureEightWithCurl) i
abbrev killed (a b : PresentedGroup figureEightWithCurl) :=
  Subgroup.normalClosure ({a * b * a⁻¹ * b⁻¹} : Set (PresentedGroup figureEightWithCurl))
theorem main : ∃ i j : Fin 5, i ≠ j ∧ crossing i i j ∈ figureEightWithCurl ∧
  Function.Injective (QuotientGroup.mk' (killed (mer i) (mer j))) := by sorry
end OMA.S_mo_445548
