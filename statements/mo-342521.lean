import Mathlib
/-! # Local complete intersection on a smooth variety
https://mathoverflow.net/questions/342521

Test the proposed implication on smooth graph surfaces in affine five-space
(and hence on the affine chart of the quadratic Veronese embedding). A tangent
plane is cut out on the graph by the three Taylor remainders. At an isolated
intersection its expected number of local generators is two. The matrix
identity is generation by two elements in the local ring, with denominators
cleared: the two generators are combinations of the original three.
-/
namespace OMA.S_mo_342521
open MvPolynomial
abbrev R := MvPolynomial (Fin 2) ℂ
noncomputable def rems (f : Fin 3 → R) (p : Fin 2 → ℂ) (i : Fin 3) : R :=
  f i - C (eval p (f i)) - ∑ j, C (eval p (pderiv j (f i))) * (X j - C (p j))
theorem main : ∀ f : Fin 3 → R,
  (∀ p q : Fin 2 → ℂ, (∀ i, eval q (rems f p i) = 0) → q = p) →
  ∃ (p : Fin 2 → ℂ) (d : R) (A : Matrix (Fin 3) (Fin 2) R) (B : Matrix (Fin 2) (Fin 3) R),
    eval p d ≠ 0 ∧ ∀ i, d * rems f p i = ∑ j, (A * B) i j * rems f p j := by sorry
end OMA.S_mo_342521
