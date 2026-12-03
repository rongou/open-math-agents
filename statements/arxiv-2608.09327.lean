import Mathlib

/-!
# Convexity of the relativistic Euler admissible set

Linfeng Xu and Kailiang Wu, *Fully discrete multi-entropy-stable bound-preserving
high-order schemes for relativistic Euler equations*, Section 2.2.
https://arxiv.org/abs/2608.09327

In conservative variables, the density must be positive and the energy must
exceed the Euclidean norm of the density and momentum taken together.
The paper proves that the energy margin is concave and the admissible set is
open and convex. The momentum has d coordinates and the extra coordinate is D.
-/

namespace OMA.S_arxiv_2608_09327

noncomputable def margin {d : ℕ} (U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ) : ℝ :=
  U.2 - ‖U.1‖

def admissible (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :=
  {U | 0 < U.1 0 ∧ 0 < margin U}

theorem main : ∀ d : ℕ,
    ConcaveOn ℝ Set.univ (margin (d := d)) ∧
      IsOpen (admissible d) ∧ Convex ℝ (admissible d) := by
  sorry

end OMA.S_arxiv_2608_09327
