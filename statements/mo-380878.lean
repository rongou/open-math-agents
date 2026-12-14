import Mathlib

/-!
# A locally rigid bar framework that is not infinitesimally rigid

Source: https://mathoverflow.net/questions/380878 (Infinitesimal rigidity vs local rigidity of
isometrically immersed riemannian manifolds), comment by Moishe Kohan: the claim (made in the
first version of the question) that local rigidity of bar frameworks is equivalent to
infinitesimal rigidity is false; only infinitesimal rigidity implies local rigidity. The asker
agreed and corrected the question.

This file states a counterexample to the implication local rigidity ⇒ infinitesimal rigidity:
the triangle bar framework (all three bars, the complete graph on `Fin 3`) in the plane at the
collinear configuration `p₀ = (0,0)`, `p₁ = (1,0)`, `p₂ = (2,0)`.

Conventions (Asimow and Roth): the plane is `EuclideanSpace ℝ (Fin 2)`. A framework `p` is
locally rigid if every configuration `q` near `p` with the same bar lengths is congruent to `p`,
i.e. has the same distances between all pairs of vertices. An infinitesimal motion is
`v : Fin 3 → ℝ²` with `⟪pᵢ - pⱼ, vᵢ - vⱼ⟫ = 0` for every bar; it is trivial if `vᵢ = A pᵢ + b`
with `A` skew-symmetric. In the plane every skew-symmetric `A` is `a • J` with `J (x, y) = (-y, x)`,
so the trivial motions are `vᵢ = a • J pᵢ + b`. Infinitesimally rigid means every infinitesimal
motion is trivial.

Credit: @yhay81

Not stated: the true implication infinitesimal rigidity ⇒ local rigidity, Gluck's theorem for
generic frameworks, and the question's main problem about isometric immersions.
-/

namespace OMA.S_mo_380878

/-- The collinear configuration `(0,0), (1,0), (2,0)`. -/
noncomputable def p : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[2, 0]]

/-- Rotation by a right angle, `J (x, y) = (-y, x)`. -/
noncomputable def J (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-x 1, x 0]

theorem main :
    -- local rigidity: the bars are all pairs `i ≠ j`
    (∃ ε > 0, ∀ q : Fin 3 → EuclideanSpace ℝ (Fin 2), (∀ i, dist (q i) (p i) < ε) →
      (∀ i j, i ≠ j → dist (q i) (q j) = dist (p i) (p j)) →
      ∀ i j, dist (q i) (q j) = dist (p i) (p j)) ∧
    -- an infinitesimal motion that is not trivial
    (∃ v : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i j, i ≠ j → inner ℝ (p i - p j) (v i - v j) = 0) ∧
      ¬ ∃ (a : ℝ) (b : EuclideanSpace ℝ (Fin 2)), ∀ i, v i = a • J (p i) + b) := by
  sorry

end OMA.S_mo_380878
