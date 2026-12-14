import Mathlib

/-!
# The negative-exponent criterion does not select the strong stable leaf

Source: https://mathoverflow.net/questions/315285

On the flat four-torus, take the product of the square of a symmetric
hyperbolic toral automorphism with the automorphism itself. Its two stable
eigenvalues are strictly ordered and both are less than one. Points on the
weak stable line accumulate at the origin and have strictly negative
distance exponents. Consequently no positive radius can give the proposed
description, even if the strong stable leaf is taken globally.

The quotient projection is certified below to give local Euclidean charts
with translation transitions. The displayed real lifts are therefore the
coordinate representatives of the maps and give the tangent splitting by
their constant linear parts.
-/

namespace OMA.S_mo_315285

open Filter Set
open scoped Topology

abbrev V := (ℝ × ℝ) × (ℝ × ℝ)
abbrev Torus := (UnitAddCircle × UnitAddCircle) × (UnitAddCircle × UnitAddCircle)

/-- The quotient map in the four coordinates. -/
def project (x : V) : Torus :=
  ((x.1.1, x.1.2), (x.2.1, x.2.2))

/-- The integer matrix with rows `(1, 1)` and `(1, 2)`, acting on any additive group. -/
def cat {G : Type*} [AddCommGroup G] (x : G × G) : G × G :=
  (x.1 + x.2, x.1 + x.2 + x.2)

/-- The inverse integer matrix, with rows `(2, -1)` and `(-1, 1)`. -/
def invCat {G : Type*} [AddCommGroup G] (x : G × G) : G × G :=
  (x.1 + x.1 - x.2, x.2 - x.1)

/-- The product with the faster block in the first torus. -/
def dynamics {G : Type*} [AddCommGroup G] (x : (G × G) × (G × G)) :
    (G × G) × (G × G) :=
  (cat (cat x.1), cat x.2)

/-- The inverse on both the universal cover and the quotient. -/
def inverse {G : Type*} [AddCommGroup G] (x : (G × G) × (G × G)) :
    (G × G) × (G × G) :=
  (invCat (invCat x.1), invCat x.2)

noncomputable def stable : ℝ := (3 - Real.sqrt 5) / 2

noncomputable def unstable : ℝ := (3 + Real.sqrt 5) / 2

/-- A vector on the eigenline corresponding to the indicated root. -/
def eigenline (root t : ℝ) : ℝ × ℝ := (t, (root - 1) * t)

/-- Coordinates in the strong, weak, and two unstable eigendirections. -/
noncomputable def eigencoords (x : V) : V :=
  (eigenline stable x.1.1 + eigenline unstable x.2.1,
   eigenline stable x.1.2 + eigenline unstable x.2.2)

/-- The global strong stable leaf of the origin in the affine torus. -/
noncomputable def strongLeaf : Set Torus :=
  range fun t : ℝ => project (eigenline stable t, 0)

/-- The distance-exponent condition, with the base point included by convention. -/
def hasNegativeRate (q : Torus) : Prop :=
  q = 0 ∨ ∃ e : ℝ, e < 0 ∧
    Tendsto (fun n : ℕ => Real.log (dist ((dynamics^[n]) q) ((dynamics^[n]) 0)) / n)
      atTop (𝓝 e)

theorem main :
    IsCompact (Set.univ : Set Torus) ∧
    Function.Surjective project ∧ IsOpenMap project ∧
    (∀ x y : V, dist x y < 1 / 2 → dist (project x) (project y) = dist x y) ∧
    (∀ x y : V, project x = project y → ∀ z, project (z + (y - x)) = project z) ∧
    ContDiff ℝ 2 (dynamics : V → V) ∧ ContDiff ℝ 2 (inverse : V → V) ∧
    Function.LeftInverse (inverse : Torus → Torus) dynamics ∧
    Function.RightInverse (inverse : Torus → Torus) dynamics ∧
    (∀ x : V, project (dynamics x) = dynamics (project x)) ∧
    (∀ x : V, project (inverse x) = inverse (project x)) ∧
    Function.Bijective eigencoords ∧
    (∀ x : V, dynamics (eigencoords x) =
      eigencoords ((stable ^ 2 * x.1.1, stable * x.1.2),
        (unstable ^ 2 * x.2.1, unstable * x.2.2))) ∧
    (0 < stable ^ 2 ∧ stable ^ 2 < stable ∧ stable < 1 ∧
      1 < unstable ∧ unstable < unstable ^ 2) ∧
    ¬ ∃ r : Torus → ℝ, Measurable r ∧ (∀ p, 0 < r p) ∧
      {q | dist q 0 < r 0 ∧ hasNegativeRate q} ⊆ strongLeaf := by
  sorry

end OMA.S_mo_315285
