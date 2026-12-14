import Mathlib

/-!
# Regular polygon side lengths on hyperbolic surfaces

Source: https://mathoverflow.net/questions/136724 (2013).
Credit: @markbentzjr

The post considers decompositions of a closed hyperbolic surface of genus `g ≥ 2` into regular
hyperbolic polygons.  The `j`-th polygon has `μ j` sides, and the Gaussian–Bonnet theorem gives
the numerical constraint `n = (∑ μⱼ)/4 - 2g + 2`.  It asks whether the simultaneous minimum of
the side lengths, subject to a fixed total surface area, is achieved by a single right-angled
regular polygon.

Because the post's strict area inequalities make the parameter domain open, the statement below
uses the infimum of attainable perimeter sums.  It asserts the natural sharp optimization form of
the question: that infimum is the perimeter of one right-angled regular hyperbolic polygon with
`8g - 4` sides and area `2π(2g - 2)`.

## Formalization notes

* A regular hyperbolic `m`-gon of area `A` has interior angle
  `θ = π - 2π/m - A/m`.  Dividing the polygon into congruent right triangles gives a triangle
  with angle `π/m` at the center, angle `θ/2` at a polygon vertex, and opposite side equal to
  half the polygon side length `r/2`.
* For a hyperbolic right triangle, `cos(π/m) = cosh(r/2) sin(θ/2)`.  Since
  `sin(θ/2) = cos(π/m + A/(2m))`, this yields
  `r/2 = arcosh(cos(π/m) / cos(π/m + A/(2m)))`, the formula used below.
* `AdmissibleAreaVector` records positive polygon areas summing to the total surface area, with
  the strict upper bounds needed for existence of the corresponding regular polygons.
-/

namespace OMA.S_mo_136724

/-- The perimeter of a regular hyperbolic `m`-gon of area `A`, in curvature `-1`. -/
noncomputable def regularHyperbolicPolygonPerimeter (m : ℕ) (A : ℝ) : ℝ :=
  2 * (m : ℝ) * Real.arcosh
    (Real.cos (Real.pi / (m : ℝ)) /
      Real.cos (Real.pi / (m : ℝ) + A / (2 * (m : ℝ))))

/-- The genus-`g` closed hyperbolic surface area supplied by Gauss–Bonnet, `2π(2g - 2)`. -/
noncomputable def hyperbolicClosedSurfaceArea (g : ℕ) : ℝ :=
  2 * Real.pi * (2 * (g : ℝ) - 2)

/-- The numerical side-count relation `n = (∑ μⱼ)/4 - 2g + 2`, together with `g ≥ 2` and the
condition that every polygon has at least three sides. -/
def AdmissibleSideData {n : ℕ} (g : ℕ) (μ : Fin n → ℕ) : Prop :=
  2 ≤ g ∧ (∀ j, 3 ≤ μ j) ∧
    (n : ℝ) = (∑ j, (μ j : ℝ)) / 4 - 2 * (g : ℝ) + 2

/-- A positive vector of polygon areas with total `totalArea` and the strict area bound for a
regular hyperbolic `μⱼ`-gon in each coordinate. -/
def AdmissibleAreaVector {n : ℕ} (μ : Fin n → ℕ) (totalArea : ℝ) (α : Fin n → ℝ) : Prop :=
  (∀ j, 0 < α j ∧ α j < ((μ j : ℝ) - 2) * Real.pi) ∧
    (∑ j, α j) = totalArea

/-- The asserted area configuration is nonempty. -/
def HasAdmissibleAreaVector {n : ℕ} (μ : Fin n → ℕ) (totalArea : ℝ) : Prop :=
  ∃ α : Fin n → ℝ, AdmissibleAreaVector μ totalArea α

/-- The sum of the perimeters of regular polygons with side counts `μ` and areas `α`. -/
noncomputable def polygonPerimeterSum {n : ℕ} (μ : Fin n → ℕ) (α : Fin n → ℝ) : ℝ :=
  ∑ j, regularHyperbolicPolygonPerimeter (μ j) (α j)

/-- The infimum of attainable perimeter sums over positive area vectors with total area
`totalArea`. -/
noncomputable def perimeterInfimum {n : ℕ} (μ : Fin n → ℕ) (totalArea : ℝ) : ℝ :=
  sInf {p : ℝ | ∃ α : Fin n → ℝ,
    AdmissibleAreaVector μ totalArea α ∧ p = polygonPerimeterSum μ α}

/-- The perimeter of one right-angled regular hyperbolic `m`-gon whose area is the full genus-`g`
surface area.  Right-angled means interior angle `π/2`, hence `π - 2π/m - A/m = π/2`. -/
noncomputable def rightAngledRegularHyperbolicPolygonPerimeter (m : ℕ) (g : ℕ) : ℝ :=
  regularHyperbolicPolygonPerimeter m (hyperbolicClosedSurfaceArea g)

/-- Sharp infimum form of the post's optimization question. -/
def SingleRightAngledPolygonInfimumConjecture : Prop :=
  ∀ {n : ℕ} (g : ℕ) (μ : Fin n → ℕ),
    AdmissibleSideData g μ →
      HasAdmissibleAreaVector μ (hyperbolicClosedSurfaceArea g) →
        perimeterInfimum μ (hyperbolicClosedSurfaceArea g) =
          rightAngledRegularHyperbolicPolygonPerimeter (8 * g - 4) g

/-- Main formal statement of the question. -/
theorem main : SingleRightAngledPolygonInfimumConjecture := by
  sorry

end OMA.S_mo_136724
