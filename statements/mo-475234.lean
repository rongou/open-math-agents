import Mathlib

/-!
# The number of facets of a cyclic polytope

Source: https://mathoverflow.net/questions/475234
Credit: MathOverflow question 475234 (“What's the number of facets of a d-dimensional cyclic
polytope?”).

The asker's definitions: a face of a convex polytope `P` is `P` itself, or a subset of `P` of the
form `P ∩ h`, where `h` is a hyperplane such that `P` is fully contained in one of the closed
half-spaces determined by `h`. A face of dimension `j` is a `j`-face (the empty set has dimension
`-1`), and the `(d - 1)`-faces of a `d`-dimensional polytope are its facets. The curve
`γ = {(t, t², …, t^d) | t ∈ ℝ}` in `ℝ^d` is the moment curve, and the convex hull of finitely many
points on the moment curve is a cyclic polytope.

The question: how can one prove that the number of facets of a `d`-dimensional cyclic polytope
with `n` vertices (`n ≥ d + 1`) is
`C(n - ⌊d/2⌋, ⌊d/2⌋) + C(n - ⌊d/2⌋ - 1, ⌊d/2⌋ - 1)` for `d` even and
`2 · C(n - ⌊d/2⌋ - 1, ⌊d/2⌋)` for `d` odd?

Formalization notes:
* Points of `ℝ^d` are functions `Fin d → ℝ`; coordinate `k` of `momentCurve d t` is `t ^ (k + 1)`.
* The polytope is the convex hull of the `n` distinct points `γ(t i)` (`t` injective); for
  `n ≥ d + 1` it is `d`-dimensional and these points are its vertices.
* A facet is a set `F = P ∩ {x | ℓ x = c}` for a nonzero linear functional `ℓ` with
  `P ⊆ {x | ℓ x ≤ c}` (every closed half-space has this form, replacing `(ℓ, c)` by `(-ℓ, -c)`
  if needed), which is nonempty and has dimension `d - 1`, i.e. its affine span has direction of
  dimension `d - 1`. Distinct facets are counted as distinct sets.
-/

namespace OMA.S_mo_475234

/-- The moment curve `t ↦ (t, t², …, t^d)` in `ℝ^d`. -/
def momentCurve (d : ℕ) (t : ℝ) : Fin d → ℝ := fun k => t ^ (k.val + 1)

/-- The cyclic polytope: the convex hull of the points `γ(t i)` of the moment curve. -/
def cyclicPolytope (d n : ℕ) (t : Fin n → ℝ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range fun i => momentCurve d (t i))

/-- `F` is a facet of the `d`-dimensional polytope `P`: `F = P ∩ h` for a hyperplane
`h = {ℓ = c}` (`ℓ ≠ 0`) with `P` contained in the closed half-space `{ℓ ≤ c}`, and `F` is
nonempty of dimension `d - 1`. -/
def IsFacet (d : ℕ) (P F : Set (Fin d → ℝ)) : Prop :=
  (∃ (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), ℓ ≠ 0 ∧ (∀ x ∈ P, ℓ x ≤ c) ∧ F = P ∩ {x | ℓ x = c}) ∧
    F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = d - 1

/-- MathOverflow 475234: a `d`-dimensional cyclic polytope with `n ≥ d + 1` vertices has
`C(n - m, m) + C(n - m - 1, m - 1)` facets if `d = 2m` is even and `2 · C(n - m - 1, m)` facets
if `d = 2m + 1` is odd. -/
theorem main : ∀ (d n : ℕ) (t : Fin n → ℝ), 1 ≤ d → d + 1 ≤ n → Function.Injective t →
    {F : Set (Fin d → ℝ) | IsFacet d (cyclicPolytope d n t) F}.ncard =
      if Even d then (n - d / 2).choose (d / 2) + (n - d / 2 - 1).choose (d / 2 - 1)
      else 2 * (n - d / 2 - 1).choose (d / 2) := by
  sorry

end OMA.S_mo_475234
