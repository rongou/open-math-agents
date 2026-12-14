import Mathlib

/-!
# Rolling width functions

Source: https://mathoverflow.net/questions/291143

The complex plane carries its Euclidean metric. A pose is indexed by the angle of its
outward contact normal. The rolling distance is the total Euclidean variation of the
support point up to that pose. A corner may persist as the contact point over an interval
of angles, so a width profile must assign a common height to every pose at that distance.

The criterion uses two scalar functions on the circle, giving the normal and tangential
coordinates of each contact point. Besides the support inequalities, each contact is
uniformly isolated from points whose projections approach its supporting line.
The length and width are computed from these scalar data. The sufficiency proof recovers
a strictly convex body as the closed convex hull of the reconstructed points.
-/

namespace OMA.S_mo_291143

open Set
open scoped ENNReal

noncomputable section

/-- Signed orthogonal projection onto the line with direction `u` for a unit `u`. -/
def projection (u z : ℂ) : ℝ :=
  u.re * z.re + u.im * z.im

/-- The point with coordinates `h u` and `k u` in the frame `u, i u`. -/
def contact (h k : Circle → ℝ) (u : Circle) : ℂ :=
  (h u : ℂ) * (u : ℂ) + (k u : ℂ) * (Complex.I * (u : ℂ))

/-- Accumulated Euclidean arclength as the supporting normal turns. -/
def arc (p : Circle → ℂ) (t : ℝ) : ℝ≥0∞ :=
  eVariationOn (fun a => p (Circle.exp a)) (Icc 0 t)

/-- The data specify a perimeter-one roll and give its height at every pose. -/
def Profile (f : ℝ → ℝ) (p : Circle → ℂ) : Prop :=
  arc p (2 * Real.pi) = 1 ∧
  SurjOn (fun t => (arc p t).toReal) (Icc 0 (2 * Real.pi)) (Icc 0 1) ∧
  ∀ t ∈ Icc 0 (2 * Real.pi),
    f (arc p t).toReal =
      projection (Circle.exp t) (p (Circle.exp t)) +
        projection (Circle.exp (t + Real.pi))
          (p (Circle.exp (t + Real.pi)))

/-- Geometric realization by contact poses of a compact strictly convex planar body. -/
def Realized (f : ℝ → ℝ) : Prop :=
  ∃ (K : Set ℂ) (p : Circle → ℂ),
    IsCompact K ∧ StrictConvex ℝ K ∧ (interior K).Nonempty ∧
    (∀ u, p u ∈ K ∧ ∀ z ∈ K, projection u z ≤ projection u (p u)) ∧ Profile f p

/-- A criterion expressed only in scalar data on the unit circle. -/
def ScalarCriterion (f : ℝ → ℝ) : Prop :=
  ∃ h k : Circle → ℝ,
    (∃ M : ℝ, 0 ≤ M ∧ ∀ u, ‖contact h k u‖ ≤ M) ∧
    (∃ (c : ℂ) (r : ℝ), 0 < r ∧ ∀ u : Circle, projection u c + r ≤ h u) ∧
    (∀ u v : Circle, projection u (contact h k v) ≤ h u) ∧
    (∀ (u : Circle) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Circle,
      ‖contact h k v - contact h k u‖ ≤ ε + C * (h u - projection u (contact h k v))) ∧
    arc (contact h k) (2 * Real.pi) = 1 ∧
    SurjOn (fun t => (arc (contact h k) t).toReal) (Icc 0 (2 * Real.pi)) (Icc 0 1) ∧
    (∀ t ∈ Icc 0 (2 * Real.pi),
      f (arc (contact h k) t).toReal = h (Circle.exp t) + h (Circle.exp (t + Real.pi)))

theorem main : ∀ f : ℝ → ℝ,
    (Realized f ↔ ScalarCriterion f) ∧
    (Realized f → ∀ x ∈ Icc (0 : ℝ) 1,
      ∃ y ∈ Icc (0 : ℝ) 1, x ≠ y ∧ f x = f y) := by sorry

end
end OMA.S_mo_291143
