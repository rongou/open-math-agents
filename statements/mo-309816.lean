import Mathlib

/-!
# Confusion over dentability and denting points

Source: https://mathoverflow.net/questions/309816
Asked by Theo Bendit.
Credit: @evnsnclr
-/

namespace OMA.S_mo_309816

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed cut of a set by a continuous real-linear functional. -/
def slice (A : Set E) (f : E →L[ℝ] ℝ) (a : ℝ) : Set E :=
  {x ∈ A | a ≤ f x}

/-- A set is dentable if it admits cuts of arbitrarily small norm diameter
with a point strictly above the cutoff. -/
def Dentable (A : Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (f : E →L[ℝ] ℝ) (a : ℝ), (∃ y ∈ A, a < f y) ∧ Metric.diam (slice A f a) < ε

/-- The points lying in slices of arbitrarily small norm diameter. -/
def dentingPoints (A : Set E) : Set E :=
  {x | ∀ ε : ℝ, 0 < ε →
    ∃ (f : E →L[ℝ] ℝ) (a : ℝ),
      (∃ y ∈ A, a < f y) ∧ x ∈ slice A f a ∧ Metric.diam (slice A f a) < ε}

/--
This is Theo Bendit's first question at https://mathoverflow.net/questions/309816.
If every closed nonempty subset of a closed bounded nonempty convex set in a Banach
space is dentable, then the set is the closed convex hull of its denting points.

The opening sentence places the question in Banach spaces. We use real scalars,
as appropriate for the real inequalities defining slices and for convexity.
For a complex Banach space the same convention uses its underlying real space.
Closure, boundedness and diameter use the norm topology and metric.
The proposed construction calls its slices nested closed sets, so we use closed
half-space cuts with the cutoff strictly below a value on the set. We allow the
zero functional, which gives the whole set as a slice when the cutoff is negative
and includes the singleton case even in the zero space.
The paragraph introducing the Radon–Nikodym property quantifies over every
closed nonempty subset of the given set. The hypothesis uses this condition
directly and applies the small-slice definition to those subsets.

Not stated here: the request to repair the nested-slice proof concerns the proof
method. The comments also ask for a comparison with strongly exposed points,
which is a separate question.

Dirk Werner confirms the implication in
https://mathoverflow.net/questions/309816#comment772020_309816.

Controls: Exact rational checks compared slice diameters with four positive
tolerances for a singleton and for the endpoints of the real interval [0, 1].
For the points 1/4, 1/2 and 3/4 we compared the minimum widths of slices
containing them for each sign of the functional with the lower bound 1/4.
Sampled convex combinations of the two endpoints gave the expected interval points.
-/
theorem main :
    ∀ [CompleteSpace E], ∀ C : Set E,
      IsClosed C → Bornology.IsBounded C → C.Nonempty → Convex ℝ C →
      (∀ A : Set E, A ⊆ C → IsClosed A → A.Nonempty → Dentable A) →
      C = closedConvexHull ℝ (dentingPoints C) := by
  sorry

end OMA.S_mo_309816
