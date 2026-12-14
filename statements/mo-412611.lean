import Mathlib

/-!
# Triangulations with discrete metrics and conformal equivalence

Source: https://mathoverflow.net/questions/412611
Asker: Andi Bauer
Credit: @evnsnclr

Does multiplying all edge lengths incident to one vertex by the same positive
factor preserve the conformal type of the surface obtained by gluing the
Euclidean triangles?

The opening sentence specifies edge lengths on a triangulation of a
two-dimensional manifold. We use the usual locally finite simplicial
triangulations of surfaces, specified by their triangular faces. We read
manifold as second-countable and without boundary, in keeping with the
question's use of conformal moduli space. The description of M(T) as flat off
the vertices calls for nondegenerate Euclidean triangles, so the edge lengths
are positive and the triangle inequalities strict. Both sets of lengths must
satisfy these conditions for both surfaces in the question to be defined.
The scaling is centered at a vertex of the triangulation, as specified in
the definition of S(v, α).

The flat charts of M(T) measure ordinary Euclidean distances within each
triangle. A conformal equivalence is a homeomorphism of the whole surface
that is holomorphic in suitable flat charts wherever both points are away
from the triangulation vertices. This uses the ordinary conformal type of
the cone surface in the question. At a vertex, a cone of total angle
θ has a conformal coordinate given by rescaling the polar angle and raising
the radius to the power 2π/θ. Isolated omitted points are removable in these
coordinates. The question specifies neither orientations nor marked vertices.
Charts may be reflected, and the homeomorphism may move vertices.

Not stated here: the flip paradox, which tests the central claim, and the
representation of conformal moduli by cone metrics, which provides context.

Numerical controls. On a 3-4-5 triangle, six pairs of barycentric points gave
the same squared distances by the edge-length formula and by Euclidean
coordinates. To test the flip argument with noncyclic initial quadrilaterals,
we used a 10-by-10 periodic triangulation with grid generators 1 and 1 + h·i.
All 200 individual edge updates from h = 1 to h = 1.0001 succeeded.
The check tested convexity of the
flipped quadrilaterals and strict triangle inequalities at every stage,
compared the other edge lengths before and after each update, and compared
the final lengths with those of the target flat torus. The squared shortest
period divided by area was 1 and approximately 0.99990001, respectively.
-/

namespace OMA.S_mo_412611

open scoped BigOperators

universe u

variable {V : Type u} [DecidableEq V]

def CoordinatesIn (t : Finset V) (p : V → ℝ) : Prop :=
  (∀ i ∈ t, 0 ≤ p i) ∧ (∀ i ∉ t, p i = 0) ∧ (∑ i ∈ t, p i) = 1

abbrev Realization (T : Set (Finset V)) :=
  {p : V → ℝ // ∃ t ∈ T, CoordinatesIn t p}

def IsSurfaceTriangulation (T : Set (Finset V)) : Prop :=
  (∀ t ∈ T, t.card = 3) ∧
  (∀ v : V, {t | t ∈ T ∧ v ∈ t}.Finite) ∧
  SecondCountableTopology (Realization T) ∧
  (∀ x : Realization T, ∃ c : OpenPartialHomeomorph (Realization T) ℂ, x ∈ c.source)

abbrev Edge (T : Set (Finset V)) :=
  {e : Finset V // e.card = 2 ∧ ∃ t ∈ T, e ⊆ t}

/-- The length indexed by its endpoints, with diagonal entries zero. -/
noncomputable def edgeLength {T : Set (Finset V)} (l : Edge T → ℝ) (i j : V) : ℝ := by
  classical
  exact if h : ({i, j} : Finset V).card = 2 ∧ ∃ t ∈ T, ({i, j} : Finset V) ⊆ t then
    l ⟨{i, j}, h⟩
  else 0

def IsDiscreteMetric {T : Set (Finset V)} (l : Edge T → ℝ) : Prop :=
  (∀ e, 0 < l e) ∧
  (∀ t ∈ T, ∀ i ∈ t, ∀ j ∈ t, ∀ k ∈ t, i ≠ j → j ≠ k → i ≠ k →
    edgeLength l i k < edgeLength l i j + edgeLength l j k)

def rescale {T : Set (Finset V)} (l : Edge T → ℝ) (v : V) (α : ℝ) (e : Edge T) : ℝ :=
  if v ∈ e.val then α * l e else l e

/-- The squared distance between barycentric points in a Euclidean face. -/
noncomputable def squaredFaceDist {T : Set (Finset V)} (l : Edge T → ℝ)
    (t : Finset V) (p q : V → ℝ) : ℝ :=
  -(∑ i ∈ t, ∑ j ∈ t, (p i - q i) * (p j - q j) * edgeLength l i j ^ 2) / 2

def IsVertex {T : Set (Finset V)} (x : Realization T) : Prop :=
  ∃ v : V, x.val v = 1

def IsFlatChart {T : Set (Finset V)} (l : Edge T → ℝ)
    (c : OpenPartialHomeomorph (Realization T) ℂ) : Prop :=
  (∀ x ∈ c.source, ¬ IsVertex x) ∧
  (∀ t ∈ T, ∀ x ∈ c.source, ∀ y ∈ c.source,
    CoordinatesIn t x.val → CoordinatesIn t y.val →
    dist (c x) (c y) ^ 2 = squaredFaceDist l t x.val y.val)

def ConformallyEquivalent {T : Set (Finset V)} (l m : Edge T → ℝ) : Prop :=
  ∃ f : Realization T ≃ₜ Realization T,
    ∀ x : Realization T, ¬ IsVertex x → ¬ IsVertex (f x) →
      ∃ c d : OpenPartialHomeomorph (Realization T) ℂ,
        IsFlatChart l c ∧ IsFlatChart m d ∧ x ∈ c.source ∧ f x ∈ d.source ∧
        DifferentiableOn ℂ (d ∘ f ∘ c.symm)
          (c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source))

theorem main :
    ∀ (T : Set (Finset V)), IsSurfaceTriangulation T →
      ∀ (l : Edge T → ℝ), IsDiscreteMetric l →
        ∀ (v : V), (∃ t ∈ T, v ∈ t) →
          ∀ (α : ℝ), 0 < α → IsDiscreteMetric (rescale l v α) →
            ConformallyEquivalent l (rescale l v α) := by
  sorry

end OMA.S_mo_412611
