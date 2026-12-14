import Mathlib

/-!
# The common hyperbolic translation in Proposition 1.10

Source: https://mathoverflow.net/questions/414060
Asker: T566y65tt
Credit: @evnsnclr

The first question asks for a hyperbolic deck isometry that translates both
chosen lifts of the disjoint, freely homotopic essential simple closed curves.

The quoted proof assumes negative Euler characteristic and chooses lifts in
the hyperbolic plane with the same ideal endpoints. We use the complete
finite-area hyperbolic metric with geodesic boundary from Farb and Margalit,
§1.1.3. Its universal cover is the upper half-plane or a domain bounded by
geodesics in it. We use closed half-planes to describe this domain, allowing
the empty family of walls for a surface without boundary. Each wall is the
inverse image of the imaginary axis by an orientation-preserving Möbius map.
Finite area is expressed by the area of a measurable set of fiber representatives.
The answer to Question 1 identifies the desired map with a deck transformation
of the oriented surface. The cover has fibers equal to the orbits of its
Möbius deck transformations. We use determinant-one real matrices for their
actions, so matrices differing by sign induce the same isometry. The matrix
discriminant is positive exactly when the induced isometry is hyperbolic.
Answer: https://mathoverflow.net/a/461698

Following the quoted proposition and §1.2.1, simple closed curves are circle
embeddings. Essential curves cannot be freely homotoped to a point, into the
boundary, or into a closed punctured-disk neighborhood. The surface boundary
is the image of the frontier of the covering domain. The phrase ‘in a surface
S’ in the quoted proposition uses the convention of §1.1.1: remove finitely
many interior points from a compact connected oriented surface. Its boundary
is therefore compact. The proof has already made the curves disjoint before
choosing their lifts. A lift is parametrized
on the real line using the period-one circle quotient, as in §1.2.1. Its ideal
endpoints are limits at the two ends in the one-point compactification of
the complex plane. The shared pair of endpoints is unordered. Translation
means a nonzero constant shift of the lift parameter.

Controls: At dilation factors 2, 4, and 9, compared the diagonal matrix
action on two rays with the parameter shifted by one at −3, 0, and 2.5.
Checked determinant one and positive discriminant in each case. For the
parabolic map z ↦ z + 1, checked zero discriminant and sampled both ends of
the horizontal orbit tending to infinity. These checks concern the action
on the upper half-plane.

Not stated here: The annulus quotient and single-sheeted boundary map are the
second and third questions. The isotopy equivalence is the quoted proposition
in which the three questions arise.
-/

namespace OMA.S_mo_414060

open scoped UpperHalfPlane MatrixGroups
open Filter MeasureTheory Set Topology

abbrev Curve (S : Type*) [TopologicalSpace S] := C(AddCircle (1 : ℝ), S)

def GeodesicDomain (D : Set ℍ) : Prop :=
  (interior D).Nonempty ∧
    ∃ walls : Set (SL(2, ℝ)),
      D = {z | ∀ g ∈ walls, 0 ≤ (g • z).re} ∧
      LocallyFinite (fun g : walls ↦ {z : ℍ | (g.val • z).re = 0}) ∧
      walls.Pairwise (fun g h ↦ Disjoint {z : ℍ | (g • z).re = 0} {z | (h • z).re = 0})

def IsDeck {S : Type*} {D : Set ℍ} (p : D → S) (g : SL(2, ℝ)) : Prop :=
  (fun z : ℍ ↦ g • z) '' D = D ∧
    ∀ x y : D, g • x.val = y.val → p x = p y

structure HyperbolicCover {S : Type*} [TopologicalSpace S] {D : Set ℍ}
    (p : D → S) : Prop where
  domain : GeodesicDomain D
  covering : IsCoveringMap p
  onto : Function.Surjective p
  fiber_orbits : ∀ x y : D, p x = p y →
    ∃ g : SL(2, ℝ), IsDeck p g ∧ g • x.val = y.val
  finite_area : ∃ F : Set D,
    MeasurableSet (Subtype.val '' F : Set ℍ) ∧
    volume (Subtype.val '' F : Set ℍ) < ⊤ ∧ Set.BijOn p F univ
  compact_boundary : IsCompact (p '' {x : D | x.val ∈ frontier D})

def Essential {S : Type*} [TopologicalSpace S] (boundary : Set S)
    (α : Curve S) : Prop :=
  (∀ s : S, ¬ α.Homotopic (ContinuousMap.const _ s)) ∧
  (∀ β : Curve S, range β ⊆ boundary → ¬ α.Homotopic β) ∧
  (∀ V : Set S, IsClosed V →
    Nonempty (V ≃ₜ (Metric.closedBall (0 : ℂ) 1 \ {0} : Set ℂ)) →
    ∀ β : Curve S, range β ⊆ V → ¬ α.Homotopic β)

def Lifts {S : Type*} [TopologicalSpace S] {D : Set ℍ} (p : D → S)
    (α : Curve S) (a : C(ℝ, D)) : Prop :=
  ∀ t : ℝ, p (a t) = α (t : AddCircle (1 : ℝ))

def IdealPoint (u : OnePoint ℝ) : OnePoint ℂ :=
  OnePoint.map Complex.ofReal u

def HasEnds {D : Set ℍ} (a : C(ℝ, D)) (u v : OnePoint ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ (((a t).val : ℂ) : OnePoint ℂ)) atBot (𝓝 (IdealPoint u)) ∧
  Tendsto (fun t : ℝ ↦ (((a t).val : ℂ) : OnePoint ℂ)) atTop (𝓝 (IdealPoint v))

def Translates {D : Set ℍ} (g : SL(2, ℝ)) (a : C(ℝ, D)) : Prop :=
  ∃ s : ℝ, s ≠ 0 ∧ ∀ t : ℝ, g • (a t).val = (a (t + s)).val

theorem main : ∀ {S : Type*} [TopologicalSpace S] [T2Space S]
    {D : Set ℍ} (p : D → S) (hp : HyperbolicCover p)
    (α β : Curve S) (hα : IsEmbedding α) (hβ : IsEmbedding β)
    (eα : Essential (p '' {x : D | x.val ∈ frontier D}) α)
    (eβ : Essential (p '' {x : D | x.val ∈ frontier D}) β)
    (homotopic : α.Homotopic β) (disjoint : Disjoint (range α) (range β))
    (a b : C(ℝ, D)) (ha : Lifts p α a) (hb : Lifts p β b)
    (u v : OnePoint ℝ) (huv : u ≠ v) (ends_a : HasEnds a u v)
    (ends_b : HasEnds b u v ∨ HasEnds b v u),
    ∃ g : SL(2, ℝ), (g.val : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic ∧
      IsDeck p g ∧ Translates g a ∧ Translates g b := by
  sorry

end OMA.S_mo_414060
