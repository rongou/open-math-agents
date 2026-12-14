import Mathlib

/-!
# Regarding homology of fiber bundle

Source: https://mathoverflow.net/questions/416593
Asked by tota.

Let a smooth map between connected smooth manifolds restrict to a smooth fibre
bundle over each piece of a finite partition of its target into locally closed
submanifolds. If every restriction induces an isomorphism on integral singular
homology in every degree, does the map induce such an isomorphism?

The opening sentence uses smooth manifolds in the usual finite-dimensional real,
Hausdorff, second-countable, boundaryless sense. The sentence specifying locally
closed submanifolds uses embedded submanifolds of the target. In the same sentence,
the smooth fibre bundle condition means smooth local product diffeomorphisms
over the base with a fixed nonempty smooth model fibre for each restriction. The
restriction f⁻¹(Yᵢ) → Yᵢ in that sentence uses the preimage as an embedded
submanifold of X with its inherited smooth structure. The homology in the question
is ordinary, unreduced singular homology,
using the infinite cyclic coefficient group.

Controls: The cusp parametrized by t ↦ (t³,t²) has limiting secant line
equal to the vertical axis at the origin. Its projection onto that axis is
t ↦ t², which fails local injectivity, so the cusp fails the embedded
submanifold condition.
Connectedness excludes an empty target and hence a zero-piece cover.
With one piece, the restriction has the same homology map as the original map.
For two pieces, take the real projective blow-up of the plane with one point
of its exceptional circle removed, and take the product of the blow-down map
with the identity on the real line. The source is connected since its open
stratum is connected and dense. Over the axis given by the origin times
the line the map is a product bundle with fibre a punctured projective line,
which is contractible. The preimage of the axis is an open subset of the
zero section times the real line in the tautological line bundle model of the
blow-up. Off that axis the preimage is open and the map is a diffeomorphism.
The target strata have dimensions one and three. A circle around the origin in the open stratum projects
to the projective line with degree two, detecting nonzero source first homology,
whereas the target is contractible. An exact integer check of the eight compass
directions under the angle-doubling representation of the projective line
counted two copies of each oriented edge of the four-edge target circle.

Not stated here: The locally closed set variant in tota's comment
https://mathoverflow.net/questions/416593#comment1069604_416593
allows bases for which no meaning of smooth fibre bundle is specified. The comment
asking for the two-piece case is covered by the finite partition in the post.
-/

namespace OMA.S_mo_416593

open CategoryTheory Manifold Set
open scoped ContDiff Topology

universe u

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IntegralHomologyIso {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A, B)) : Prop :=
  ∀ n : ℕ, IsIso (((AlgebraicTopology.singularHomologyFunctor Ab.{u} n).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))).map (TopCat.ofHom p))

def SmoothFiberBundle {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a b : ℕ} [ChartedSpace (Euclidean a) A] [ChartedSpace (Euclidean b) B]
    (p : C(A, B)) : Prop :=
  ∃ (F : Type u) (d : ℕ) (t : TopologicalSpace F),
    letI := t
    ∃ c : ChartedSpace (Euclidean d) F,
      letI := c
      T2Space F ∧ SecondCountableTopology F ∧ Nonempty F ∧
        IsManifold (𝓘(ℝ, Euclidean d)) ∞ F ∧
        ∀ y : B, ∃ (U : TopologicalSpace.Opens B), y ∈ U ∧
          let V : TopologicalSpace.Opens A := ⟨p ⁻¹' (U : Set B), U.isOpen.preimage p.continuous⟩
          ∃ e : V ≃ₘ⟮𝓘(ℝ, Euclidean a), (𝓘(ℝ, Euclidean b)).prod (𝓘(ℝ, Euclidean d))⟯ U × F,
            ∀ x : V, ((e x).1 : B) = p (x : A)

def HasSmoothBundleRestriction {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {dx dy : ℕ} [ChartedSpace (Euclidean dx) X] [ChartedSpace (Euclidean dy) Y]
    (f : C(X, Y)) (s : Set Y) : Prop :=
  ∃ (a b : ℕ) (ca : ChartedSpace (Euclidean a) (f ⁻¹' s)) (cb : ChartedSpace (Euclidean b) s),
    letI := ca
    letI := cb
    IsManifold (𝓘(ℝ, Euclidean a)) ∞ (f ⁻¹' s) ∧
      IsManifold (𝓘(ℝ, Euclidean b)) ∞ s ∧
      IsSmoothEmbedding (𝓘(ℝ, Euclidean a)) (𝓘(ℝ, Euclidean dx)) ∞
        (Subtype.val : (f ⁻¹' s) → X) ∧
      IsSmoothEmbedding (𝓘(ℝ, Euclidean b)) (𝓘(ℝ, Euclidean dy)) ∞ (Subtype.val : s → Y) ∧
      SmoothFiberBundle (a := a) (b := b) (f.restrictPreimage s)

theorem main :
    ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] [ConnectedSpace Y] [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {dx dy : ℕ} [ChartedSpace (Euclidean dx) X] [ChartedSpace (Euclidean dy) Y]
    [IsManifold (𝓘(ℝ, Euclidean dx)) ∞ X] [IsManifold (𝓘(ℝ, Euclidean dy)) ∞ Y]
    (f : X → Y) (hf : ContMDiff (𝓘(ℝ, Euclidean dx)) (𝓘(ℝ, Euclidean dy)) ∞ f)
    (k : ℕ) (pieces : Fin k → Set Y) (hcover : ⋃ i, pieces i = univ)
    (hdisjoint : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (hlocallyClosed : ∀ i, IsLocallyClosed (pieces i))
    (hbundles : ∀ i, HasSmoothBundleRestriction (dx := dx) (dy := dy) ⟨f, hf.continuous⟩ (pieces i))
    (hhomology : ∀ i, IntegralHomologyIso ((⟨f, hf.continuous⟩ : C(X, Y)).restrictPreimage (pieces i))),
    IntegralHomologyIso ⟨f, hf.continuous⟩ := by
  sorry

end OMA.S_mo_416593
