import Mathlib

/-!
# Retriangulating manifolds via triangulations of low local complexity

Source: https://mathoverflow.net/questions/379771
Credit: @yuka30240

The fixed PL manifold is represented by one finite simplicial model. A triangulation is
marked by a PL homeomorphism to that model. Isotopy is ambient PL isotopy of the images
of the simplices; abstract simplicial isomorphism alone is not used to identify vertices
of the Pachner graph.
-/

namespace OMA.S_mo_379771

open Set

/-- A finite abstract simplicial complex, with its vertices labelled by natural numbers.
As in `PreAbstractSimplicialComplex`, the empty face is left out of the face set. -/
structure Complex extends PreAbstractSimplicialComplex ℕ where
  finite_faces : faces.Finite

abbrev Coord := ℕ → ℝ

/-- The simplex on the standard basis vectors indexed by a face. -/
def simplex (s : Finset ℕ) : Set Coord :=
  convexHull ℝ ((fun i : ℕ => Pi.single i (1 : ℝ)) '' (s : Set ℕ))

def realize (faces : Set (Finset ℕ)) : Set Coord :=
  ⋃ s ∈ faces, simplex s

/-- A map on a compact polyhedron is PL if it is affine on each polytope of a finite
cover of the domain. Such a cover can be refined to a common simplicial subdivision. -/
def IsPL {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {X : Set E} {Y : Set F} (f : X → Y) : Prop :=
  ∃ pieces : Finset (Finset E),
    (∀ p ∈ pieces, convexHull ℝ (p : Set E) ⊆ X ∧
      ∃ a : E →ᵃ[ℝ] F, ∀ x : X, (x : E) ∈ convexHull ℝ (p : Set E) →
        (f x : F) = a (x : E)) ∧
    ∀ x : X, ∃ p ∈ pieces, (x : E) ∈ convexHull ℝ (p : Set E)

structure PLHomeomorph {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] (X : Set E) (Y : Set F) where
  homeomorph : X ≃ₜ Y
  isPL : IsPL homeomorph
  symm_isPL : IsPL homeomorph.symm

def link (K : Complex) (s : Finset ℕ) : Set (Finset ℕ) :=
  {t | t.Nonempty ∧ Disjoint s t ∧ s ∪ t ∈ K.faces}

def boundary (s : Finset ℕ) : Set (Finset ℕ) :=
  {t | t.Nonempty ∧ t ⊂ s}

/-- A pure `n`-complex whose nonempty face links are PL spheres of the appropriate
dimensions, with connected realization. The boundary of a one-vertex simplex has
empty realization, as required for the link of a maximal face. -/
def ClosedConnectedPL (n : ℕ) (M : Complex) : Prop :=
  IsConnected (realize M.faces) ∧
    (∀ s ∈ M.faces, ∃ t ∈ M.faces, s ⊆ t ∧ t.card = n + 1) ∧
    ∀ s ∈ M.faces, Nonempty
      (PLHomeomorph (realize (link M s))
        (realize (boundary (Finset.range (n + 2 - s.card)))))

structure MarkedTriangulation (M : Complex) where
  complex : Complex
  marking : PLHomeomorph (realize complex.faces) (realize M.faces)

/-- The geometric simplices of a marked triangulation, as subsets of the fixed manifold. -/
def simplexImages {M : Complex} (T : MarkedTriangulation M) : Set (Set (realize M.faces)) :=
  (fun s => T.marking.homeomorph '' {x | (x : Coord) ∈ simplex s}) '' T.complex.faces

def cylinder (M : Complex) : Set (Coord × ℝ) :=
  (realize M.faces) ×ˢ Icc 0 1

def cylinderTop {M : Complex} (x : realize M.faces) : cylinder M :=
  ⟨((x : Coord), 1), x.property, le_trans zero_le_one le_rfl, le_rfl⟩

/-- A level-preserving PL homeomorphism of the cylinder supplies the ambient isotopy.
The endpoint has to carry the whole collection of simplices, not just the vertex set. -/
def Isotopic {M : Complex} (T U : MarkedTriangulation M) : Prop :=
  ∃ H : PLHomeomorph (cylinder M) (cylinder M),
    (∀ p : cylinder M, (H.homeomorph p).val.2 = p.val.2) ∧
    (∀ p : cylinder M, p.val.2 = 0 → H.homeomorph p = p) ∧
    (fun s : Set (realize M.faces) =>
      (fun x : realize M.faces =>
        let y := H.homeomorph (cylinderTop x)
        (⟨y.val.1, y.property.1⟩ : realize M.faces)) '' s) '' simplexImages T = simplexImages U

/-- Replace `a * ∂b` by `∂a * b`. The marking is unchanged on the subcomplex of
faces not containing `a`, including the boundary of the replaced ball. -/
def BistellarMove {M : Complex} (n : ℕ) (T U : MarkedTriangulation M) : Prop :=
  ∃ a b : Finset ℕ,
    a ∈ T.complex.faces ∧ b.Nonempty ∧ b ∉ T.complex.faces ∧ Disjoint a b ∧
    a.card + b.card = n + 2 ∧ link T.complex a = boundary b ∧
    U.complex.faces = {s | s ∈ T.complex.faces ∧ ¬ a ⊆ s} ∪
      {s | s.Nonempty ∧ s ⊆ a ∪ b ∧ ¬ a ⊆ s} ∧
    ∀ (x : realize T.complex.faces) (y : realize U.complex.faces),
      (x : Coord) = (y : Coord) →
      (∃ s ∈ T.complex.faces, ¬ a ⊆ s ∧ (x : Coord) ∈ simplex s) →
      T.marking.homeomorph x = U.marking.homeomorph y

def LocalBound {M : Complex} (n L : ℕ) (T : MarkedTriangulation M) : Prop :=
  ∀ v : ℕ, {s ∈ T.complex.faces | s.card = n + 1 ∧ v ∈ s}.ncard ≤ L

/-- Work with representatives of the isotopy classes. Isotopy steps change the
representative of a vertex, while bistellar steps give the graph edges. -/
def BoundedStep {M : Complex} (n L : ℕ) (T U : MarkedTriangulation M) : Prop :=
  LocalBound n L T ∧ LocalBound n L U ∧
    (Isotopic T U ∨ BistellarMove n T U ∨ BistellarMove n U T)

/-- For a fixed closed connected PL manifold and local degree bound `L`, every two
triangulations of degree at most `L` can be joined through triangulations of degree
at most one common bound `L'`, depending only on the manifold and `L`. -/
theorem main :
    ∀ (n : ℕ) (M : Complex), ClosedConnectedPL n M →
      ∀ L : ℕ, ∃ L' : ℕ, L ≤ L' ∧
        ∀ T U : MarkedTriangulation M, LocalBound n L T → LocalBound n L U →
          Relation.ReflTransGen (BoundedStep n L') T U := by
  sorry

end OMA.S_mo_379771
