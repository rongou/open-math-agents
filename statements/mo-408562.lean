import Mathlib

namespace OMA.S_mo_408562

abbrev Plane := ℝ × ℝ

/-- Each edge has one Jordan arc, indexed by its unordered endpoints. -/
structure Drawing {V : Type*} (G : SimpleGraph V) where
  position : V → Plane
  position_injective : Function.Injective position
  arc : G.edgeSet → unitInterval → Plane
  arc_continuous : ∀ e, Continuous (arc e)
  arc_injective : ∀ e, Function.Injective (arc e)
  endpoints : ∀ e, position '' {v | v ∈ e.val} = {arc e 0, arc e 1}
  avoids_other_vertices : ∀ e v, position v ∈ Set.range (arc e) → v ∈ e.val

def edgeInterior {V : Type*} {G : SimpleGraph V} (d : Drawing G) (e : G.edgeSet) :
    Set Plane :=
  d.arc e '' Set.Ioo 0 1

/-- Near a proper crossing the two arcs are carried to the two coordinate axes. -/
def ProperCrossing (a b : Set Plane) (p : Plane) : Prop :=
  ∃ h : OpenPartialHomeomorph Plane Plane,
    p ∈ h.source ∧ h p = (0, 0) ∧
      h '' (a ∩ h.source) = {q ∈ h.target | q.2 = 0} ∧
      h '' (b ∩ h.source) = {q ∈ h.target | q.1 = 0}

def IsGood {V : Type*} {G : SimpleGraph V} (d : Drawing G) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f →
    let a := edgeInterior d e
    let b := edgeInterior d f
    (a ∩ b).Subsingleton ∧
      (∀ p ∈ a ∩ b, ProperCrossing a b p) ∧
      ((∃ v, v ∈ e.val ∧ v ∈ f.val) → Disjoint a b)

def deleteVertices {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    SimpleGraph {v : V // v ∉ S} :=
  G.induce {v | v ∉ S}

def IsSeparator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ C D : (deleteVertices G S).ConnectedComponent, C ≠ D

def EdgeInComponent {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (e : G.edgeSet) (C : (deleteVertices G S).ConnectedComponent) : Prop :=
  ∀ v ∈ e.val, v ∈ Subtype.val '' C.supp

/--
Question 1 of https://mathoverflow.net/questions/408562, asked by Licheng Zhang.

For any finite simple graph G and vertex separator S of size at most two,
there is a good drawing of G in which edges of distinct components of G − S
do not cross each other.

The opening description of a drawing uses distinct points for vertices and
Jordan arcs joining their endpoints. We use the usual finite simple graph
convention illustrated by the diagrams. A Jordan arc is parametrized by a
continuous injection from [0,1] and meets vertices only at its endpoints.
In the sentence defining a good drawing, a crossing is understood as a
proper intersection of the interiors of two arcs, using the usual drawing
convention that interior intersections are proper
(https://doi.org/10.1007/s00454-022-00394-9). The stated pairwise rules allow
a common endpoint and permit concurrent proper crossings.

The comment confirming that the two blue vertices form the separating set
(https://mathoverflow.net/questions/408562#comment1048196_408562) identifies
S as a vertex separator. We require at least two components after deleting S
and use the bound in Question 1, including the empty set if G is disconnected.
The phrase edges belonging to a component of G − S means edges with both
endpoints in that component. In the edited diagram the component edges
are black and purple, and the edges touching the blue vertices are green.

Numerical controls used exact integer orientation determinants to compare
straight-line edge crossings against the components after deletion. On all
labeled simple graphs up to five vertices, the 7,859 pairs of a graph and a
separator of size zero, one, or two had no crossings between distinct
components when each component occupied a consecutive block of points on a
parabola. An interleaved matching gave one crossing between components.
A K4 together with a disjoint edge gave one crossing within the K4 and none
between components.

Not stated here: Question 2 adds a 1-planar constraint and is a separate
question from the good-drawing question named in the title.
-/
theorem main :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V) (S : Finset V),
      S.card ≤ 2 → IsSeparator G S →
        ∃ d : Drawing G, IsGood d ∧
          ∀ (C D : (deleteVertices G S).ConnectedComponent) (e f : G.edgeSet),
            C ≠ D → EdgeInComponent e C → EdgeInComponent f D →
              Disjoint (edgeInterior d e) (edgeInterior d f) := by
  sorry

end OMA.S_mo_408562
