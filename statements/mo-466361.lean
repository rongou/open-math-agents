import Mathlib

/-!
A class of bipartite graphs appearing in higher Auslander–Reiten theory

Source: https://mathoverflow.net/questions/466361
Credit: @harryxo

The source asks for graph-theoretic descriptions of the incidence conditions
numbered 3 through 5. The descriptions here use connected components and
classes of vertices with equal neighborhoods.

Formalization notes:
* A relation `edge : X → Y → Prop` gives the edges of a simple graph with a
  chosen bipartition. Each edge has one representative in `X × Y`.
* For condition 3 the remaining vertices are exactly the non-neighbors of
  the opposite chosen vertex. The displayed incidence equality holds
  precisely when the selected vertices are a union of connected components
  of the induced graph. Reachability expresses membership in the same
  component. Empty selections are included in this description.
* For condition 4 the left side uses complementary edges incident with the
  chosen vertices and neighbors of the same vertices in the original graph.
  The right side keeps a nonedge from a vertex to y together with an edge
  from that same vertex to z, where (y,z) belongs to J. Such an equality
  holds for some J precisely when the left side is empty or the selected
  vertices are a class with equal neighborhoods whose ordered differences
  distinguish that class from every other vertex. This also describes
  condition 5 by exchanging the two parts.
* A disproof would violate one of these characterizations.
-/

open Set

namespace OMA.S_mo_466361

def remainingGraph {X Y : Type*} (edge : X → Y → Prop) (x : X) (y : Y) :
    SimpleGraph ({u : X // ¬ edge u y} ⊕ {v : Y // ¬ edge x v}) where
  Adj
    | .inl u, .inr v => edge u v
    | .inr v, .inl u => edge u v
    | _, _ => False
  symm.symm := by
    intro u v h
    cases u <;> cases v <;> exact h
  loopless.irrefl := by rintro (u | v) h <;> exact h

def selected {X Y : Type*} {edge : X → Y → Prop} {x : X} {y : Y}
    (I : Set X) (J : Set Y) : ({u : X // ¬ edge u y} ⊕ {v : Y // ¬ edge x v}) → Prop
  | .inl u => (u : X) ∈ I
  | .inr v => (v : Y) ∈ J

def leftEdgeSet {X Y : Type*} (edge : X → Y → Prop) (x : X) (I : Set X) : Set (X × Y) :=
  {e | edge e.1 e.2 ∧ e.1 ∈ I ∧ ¬ edge x e.2}

def rightEdgeSet {X Y : Type*} (edge : X → Y → Prop) (y : Y) (J : Set Y) : Set (X × Y) :=
  {e | edge e.1 e.2 ∧ ¬ edge e.1 y ∧ e.2 ∈ J}

def incidenceProduct {X Y : Type*} (edge : X → Y → Prop) (I : Set X) : Set ((X × Y) × Y) :=
  {p | p.1.1 ∈ I ∧ ¬ edge p.1.1 p.1.2 ∧ ∃ u ∈ I, edge u p.2}

def restrictedIncidences {X Y : Type*} (edge : X → Y → Prop) (J : Set (Y × Y)) :
    Set ((X × Y) × Y) :=
  {p | (p.1.2, p.2) ∈ J ∧ ¬ edge p.1.1 p.1.2 ∧ edge p.1.1 p.2}

def distinguishedNeighborhoodClass {X Y : Type*} (edge : X → Y → Prop) (I : Set X) : Prop :=
  ∃ x, I = {u | ∀ y, edge u y ↔ edge x y} ∧
    (∃ y, ¬ edge x y) ∧ (∃ z, edge x z) ∧
    ∀ u y z, ¬ edge x y → edge x z → ¬ edge u y → edge u z → u ∈ I

theorem main : ∀ (X Y : Type*) (edge : X → Y → Prop),
    (∀ (x : X) (y : Y) (I : Set X) (J : Set Y),
      I ⊆ {u | ¬ edge u y} → J ⊆ {v | ¬ edge x v} →
      (leftEdgeSet edge x I = rightEdgeSet edge y J ↔
        ∀ u v, (remainingGraph edge x y).Reachable u v →
          (selected (edge := edge) (x := x) (y := y) I J u ↔ selected I J v))) ∧
    (∀ I : Set X, (∃ J, incidenceProduct edge I = restrictedIncidences edge J) ↔
      incidenceProduct edge I = ∅ ∨ distinguishedNeighborhoodClass edge I) := by
  sorry

end OMA.S_mo_466361
