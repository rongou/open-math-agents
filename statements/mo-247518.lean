import Mathlib

/-!
# End edges of the support subtree in Colmez's Lemma III.1.13

Source: https://mathoverflow.net/questions/247518
Reference: https://webusers.imj-prg.fr/~pierre.colmez/kirilov.pdf, pp. 73, 76, 78–79.

The question about end edges uses the simplicial tree underlying the Bruhat–Tits
building of PGL₂. In this tree an oriented edge is an ordered pair of adjacent
vertices. Colmez's branch beyond an oriented edge from u to v consists of the
vertices whose simple path from u passes through v. For example, on the
three-vertex segment a — b — c the end edges are a → b and c → b.
In the standard apartment these three vertices can be taken to be the
classes of the lattices with bases (π⁻¹e₁, e₂), (e₁, e₂), and (πe₁, e₂).

The support subtree of a relation is the convex hull of its finite set of
nonzero coefficient vertices. In Lemma III.1.13 the two sums place these
vertices in A₁ ∪ A₂. The relevant exclusion is from the vertex set A₁ ∩ A₂;
the space I indexed by that intersection consists of representation vectors.
The selection of an end edge applies when the support has at least two
vertices and some coefficient vertex lies outside A₁ ∩ A₂.
-/

namespace OMA.S_mo_247518

open SimpleGraph

/-- A subtree's vertex set contains the simple paths between its vertices.
The empty set is allowed for the result of deleting an extremal vertex. -/
def PathClosed {V : Type*} (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ A → y ∈ A → ∀ p : G.Walk x y, p.IsPath →
    ∀ ⦃z : V⦄, z ∈ p.support → z ∈ A

/-- The least path-closed vertex set containing the coefficient vertices. -/
def hull {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  {x | ∀ B : Set V, PathClosed G B → S ⊆ B → x ∈ B}

/-- The edge points from its initial vertex into the branch containing
every other vertex of the subtree. -/
def EndEdge {V : Type*} (G : SimpleGraph V) (A : Set V) (u v : V) : Prop :=
  u ∈ A ∧ v ∈ A ∧ G.Adj u v ∧
    ∀ z ∈ A, z ≠ u → ∀ p : G.Walk u z, p.IsPath → v ∈ p.support

/-- The initial vertex has just this one neighbor in the subtree. -/
def OnlyNeighbor {V : Type*} (G : SimpleGraph V) (A : Set V) (u v : V) : Prop :=
  u ∈ A ∧ v ∈ A ∧ G.Adj u v ∧ ∀ w ∈ A, G.Adj u w → w = v

theorem main :
    ∀ {V : Type} (G : SimpleGraph V), G.IsTree →
      (∀ (A : Set V), PathClosed G A → ∀ u v,
        EndEdge G A u v ↔ OnlyNeighbor G A u v) ∧
      (∀ (A : Set V), PathClosed G A → ∀ u ∈ A,
        (∃ z ∈ A, z ≠ u) →
        (PathClosed G (A \ {u}) ↔ ∃! v, EndEdge G A u v)) ∧
      (∀ (S A₁ A₂ : Set V), S.Finite → S.Nontrivial →
        PathClosed G A₁ → PathClosed G A₂ → S ⊆ A₁ ∪ A₂ →
        let A := hull G S
        (∀ u v, EndEdge G A u v →
          u ∈ S ∧
          (u ∉ A₁ ∩ A₂ →
            (u ∈ A₁ \ A₂ ∧ ((A₁ ∩ A₂).Nonempty → v ∈ A₁)) ∨
            (u ∈ A₂ \ A₁ ∧ ((A₁ ∩ A₂).Nonempty → v ∈ A₂)))) ∧
        (¬ S ⊆ A₁ ∩ A₂ ↔ ∃ u v, EndEdge G A u v ∧ u ∉ A₁ ∩ A₂)) := by
  sorry

end OMA.S_mo_247518
