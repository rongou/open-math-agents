import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Simplicial maps of polygonal surfaces to graphs

Source: https://mathoverflow.net/questions/283645 (stag, CC BY-SA).
Formalization: @Midvoy.

The question counts vertices of the original complex in each fiber and writes
`K_m` for the domain without specifying the subscript. We give both results.
If a subdivision is allowed, one barycentric subdivision suffices with bound
one. Its simplices are chains of nonempty faces. In a polygonal face poset
the original vertices are pairwise incomparable. The first assertion works
directly for such posets and the second specializes it to abstract simplicial
complexes.

If the map must be simplicial on the original triangulation, even triangulated
polygonal disks with every vertex on the boundary have no uniform bound. The
fan below consists of the triangles formed by joining one vertex of a polygon
to each edge of the opposite boundary path. The optional upper bound on
vertex degrees in the original post is not assumed in this counterexample.
-/

universe u v w

namespace OMA.S_mo_283645

/-- Faces of the order complex are nonempty finite chains. For the face poset
of a polygonal complex this gives its barycentric subdivision. -/
def orderComplex (P : Type*) [PartialOrder P] : AbstractSimplicialComplex P where
  faces := {s | s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t hts ht ↦ ⟨ht, fun x hx y hy ↦ hs.2 x (hts hx) y (hts hy)⟩⟩
  singleton_mem x := by simp

/-- A simplicial map into a graph takes each face into a vertex or an edge;
edges of the domain may collapse. -/
def MapsToGraph {V W : Type*} (K : AbstractSimplicialComplex V)
    (G : SimpleGraph W) (f : V → W) : Prop :=
  ∀ s ∈ K, ∃ a b : W, (a = b ∨ G.Adj a b) ∧ ∀ x ∈ s, f x = a ∨ f x = b

/-- The original vertex as a vertex of the barycentric subdivision. -/
def vertexFace {V : Type*} (K : AbstractSimplicialComplex V) (v : V) :
    {s : Finset V // s ∈ K} := ⟨{v}, K.singleton_mem v⟩

/-- The apex is `none`. The vertices `some i` occur in path order on the rim. -/
def fanTriangle {n : ℕ} (i j : Fin n) : Finset (Option (Fin n)) :=
  {none, some i, some j}

/-- The fan triangulation of the polygon with one apex and `n` rim vertices
(`n ≥ 2`). Its maximal faces are the triangles on consecutive rim vertices. -/
def fanDisk (n : ℕ) : AbstractSimplicialComplex (Option (Fin n)) where
  faces := {s | s.Nonempty ∧ (s.card ≤ 1 ∨
    ∃ i j : Fin n, i.val + 1 = j.val ∧ s ⊆ fanTriangle i j)}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht ↦ ⟨ht, ?_⟩⟩
    rcases hs.2 with small | ⟨i, j, h, sub⟩
    · exact Or.inl ((Finset.card_le_card hts).trans small)
    · exact Or.inr ⟨i, j, h, hts.trans sub⟩
  singleton_mem x := by simp

/-- In a triangulated surface, a vertex is on the boundary if it is incident
to an edge lying in exactly one triangle. -/
def OnBoundary {V : Type*} (K : AbstractSimplicialComplex V) (x : V) : Prop :=
  ∃ y : V, x ≠ y ∧ ∃! s : Finset V, s ∈ K ∧ s.card = 3 ∧ x ∈ s ∧ y ∈ s

theorem main :
    (∀ (P : Type u) [PartialOrder P] (V : Type v) (old : V → P),
      (∀ v w, old v ≤ old w → v = w) →
      ∃ f : P → Option V, MapsToGraph (orderComplex P) (SimpleGraph.starGraph none) f ∧
        ∀ v, f (old v) = some v) ∧
    (∀ (V : Type v) (K : AbstractSimplicialComplex V),
      ∃ f : {s : Finset V // s ∈ K} → Option V,
        MapsToGraph (orderComplex _) (SimpleGraph.starGraph none) f ∧
        ∀ v, f (vertexFace K v) = some v) ∧
    (∀ C : ℕ, let n := (C + 2) * (C + 2)
      (∀ x, OnBoundary (fanDisk n) x) ∧
      ∀ (W : Type w) (G : SimpleGraph W) (f : Option (Fin n) → W),
        MapsToGraph (fanDisk n) G f → ∃ y, C < Nat.card {x // f x = y}) := by
  sorry

end OMA.S_mo_283645
