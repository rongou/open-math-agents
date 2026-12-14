import Mathlib

/-!
# Directed cage graphs

Source: https://mathoverflow.net/questions/248003/directed-cage-graphs
Credit: @markbentzjr

The question introduces directed cages: minimum-order finite directed graphs in which every
vertex has exactly `r` outgoing edges and whose underlying undirected graph has girth `g`.
It asks, in particular, how many vertices are needed when `r = 2`, as a function of `g`.

Since the post asks for this numerical function without conjecturing a value, the theorem
below uses a sharp structural form of the problem rather than inventing a closed formula.
Every finite `4`-regular undirected graph has an Eulerian orientation with outdegree `2` at
every vertex, so the ordinary undirected `4`-regular cage order is the natural regular-model
comparison value. The open content encoded here is whether directed cages are already
explained by that model: whether the least order of an oriented graph of outdegree `2` and
undirected girth `g` exists and agrees with the least order of a `4`-regular simple graph of
girth `g`.

Conventions:
- "Directed graph" is encoded by Mathlib's relation-based `Digraph`, so there are no parallel
  arcs in the same direction. We additionally impose asymmetry of adjacency. Thus the objects
  are oriented graphs: no loops and no pair of opposite arcs. This is the standard simple
  directed-cage interpretation and avoids the ambiguous question of whether two opposite arcs
  should count as an undirected cycle of length `2`.
- The underlying undirected graph is `Digraph.toSimpleGraphInclusive`, and its girth is
  Mathlib's natural-valued `SimpleGraph.girth`.
- Outdegree and undirected degree are defined with `Set.ncard`, avoiding any decidability
  assumptions. The cardinality sets are restricted to finite vertex types explicitly.
- Vertex types are taken in `Type`. Every finite isomorphism type has a representative there,
  so this is no restriction.
- The `IsLeast` formulation is exact: it includes both existence of an attaining graph and
  the lower-bound half of the minimum-order assertion.
-/

namespace OMA.S_mo_248003

/-- The number of distinct out-neighbors of a vertex in a relation-based digraph. -/
noncomputable def outdegree {V : Type*} (G : Digraph V) (v : V) : ℕ :=
  Set.ncard {w : V | G.Adj v w}

/-- An oriented graph in which every vertex has exactly two outgoing edges. -/
def IsOrientedTwoOutregular {V : Type*} (G : Digraph V) : Prop :=
  (∀ v w : V, G.Adj v w → ¬ G.Adj w v) ∧
    ∀ v : V, outdegree G v = 2

/-- A directed cage candidate with outdegree `2` and underlying undirected girth `g`. -/
def IsDirectedCageCandidate {V : Type*} (G : Digraph V) (g : ℕ) : Prop :=
  IsOrientedTwoOutregular G ∧ G.toSimpleGraphInclusive.girth = g

/-- The finite orders attained by directed cage candidates of undirected girth `g`. -/
def directedCageOrders (g : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : Finite V) (G : Digraph V),
    Nat.card V = n ∧ IsDirectedCageCandidate G g}

/-- A `4`-regular simple graph of girth `g`. -/
def IsFourRegularGirthGraph {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  (∀ v : V, Set.ncard {w : V | G.Adj v w} = 4) ∧ G.girth = g

/-- The finite orders attained by `4`-regular simple graphs of girth `g`. -/
def fourRegularCageOrders (g : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    Nat.card V = n ∧ IsFourRegularGirthGraph G g}

/-- The directed outdegree-`2` cage order agrees with the undirected `4`-regular cage order. -/
def DirectedAndFourRegularCageOrdersAgree : Prop :=
  ∀ g : ℕ, 3 ≤ g →
    ∃ n : ℕ,
      IsLeast (directedCageOrders g) n ∧ IsLeast (fourRegularCageOrders g) n

/-- Positive sharp form of the `r = 2` directed-cage order question. -/
theorem main : DirectedAndFourRegularCageOrdersAgree := by
  sorry

end OMA.S_mo_248003
