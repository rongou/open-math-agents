import Mathlib

/-!
# Captured Killer numbers of a graph

Source: https://mathoverflow.net/questions/499982 (asked by Philip Weiss, 2025-09-05)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question (quoted): "Let $G = (V, E)$ be a graph. Let us designate some node $x \in V$ as the
'killer' node ... Given a set of nodes $\{v_1, ... v_m\}$ we can define
$suspects_G(\{v_1...v_m\}) = \{ w | w \in V, dist(w, v_1) = k_1 .... dist(w, v_m) = k_m \}$
[where $k_i := dist(x, v_i)$]. We've 'caught' the killer if $|suspects_G(\{v_1...v_m\})| = 1$.
Define the 'CapturedKiller' number of a graph as minimum number of nodes needed to guarantee
that there is only a single suspect. Ie: for a graph G, any $W \subseteq V$, where
$|W| \geq CapturedKiller(G)$, will yield $suspects_G(W) = 1$ ...
What is the largest CapturedKiller number for a graph of N nodes, with maximum node degree K?
(CapturedKiller numbers can get arbitrary large for cliques)."

How every notion is read:
* Graphs are finite simple graphs on the `N` nodes `Fin N`; since `dist` must make sense, they
  are required to be connected (`G.Connected`), and `dist` is `SimpleGraph.dist`.
* `suspects G x W` is the set of nodes `w` with `dist w v = dist x v` for every sampled `v ∈ W`
  (the killer `x` itself always belongs to it, so "a single suspect" means `suspects = {x}`).
* `capturedKiller G` is the least `k` such that every `W` with `|W| ≥ k` catches every killer `x`.
* "maximum node degree K" is read as the degree bound `deg v ≤ K` for all `v`
  (degree = cardinality of the neighbour set).
* The answer stated (for `K ≥ 3`, `N ≥ 3`): the largest CapturedKiller number is exactly `N - 1`,
  i.e. `N - 1` is the greatest element of the set of CapturedKiller numbers of such graphs.
-/

namespace OMA.S_mo_499982

/-- The suspects for killer `x` after sampling the nodes in `W`. -/
def suspects {V : Type*} (G : SimpleGraph V) (x : V) (W : Finset V) : Set V :=
  {w | ∀ v ∈ W, G.dist w v = G.dist x v}

/-- The CapturedKiller number: the least `k` such that every sample `W` with `k ≤ |W|`
leaves exactly one suspect (the killer) for every killer `x`. -/
noncomputable def capturedKiller {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∀ W : Finset V, k ≤ W.card → ∀ x : V, suspects G x W = {x}}

theorem main : ∀ N K : ℕ, 3 ≤ N → 3 ≤ K →
    IsGreatest {c : ℕ | ∃ G : SimpleGraph (Fin N), G.Connected ∧
      (∀ v, (G.neighborSet v).ncard ≤ K) ∧ capturedKiller G = c} (N - 1) := by
  sorry

end OMA.S_mo_499982
