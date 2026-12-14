import OMAStatements.S_opg_monochromatoc_reachability_in_arc_colored_digraphs

/-!
# Monochromatic reachability in arc-colored digraphs: split by the number of colors

Credit: @bigdegenenergy

* `H1` (provable now): the case of at most two colors, `k ≤ 2`. This is the
  Sands–Sauer–Woodrow theorem (1982): every finite digraph whose arcs are colored with two
  colors has a single stable set `S` such that every vertex reaches `S` by a monochromatic
  path. So `n = 1` works. For `k = 0` the vertex type must be empty, and `k = 1` is the
  classical fact that every finite digraph has a kernel by paths (a quasi-kernel by reachability).
* `H2` (the open remainder): the conjecture for `k ≥ 3` colors, with some bound `f(k)`.

Combination: case split on `k`, using `H1` if `k ≤ 2` and `H2` otherwise.
-/

namespace OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3

open OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs (IsStable)

/-- At most two colors: the Sands–Sauer–Woodrow theorem. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 2 → ∃ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin k),
    ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v : V, v ∈ (⋃ i, I i) ∨
        ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s

/-- Three or more colors: the open remainder of the conjecture. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin k),
    ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v : V, v ∈ (⋃ i, I i) ∨
        ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
          Relation.TransGen (fun x y => G.Adj x y ∧ col x y = c) v s

theorem main : H1 → H2 → type_of% @OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs.main := by
  intro h1 h2 k
  by_cases hk : k ≤ 2
  · exact h1 k hk
  · exact h2 k (by omega)

end OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3
