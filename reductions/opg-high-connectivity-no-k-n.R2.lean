import OMAStatements.S_opg_high_connectivity_no_k_n

-- Reduction opg-high-connectivity-no-k-n.R2 of Highly connected graphs with no K_n minor
-- Credit: @bigdegenenergy

/-!
# Highly connected graphs with no `K_n` minor: Mader density reduction

We reduce Thomas's problem to two independent components via Mader's extremal theorem (1967) on
average degree forcing complete graph minors (Diestel, *Graph Theory*, Proposition 7.2.1):

* `H1` (provable special-case / extremal density theorem): For every `n ≥ 3`, every nonempty
  finite simple graph `G` with `|E(G)| ≥ 2 ^ (n - 3) * |V(G)|` contains `K_n` as a minor.
* `H2` (open sparse remainder for `n ≥ 5`): Thomas's conjecture restricted to `n ≥ 5` and sparse
  graphs satisfying `|E(G)| < 2 ^ (n - 3) * |V(G)|`.

In this file we prove that `k`-vertex-connectivity implies minimum degree at least `k`, hence
`k * |V(G)| ≤ 2 * |E(G)|` by the handshaking lemma. Combining this with `H1` resolves all cases
`n ≤ 4` outright (including `n = 3` and `n = 4`, since `3`-connected graphs satisfy
`|E| ≥ (3/2)|V| ≥ 2^(3-3)|V|` and `4`-connected graphs satisfy `|E| ≥ 2|V| = 2^(4-3)|V|`, forcing
`K_3` and `K_4` minors respectively) and shows that for `n ≥ 5` any `n`-connected `K_n`-minor-free
graph must lie in the sparse regime covered by `H2`.
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R2

open OMA.S_opg_high_connectivity_no_k_n

/-- Mader's extremal density bound: for `n ≥ 3`, any nonempty finite simple graph `G` with at
least `2 ^ (n - 3) * |V(G)|` edges contains `K_n` as a minor. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      0 < Fintype.card V → 2 ^ (n - 3) * Fintype.card V ≤ G.edgeFinset.card →
        IsMinor (⊤ : SimpleGraph (Fin n)) G

/-- The sparse `n ≥ 5` remainder of Thomas's problem: sufficiently large `n`-connected
`K_n`-minor-free graphs with fewer than `2 ^ (n - 3) * |V(G)|` edges become planar after deleting
`n - 5` vertices. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → G.edgeFinset.card < 2 ^ (n - 3) * Fintype.card V →
        IsKVertexConnected G n → ¬ IsMinor (⊤ : SimpleGraph (Fin n)) G →
          ∃ X : Finset V, X.card = n - 5 ∧ IsPlanar (G.induce ((X : Set V)ᶜ))

/-- The subgraph induced on a singleton vertex set is connected. -/
lemma induce_singleton_connected {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨⟨v, rfl⟩⟩⟩
  have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
    (Set.mem_singleton_iff.mp b.2).symm)
  rw [hab]

/-- Pairwise adjacent vertices `f 0, …, f (n - 1)` witness a `K_n` minor via singleton branch sets. -/
lemma minor_of_clique {V : Type} (G : SimpleGraph V) {n : ℕ} (f : Fin n → V)
    (hadj : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : IsMinor (⊤ : SimpleGraph (Fin n)) G := by
  refine ⟨fun i => {f i}, fun i => ⟨f i, rfl⟩, fun i j hij => ?_,
    fun i => induce_singleton_connected G (f i), fun i j hij => ?_⟩
  · exact Set.disjoint_singleton.mpr (hadj i j hij).ne
  · exact ⟨f i, rfl, f j, rfl, hadj i j ((SimpleGraph.top_adj i j).mp hij)⟩

/-- Any walk between distinct vertices starts with an incident edge. -/
lemma exists_adj_of_walk {V : Type} {G : SimpleGraph V} :
    ∀ {x y : V}, G.Walk x y → x ≠ y → ∃ z, G.Adj x z
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons hadj _, _ => ⟨_, hadj⟩

/-- Every `k`-vertex-connected graph has minimum degree at least `k`: otherwise deleting the
neighborhood of a vertex of degree `< k` disconnects it from the rest of the graph. -/
lemma le_degree_of_isKVertexConnected {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : IsKVertexConnected G k) (v : V) :
    k ≤ G.degree v := by
  classical
  by_contra hlt
  have hdeg : G.degree v < k := Nat.lt_of_not_ge hlt
  have hXcard : (G.neighborFinset v).card < k := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  have hins : (insert v (G.neighborFinset v)).card < (Finset.univ : Finset V).card := by
    have h1 : (insert v (G.neighborFinset v)).card ≤ (G.neighborFinset v).card + 1 :=
      Finset.card_insert_le v (G.neighborFinset v)
    have h2 : k < (Finset.univ : Finset V).card := by simpa using hk.1
    omega
  obtain ⟨w, _, hwnot⟩ : ∃ w ∈ (Finset.univ : Finset V), w ∉ insert v (G.neighborFinset v) := by
    by_contra hall
    have hsub : (Finset.univ : Finset V) ⊆ insert v (G.neighborFinset v) :=
      fun x hx => by_contra fun hnx => hall ⟨x, hx, hnx⟩
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hins (Finset.card_le_card hsub))
  have hwv : w ≠ v := by
    rintro rfl
    exact hwnot (Finset.mem_insert_self w _)
  have hwX : w ∉ G.neighborFinset v := fun h => hwnot (Finset.mem_insert_of_mem h)
  have hv_compl : v ∈ (((G.neighborFinset v : Finset V) : Set V)ᶜ) := by simp
  have hw_compl : w ∈ (((G.neighborFinset v : Finset V) : Set V)ᶜ) := by
    rw [Set.mem_compl_iff, Finset.mem_coe]
    exact hwX
  have hconn := hk.2 (G.neighborFinset v) hXcard
  obtain ⟨p⟩ := hconn.preconnected ⟨v, hv_compl⟩ ⟨w, hw_compl⟩
  obtain ⟨z, hz⟩ := exists_adj_of_walk p (fun h => hwv (congrArg Subtype.val h).symm)
  have hzv : G.Adj v z.1 := hz
  exact z.2 (Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset G v z.1).mpr hzv))

/-- By minimum degree and the handshaking lemma, a `k`-vertex-connected graph satisfies
`k * |V| ≤ 2 * |E|`. -/
lemma card_mul_le_twice_card_edgeFinset_of_isKVertexConnected {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : IsKVertexConnected G k) :
    k * Fintype.card V ≤ 2 * G.edgeFinset.card := by
  have hsum : ∑ _v : V, k ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_sum (fun v _ => le_degree_of_isKVertexConnected G hk v)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  linarith

/-- Assuming Mader's bound `H1`, for every `n ≤ 4` every `n`-vertex-connected graph contains `K_n`
as a minor. -/
lemma minor_of_le_four (h1 : H1) {V : Type} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (hn : n ≤ 4) (hk : IsKVertexConnected G n) :
    IsMinor (⊤ : SimpleGraph (Fin n)) G := by
  classical
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact minor_of_clique G Fin.elim0 (fun i => i.elim0)
  · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hk.1)
    exact minor_of_clique G (fun _ => v) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hk.1)
    have hdeg : 2 ≤ (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact le_degree_of_isKVertexConnected G hk v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
    refine minor_of_clique G ![v, w] (fun i j hij => ?_)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hvw
    · exact hvw.symm
    · exact absurd rfl hij
  · have hpos : 0 < Fintype.card V := by have := hk.1; omega
    have h2e : 3 * Fintype.card V ≤ 2 * G.edgeFinset.card :=
      card_mul_le_twice_card_edgeFinset_of_isKVertexConnected G hk
    have hedge : 2 ^ (3 - 3) * Fintype.card V ≤ G.edgeFinset.card := by
      rw [show 2 ^ (3 - 3) = 1 from rfl, one_mul]
      omega
    exact h1 3 (by omega) V G hpos hedge
  · have hpos : 0 < Fintype.card V := by have := hk.1; omega
    have h2e : 4 * Fintype.card V ≤ 2 * G.edgeFinset.card :=
      card_mul_le_twice_card_edgeFinset_of_isKVertexConnected G hk
    have hedge : 2 ^ (4 - 3) * Fintype.card V ≤ G.edgeFinset.card := by
      rw [show 2 ^ (4 - 3) = 2 from rfl]
      omega
    exact h1 4 (by omega) V G hpos hedge

theorem main : H1 → H2 → type_of% @OMA.S_opg_high_connectivity_no_k_n.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 5 with hn | hn
  · exact ⟨0, fun V _ G _ hk hm => absurd (minor_of_le_four h1 G (by omega) hk) hm⟩
  · obtain ⟨N, hN⟩ := h2 n hn
    refine ⟨N, fun V _ G hcard hk hm => ?_⟩
    classical
    have hpos : 0 < Fintype.card V := by have := hk.1; omega
    have hsparse : G.edgeFinset.card < 2 ^ (n - 3) * Fintype.card V := by
      by_contra hdense
      exact hm (h1 n (by omega) V G hpos (Nat.le_of_not_lt hdense))
    exact hN V G hcard hsparse hk hm

end OMA.R_opg_high_connectivity_no_k_n_R2
