import Mathlib.Data.ZMod.Basic

/-!
# Unbalanced Bipartite Graphs of Girth Greater Than 6 (mo-340219)

Formalization of the unbalanced Moore upper bound and tightness regimes for finite
bipartite graphs of girth strictly greater than 6 (i.e., containing no 4-cycle and
no 6-cycle).

## Main Results (`main`)
1. **Exact 3-path counting and unbalanced Moore upper bound**: For every finite
   bipartite graph `G` with bipartition sizes `n` and `m` and girth `> 6`,
   `∑ e ∈ G.edges, (d_L(e.1) - 1) * (d_R(e.2) - 1) + |E| ≤ n * m`, and consequently
   `|E| ≤ 8 * n + 8 * m` or `|E| ^ 3 ≤ 128 * (n * m) ^ 2` (i.e. `|E| = O(n + m + (nm)^(2/3))`).
2. **Trivial unbalanced regimes**: For all `n ≥ 1` and `m ≥ 1`, there exists a
   girth `> 6` bipartite graph with `|E| = n + m - 1`, showing tightness of the linear
   terms (and of the full Moore bound whenever `n^2 ≤ m` or `m^2 ≤ n`).
3. **Balanced and intermediate unbalanced tightness**:
   - For every prime `p`, there exists a girth `> 6` bipartite graph on `p^3` and `p^3`
     vertices with `p^4 = (n * m)^(2/3)` edges.
   - For every prime `p ≡ 3 (mod 4)`, there exists a girth `> 6` bipartite graph on
     `p^5` and `p^4` vertices (strictly in the intermediate unbalanced regime `m < n < m^2`)
     with `p^6 = (n * m)^(2/3)` edges.
4. **Necessity of 6-cycle freeness**: For every prime `p ≥ 129`, there exists a 4-cycle-free
   bipartite graph on `p^2` and `p^2` vertices with `p^3 = (n * m)^(3/4)` edges, strictly
   exceeding both branches of the girth `> 6` Moore bound.
-/

namespace OMA.S_mo_340219

/-- A finite bipartite graph with left part `Fin n` and right part `Fin m`. -/
structure BipartiteGraph (n m : ℕ) where
  adj : Fin n → Fin m → Bool

/-- The finite set of edges of a bipartite graph. -/
def BipartiteGraph.edges {n m : ℕ} (G : BipartiteGraph n m) : Finset (Fin n × Fin m) :=
  Finset.univ.filter (fun e => G.adj e.1 e.2)

/-- The number of edges of a bipartite graph. -/
def BipartiteGraph.edgeCount {n m : ℕ} (G : BipartiteGraph n m) : ℕ :=
  G.edges.card

/-- The degree of a left vertex `u : Fin n`. -/
def BipartiteGraph.leftDeg {n m : ℕ} (G : BipartiteGraph n m) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v : Fin m => G.adj u v)).card

/-- The degree of a right vertex `v : Fin m`. -/
def BipartiteGraph.rightDeg {n m : ℕ} (G : BipartiteGraph n m) (v : Fin m) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => G.adj u v)).card

/-- Absence of 4-cycles in a bipartite graph. -/
def C4Free {n m : ℕ} (G : BipartiteGraph n m) : Prop :=
  ∀ (u₁ u₂ : Fin n) (v₁ v₂ : Fin m),
    u₁ ≠ u₂ → v₁ ≠ v₂ →
    G.adj u₁ v₁ = true → G.adj u₁ v₂ = true → G.adj u₂ v₁ = true →
    G.adj u₂ v₂ = false

/-- Absence of 6-cycles in a bipartite graph. -/
def C6Free {n m : ℕ} (G : BipartiteGraph n m) : Prop :=
  ∀ (u₁ u₂ u₃ : Fin n) (v₁ v₂ v₃ : Fin m),
    u₁ ≠ u₂ → u₂ ≠ u₃ → u₃ ≠ u₁ →
    v₁ ≠ v₂ → v₂ ≠ v₃ → v₃ ≠ v₁ →
    G.adj u₁ v₁ = true → G.adj u₂ v₁ = true →
    G.adj u₂ v₂ = true → G.adj u₃ v₂ = true →
    G.adj u₃ v₃ = true → G.adj u₁ v₃ = false

/-- A bipartite graph has girth strictly greater than 6 iff it has no 4-cycle and no 6-cycle. -/
def GirthGt6 {n m : ℕ} (G : BipartiteGraph n m) : Prop :=
  C4Free G ∧ C6Free G

theorem main :
    (∀ (n m : ℕ) (G : BipartiteGraph n m), GirthGt6 G →
      (∑ e ∈ G.edges, (G.leftDeg e.1 - 1) * (G.rightDeg e.2 - 1)) + G.edgeCount ≤ n * m ∧
      (G.edgeCount ≤ 8 * n + 8 * m ∨ G.edgeCount ^ 3 ≤ 128 * (n * m) ^ 2)) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ∃ G : BipartiteGraph n m, GirthGt6 G ∧ G.edgeCount = n + m - 1) ∧
    (∀ p : ℕ, Nat.Prime p →
      ∃ G : BipartiteGraph (p ^ 3) (p ^ 3), GirthGt6 G ∧ G.edgeCount = p ^ 4) ∧
    (∀ p : ℕ, Nat.Prime p → p % 4 = 3 →
      ∃ G : BipartiteGraph (p ^ 5) (p ^ 4), GirthGt6 G ∧ G.edgeCount = p ^ 6) ∧
    (∀ p : ℕ, Nat.Prime p → 129 ≤ p →
      ∃ G : BipartiteGraph (p ^ 2) (p ^ 2),
        C4Free G ∧ G.edgeCount = p ^ 3 ∧
        8 * p ^ 2 + 8 * p ^ 2 < G.edgeCount ∧
        128 * (p ^ 2 * p ^ 2) ^ 2 < G.edgeCount ^ 3) := by
  sorry

end OMA.S_mo_340219
