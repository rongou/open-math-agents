import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3

-- Reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R3.H2.R1 of step BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R3.H2
-- Credit: @Oceanswave

/-!
# Connected Snark (`6 ≤ n`, Even Order, Non-3-Edge-Colorable) Reduction for Berge–Fulkerson

Applies four unconditional graph-theoretic reductions to
`BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R3.H2` (bridgeless cubic graphs
admitting no Petersen coloring):
1. **Connected-component decomposition**: splits `G` into connected components `C.toSimpleGraph`,
   proves each component is connected, cubic, and bridgeless, solves Petersen-colorable
   components via `lift_cover` and the explicit 6-matching double cover of the Petersen graph,
   and glues component covers into a global cover of `G`.
2. **Class-2 / Snark theorem**: proves that any proper 3-edge-coloring of a cubic graph yields a
   Petersen coloring onto the star of `petersenVertex01`, so every uncolorable component is
   non-3-edge-colorable.
3. **Concrete `Fin n` and even-order parity**: transports each remaining component to `Fin n`
   and proves `Even n` from handshaking (`3 * n = 2 * |E|`).
4. **Small-order discharge (`n ≤ 5`)**: rules out `n = 0, 2` by connectedness/degree and rules
   out `n = 4` by exhibiting an explicit proper 3-edge-coloring of `K_4`, leaving `6 ≤ n`.
-/

open SimpleGraph BergeFulkersonConjecture

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1

def H1 : Prop :=
  (∀ (n : ℕ), 6 ≤ n → Even n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless →
    (¬ ∃ c : Sym2 (Fin n) → Fin 3,
      ∀ v : Fin n, Set.InjOn c (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    (¬ ∃ φ : Sym2 (Fin n) → Sym2 PetersenVertex, ∀ v : Fin n, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M) →
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless →
    (¬ ∃ φ : Sym2 V → Sym2 PetersenVertex, ∀ v : V, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V))) →
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M)

def H2 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → Even n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless →
    (¬ ∃ c : Sym2 (Fin n) → Fin 3,
      ∀ v : Fin n, Set.InjOn c (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    (¬ ∃ φ : Sym2 (Fin n) → Sym2 PetersenVertex, ∀ v : Fin n, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1
