import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2

/-!
Reduction `LovaszPlummerConjecture.sheehan_conjecture.R2.H2.R2` of Sheehan's conjecture for
4-regular graphs with disconnected chord subgraph, no parallel chords, and 4-cut separation
(`R2.H2`).

Unconditionally proves:
1. Vertex count lower bound `5 ≤ Fintype.card V` from 4-regularity.
2. Explicit witness of disconnection `∃ x y : V, ¬ (G \ c.toSubgraph.spanningCoe).Reachable x y`
   (from `¬ Connected` and `Nonempty V`).
3. For even `Fintype.card V`, `6 ≤ Fintype.card V`.

Splits the remaining frontier by parity of `Fintype.card V`:
- `H1`: Even order `6 ≤ Fintype.card V`.
- `H2`: Odd order `5 ≤ Fintype.card V`.
-/

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.R2.H2.R2 of step LovaszPlummerConjecture.sheehan_conjecture.R2.H2
-- Credit: @danwahl

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2

private lemma card_ge_five_of_four_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ u, G.degree u = 4) (v : V) :
    5 ≤ Fintype.card V := by
  have hnotmem : v ∉ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : (insert v (G.neighborFinset v)).card = 5 := by
    rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_univ] at hle
  exact hle

private lemma exists_not_reachable_of_not_connected {V : Type} (H : SimpleGraph V)
    (v : V) (hdisc : ¬ H.Connected) : ∃ x y : V, ¬ H.Reachable x y := by
  by_contra hall
  push Not at hall
  exact hdisc { preconnected := hall, nonempty := ⟨v⟩ }

/-- Even order `6 ≤ Fintype.card V` with explicit disconnected vertex pair in `G \ c`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → Even (Fintype.card V) → (∀ u, G.degree u = 4) →
    ∀ (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
    (∃ x y : V, ¬ (G \ c.toSubgraph.spanningCoe).Reachable x y) →
    (∀ (n : ℕ) [NeZero n] (e : Fin n ≃ V),
      (∀ x y, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) →
      ∀ i j : Fin n, G.Adj (e i) (e j) → G.Adj (e (i + 1)) (e (j + 1)) →
        s(e i, e j) ∈ c.edges ∨ s(e (i + 1), e (j + 1)) ∈ c.edges) →
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 →
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ)) →
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

/-- Odd order `5 ≤ Fintype.card V` with explicit disconnected vertex pair in `G \ c`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    5 ≤ Fintype.card V → Odd (Fintype.card V) → (∀ u, G.degree u = 4) →
    ∀ (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
    (∃ x y : V, ¬ (G \ c.toSubgraph.spanningCoe).Reachable x y) →
    (∀ (n : ℕ) [NeZero n] (e : Fin n ≃ V),
      (∀ x y, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) →
      ∀ i j : Fin n, G.Adj (e i) (e j) → G.Adj (e (i + 1)) (e (j + 1)) →
        s(e i, e j) ∈ c.edges ∨ s(e (i + 1), e (j + 1)) ∈ c.edges) →
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 →
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ)) →
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 → OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2.H2 := by
  intro h1 h2 V _ _ G _ hreg v c hc hdisc hpar hcut
  have h5 : 5 ≤ Fintype.card V := card_ge_five_of_four_regular G hreg v
  have hpair : ∃ x y : V, ¬ (G \ c.toSubgraph.spanningCoe).Reachable x y :=
    exists_not_reachable_of_not_connected (G \ c.toSubgraph.spanningCoe) v hdisc
  rcases Nat.even_or_odd (Fintype.card V) with hev | hodd
  · have h6 : 6 ≤ Fintype.card V := by
      rcases hev with ⟨k, hk⟩
      omega
    exact h1 G h6 hev hreg v c hc hpair hpar hcut
  · exact h2 G h5 hodd hreg v c hc hpair hpar hcut

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2
