import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R1

/-!
Reduction `LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R2` of Sheehan's conjecture for
4-regular graphs without a chordal near-perfect matching (`R1.H2`).

Unconditionally proves:
1. Vertex count lower bound `5 ≤ Fintype.card V` from 4-regularity (`G.degree v = 4` and
   `v ∉ G.neighborFinset v`).
2. Complete absence of any chordal perfect matching: no 1-regular subgraph `M ≤ G` can be
   edge-disjoint from `c` (since picking any `e ∈ c.edges` would yield a forbidden pair `(M, e)`
   with `M.degree u = 0 → u ∈ e` holding vacuously).
3. For even `Fintype.card V`, `6 ≤ Fintype.card V`.

Splits the remaining frontier by parity of `Fintype.card V`:
- `H1`: Even order `6 ≤ Fintype.card V` with no chordal perfect matching.
- `H2`: Odd order `5 ≤ Fintype.card V` with no chordal near-perfect matching.
-/

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R2 of step LovaszPlummerConjecture.sheehan_conjecture.R1.H2
-- Credit: @danwahl

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R2

open Classical LovaszPlummerConjecture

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

private lemma cycle_edges_nonempty {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    {v : V} {c : G.Walk v v} (hc : IsHamiltonianCycle G c) :
    ∃ e : Sym2 V, e ∈ c.edges := by
  cases c with
  | nil => exact absurd rfl hc.1.ne_nil
  | cons _ _ => exact ⟨_, List.mem_cons_self⟩

/-- Even order `6 ≤ Fintype.card V`, 4-regular, Hamiltonian cycle `c`, no chordal near-perfect
matching and in particular no chordal perfect matching. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → Even (Fintype.card V) → (∀ u, G.degree u = 4) →
    ∀ (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
      (¬ ∃ M : SimpleGraph V, M ≤ G ∧ (∀ u, M.degree u = 1) ∧
        (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
      (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ c.edges ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
      ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
        c'.edges.toFinset ≠ c.edges.toFinset

/-- Odd order `5 ≤ Fintype.card V`, 4-regular, Hamiltonian cycle `c`, no chordal near-perfect
matching. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    5 ≤ Fintype.card V → Odd (Fintype.card V) → (∀ u, G.degree u = 4) →
    ∀ (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
      (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ c.edges ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ c.edges, f ∉ M.edgeSet)) →
      ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
        c'.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 → OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1.H2 := by
  intro h1 h2 V _ _ G _ hreg v c hc hno
  have h5 : 5 ≤ Fintype.card V := card_ge_five_of_four_regular G hreg v
  have hno_pm : ¬ ∃ M : SimpleGraph V, M ≤ G ∧ (∀ u, M.degree u = 1) ∧
      (∀ f ∈ c.edges, f ∉ M.edgeSet) := by
    rintro ⟨M, hMG, hM1, hMdisj⟩
    obtain ⟨e, he⟩ := cycle_edges_nonempty G hc
    exact hno ⟨M, e, hMG, he, fun u => by rw [hM1 u], fun u hu => by rw [hM1 u] at hu; omega, hMdisj⟩
  rcases Nat.even_or_odd (Fintype.card V) with hev | hodd
  · have h6 : 6 ≤ Fintype.card V := by
      rcases hev with ⟨k, hk⟩
      omega
    exact h1 G h6 hev hreg v c hc hno_pm hno
  · exact h2 G h5 hodd hreg v c hc hno

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R2
