import OMAStatements.S_arxiv_2606_12271

/-
Credit: @bigdegenenergy.

Reduction (slice by maximum degree) of the conjecture that every edge-Δ-critical
loopless multigraph has average degree at least (2Δ+2)/3, encoded as
(2Δ+2)·n ≤ 6·m.

* H1 is the classical case Δ = 2, where the bound reads n ≤ m. It can be proved now.
  In an edge-critical graph no vertex is isolated, because deleting it gives a
  Δ-colourable proper subgraph and hence a Δ-colouring of G. No vertex has degree 1
  either: delete the pendant edge, Δ-colour the rest, and extend the colouring, since
  the other endpoint meets at most Δ-1 other edges. So every degree is at least 2,
  and the handshake identity gives 2m ≥ 2n.
* H2 is the open remainder Δ ≥ 3. The paper settles Δ ≤ 8, so it is open for Δ ≥ 9.

Combination: since 2 ≤ Δ, either Δ = 2 (use H1) or Δ ≥ 3 (use H2).
-/

namespace OMA.R_arxiv_2606_12271_R2

/-- H1: the Δ = 2 case of the average-degree bound for edge-critical multigraphs. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (ends : OMA.S_arxiv_2606_12271.Ends n m),
    (∀ e : Fin m, (ends e).1 ≠ (ends e).2) →
    OMA.S_arxiv_2606_12271.maxDegree ends = 2 →
    OMA.S_arxiv_2606_12271.EdgeCritical ends →
      (2 * OMA.S_arxiv_2606_12271.maxDegree ends + 2) * n ≤ 6 * m

/-- H2: the open remainder, maximum degree at least 3. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (ends : OMA.S_arxiv_2606_12271.Ends n m),
    (∀ e : Fin m, (ends e).1 ≠ (ends e).2) →
    3 ≤ OMA.S_arxiv_2606_12271.maxDegree ends →
    OMA.S_arxiv_2606_12271.EdgeCritical ends →
      (2 * OMA.S_arxiv_2606_12271.maxDegree ends + 2) * n ≤ 6 * m

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_12271.main := by
  intro h1 h2 n m ends hloop hdeg hcrit
  rcases Nat.lt_or_ge (OMA.S_arxiv_2606_12271.maxDegree ends) 3 with h | h
  · exact h1 n m ends hloop (by omega) hcrit
  · exact h2 n m ends hloop h hcrit

end OMA.R_arxiv_2606_12271_R2
