import OMAStatements.S_aist_loebl_komlos_sos_conjecture

-- Reduction aist-loebl-komlos-sos-conjecture.R7 of Loebl–Komlós–Sós conjecture
-- Credit: @amsator
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Spanning / proper cut orthogonal to diam R2–R3, star R4, path R5, dense R6.

Literature: when `k = n - 1` the tree is spanning; LKS then asks for a spanning tree
in a graph with ≥ n/2 vertices of degree ≥ n−1. Local R1 notes treat spanning via
2-colourability; here we isolate it as an H-goal versus proper subgraphs `k + 1 < n`.

* H1 — spanning: `k + 1 = n`.
* H2 — proper: `k + 1 < n`.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R7

open SimpleGraph

/-- LKS for spanning trees (`k = n - 1`). -/
def H1 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n → k + 1 = n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → Nonempty (T.Copy G)

/-- LKS for proper (non-spanning) trees (`k + 1 < n`). -/
def H2 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n → k + 1 < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → Nonempty (T.Copy G)

theorem main : H1 → H2 → type_of% @OMA.S_aist_loebl_komlos_sos_conjecture.main := by
  intro hSpan hProp n k hn G _ hS T hT
  by_cases hs : k + 1 = n
  · exact hSpan n k hn hs G hS T hT
  · have hle : k + 1 ≤ n := by
      by_contra hlt
      have hnk : n ≤ k := by omega
      have hempty : (Finset.univ.filter fun v : Fin n => k ≤ G.degree v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _
        have hdeg : G.degree v < n := by
          simpa [Fintype.card_fin] using G.degree_lt_card_verts v
        omega
      simp [hempty] at hS
      omega
    exact hProp n k hn (lt_of_le_of_ne hle hs) G hS T hT

end OMA.R_aist_loebl_komlos_sos_conjecture_R7
