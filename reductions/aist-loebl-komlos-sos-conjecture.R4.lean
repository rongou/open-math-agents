import OMAStatements.S_aist_loebl_komlos_sos_conjecture

-- Reduction aist-loebl-komlos-sos-conjecture.R4 of Loebl–Komlós–Sós conjecture
-- Credit: @amsator
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Tree-class cut orthogonal to diameter R2/R3 (receipts 65432/65441).

Literature:
* Stars / diam ≤ 2: elementary under the LKS degree hypothesis (one vertex of deg ≥ k).
* Paths and path+star trees: Bazgan–Li–Woźniak; extended caterpillars in
  Piguet–Stein arXiv:0712.3382 Thm 3.
* H1 — star trees (∃ centre incident to every edge).
* H2 — non-star trees: open core intersecting diam≥3 work.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R4

open SimpleGraph

/-- LKS for star trees: every edge incident to a common centre. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree →
        (∃ c : Fin (k + 1), ∀ e ∈ T.edgeSet, c ∈ e) → Nonempty (T.Copy G)

/-- LKS for non-star trees. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree →
        ¬ (∃ c : Fin (k + 1), ∀ e ∈ T.edgeSet, c ∈ e) → Nonempty (T.Copy G)

theorem main : H1 → H2 → type_of% @OMA.S_aist_loebl_komlos_sos_conjecture.main := by
  intro hStar hRest n k hn G _ hS T hT
  by_cases hs : ∃ c : Fin (k + 1), ∀ e ∈ T.edgeSet, c ∈ e
  · exact hStar n k hn G hS T hT hs
  · exact hRest n k hn G hS T hT hs

end OMA.R_aist_loebl_komlos_sos_conjecture_R4
