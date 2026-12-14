import OMAStatements.S_aist_loebl_komlos_sos_conjecture

-- Reduction aist-loebl-komlos-sos-conjecture.R5 of Loebl–Komlós–Sós conjecture
-- Credit: @amsator
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Path / branching cut orthogonal to diameter R2–R3 and star R4.

Literature: Bazgan–Li–Woźniak proved LKS for paths (and path+star hybrids);
Piguet–Stein arXiv:0712.3382 extends related caterpillar classes. Trees of maximum
degree ≤ 2 are exactly paths (on ≥1 vertices). Branching trees (Δ ≥ 3) remain in the
open core intersecting diam≥3 / non-star work.

* H1 — trees with `∀ v, degree v ≤ 2` (paths).
* H2 — trees with some vertex of degree ≥ 3.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R5

open SimpleGraph

/-- LKS for path-trees (Δ ≤ 2). -/
def H1 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))) [DecidableRel T.Adj],
        T.IsTree → (∀ v, T.degree v ≤ 2) → Nonempty (T.Copy G)

/-- LKS for branching trees (Δ ≥ 3). -/
def H2 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))) [DecidableRel T.Adj],
        T.IsTree → (∃ v, 3 ≤ T.degree v) → Nonempty (T.Copy G)

theorem main : H1 → H2 → type_of% @OMA.S_aist_loebl_komlos_sos_conjecture.main := by
  intro hPath hBranch n k hn G _ hS T hT
  classical
  by_cases hΔ : ∀ v : Fin (k + 1), T.degree v ≤ 2
  · exact hPath n k hn G hS T hT hΔ
  · push_neg at hΔ
    obtain ⟨v, hv⟩ := hΔ
    have : 3 ≤ T.degree v := by omega
    exact hBranch n k hn G hS T hT ⟨v, this⟩

end OMA.R_aist_loebl_komlos_sos_conjecture_R5
