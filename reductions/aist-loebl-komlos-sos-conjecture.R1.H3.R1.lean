import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R1
import Mathlib.Combinatorics.SimpleGraph.Diam

-- Reduction aist-loebl-komlos-sos-conjecture.R1.H3.R1 of step aist-loebl-komlos-sos-conjecture.R1.H3
-- Credit: @amsator
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Sparse-core cut of merged R1.H3 (`8 ≤ k`, `2 * k < n`, `G.Connected`).

Literature packaging aimed at real proof reuse:

* H1 — trees of diameter ≤ 5: Piguet–Stein (arXiv:0712.3382 / EJC 15 (2008) R106).
  The merged R1.H2 proof already formalizes diam≤5 embedding for `4 ≤ k ≤ 7`;
  extending those lemmas past `k = 7` is the intended attack on this H-goal.
* H2 — open remainder: trees with diameter ≥ 6 in the sparse core.

Main: classical case on `T.diam ≤ 5`.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R1_H3_R1

open SimpleGraph

/-- Sparse-core LKS for trees of diameter ≤ 5 (Piguet–Stein / extend R1.H2). -/
def H1 : Prop :=
  ∀ (n k : ℕ), 8 ≤ k → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.diam ≤ 5 → Nonempty (T.Copy G)

/-- Sparse-core remainder: trees of diameter ≥ 6. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 8 ≤ k → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → ¬ (T.diam ≤ 5) → Nonempty (T.Copy G)

theorem main : H1 → H2 → OMA.R_aist_loebl_komlos_sos_conjecture_R1.H3 := by
  intro hDiam5 hDiam6 n k hk hn G _ hConn hS T hT
  by_cases hd : T.diam ≤ 5
  · exact hDiam5 n k hk hn G hConn hS T hT hd
  · exact hDiam6 n k hk hn G hConn hS T hT hd

end OMA.R_aist_loebl_komlos_sos_conjecture_R1_H3_R1
