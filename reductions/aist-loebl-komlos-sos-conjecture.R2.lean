import OMAStatements.S_aist_loebl_komlos_sos_conjecture
import Mathlib.Combinatorics.SimpleGraph.Diam

-- Reduction aist-loebl-komlos-sos-conjecture.R2 of Loebl–Komlós–Sós conjecture
-- Credit: @amsator
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Literature split (encoded, not re-proved):
* Piguet–Stein, arXiv:0712.3382 / Electron. J. Combin. 15 (2008), R106 —
  LKS for every tree of diameter at most 5 (and certain caterpillars).
* Remaining open core: trees with diameter ≥ 6.
* Related: Zhao (exact Loebl k = n/2 large n); approximate LKS
  Hladký–Komlós–Piguet–Simonovits–Stein–Szemerédi, arXiv:1211.3050.
* Open PR #137637 (R1 dense/small/sparse) is orthogonal; this R2 cuts by diameter.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R2

open SimpleGraph

/-- Piguet–Stein regime: every tree of diameter ≤ 5 embeds under the LKS degree hypothesis. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.diam ≤ 5 → Nonempty (T.Copy G)

/-- Open remainder: trees with diameter ≥ 6. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → ¬ (T.diam ≤ 5) → Nonempty (T.Copy G)

theorem main : H1 → H2 → type_of% @OMA.S_aist_loebl_komlos_sos_conjecture.main := by
  intro hDiam5 hDiam6 n k hn G _ hS T hT
  by_cases hd : T.diam ≤ 5
  · exact hDiam5 n k hn G hS T hT hd
  · exact hDiam6 n k hn G hS T hT hd

end OMA.R_aist_loebl_komlos_sos_conjecture_R2
