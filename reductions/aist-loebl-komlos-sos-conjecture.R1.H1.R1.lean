import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R1
import Mathlib.Combinatorics.SimpleGraph.Diam

-- Reduction aist-loebl-komlos-sos-conjecture.R1.H1.R1 of step aist-loebl-komlos-sos-conjecture.R1.H1
-- Credit: @amsator
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Dense-regime cut of merged R1.H1 (`4 ≤ k`, `k + 2 ≤ n ≤ 2k`, `G.Connected`).

Literature packaging that unlocks real attack surfaces (not a trivial parity split):

* H1 — trees of diameter ≤ 5: Piguet–Stein (arXiv:0712.3382 / EJC 15 (2008) R106);
  the merged proof of R1.H2 (small-`k` sparse) already develops diam≤5 embedding
  machinery that can be retargeted here.
* H2 — exact Loebl line `n = 2 * k` with diam ≥ 6: Zhao’s theorem for large `n`
  (exact Loebl conjecture).
* H3 — remaining dense interior `k + 2 ≤ n < 2 * k` with diam ≥ 6.

Main: case on `T.diam ≤ 5`, then on `n = 2 * k`.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R1_H1_R1

open SimpleGraph

/-- Dense LKS for trees of diameter ≤ 5 (Piguet–Stein / H2 machinery). -/
def H1 : Prop :=
  ∀ (n k : ℕ), 4 ≤ k → k + 2 ≤ n → n ≤ 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.diam ≤ 5 → Nonempty (T.Copy G)

/-- Exact Loebl line `n = 2k` for trees of diameter ≥ 6 (Zhao for large n). -/
def H2 : Prop :=
  ∀ (n k : ℕ), 4 ≤ k → k + 2 ≤ n → n = 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → ¬ (T.diam ≤ 5) → Nonempty (T.Copy G)

/-- Dense interior `n < 2k` for trees of diameter ≥ 6. -/
def H3 : Prop :=
  ∀ (n k : ℕ), 4 ≤ k → k + 2 ≤ n → n < 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → ¬ (T.diam ≤ 5) → Nonempty (T.Copy G)

theorem main : H1 → H2 → H3 → OMA.R_aist_loebl_komlos_sos_conjecture_R1.H1 := by
  intro hDiam5 hZhao hInt n k hk hnDense hnHalf G _ hConn hS T hT
  by_cases hd : T.diam ≤ 5
  · exact hDiam5 n k hk hnDense hnHalf G hConn hS T hT hd
  · by_cases heq : n = 2 * k
    · exact hZhao n k hk hnDense heq G hConn hS T hT hd
    · have hlt : n < 2 * k := lt_of_le_of_ne hnHalf heq
      exact hInt n k hk hnDense hlt G hConn hS T hT hd

end OMA.R_aist_loebl_komlos_sos_conjecture_R1_H1_R1
