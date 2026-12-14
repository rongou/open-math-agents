import OMAStatements.S_aist_loebl_komlos_sos_conjecture

-- Reduction aist-loebl-komlos-sos-conjecture.R6 of Loebl–Komlós–Sós conjecture
-- Credit: @amsator
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Dense / sparse cut orthogonal to diameter R2–R3, star R4, path R5.

Literature: Loebl’s original conjecture is the dense regime `k = n/2` (exact for large n
by Zhao). The approximate LKS of Hladký–Komlós–Piguet–Simonovits–Stein–Szemerédi
(arXiv:1211.3050) also targets linear-density `k = Θ(n)`. The sparse side `2k < n`
is the harder residual intersecting R1.H3 / diam≥6 work.

* H1 — dense: `n ≤ 2 * k`.
* H2 — sparse: `2 * k < n`.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R6

open SimpleGraph

/-- LKS in the dense / Loebl regime `n ≤ 2k`. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n → n ≤ 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → Nonempty (T.Copy G)

/-- LKS in the sparse regime `2k < n`. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → Nonempty (T.Copy G)

theorem main : H1 → H2 → type_of% @OMA.S_aist_loebl_komlos_sos_conjecture.main := by
  intro hDense hSparse n k hn G _ hS T hT
  by_cases hd : n ≤ 2 * k
  · exact hDense n k hn hd G hS T hT
  · exact hSparse n k hn (lt_of_not_ge hd) G hS T hT

end OMA.R_aist_loebl_komlos_sos_conjecture_R6
