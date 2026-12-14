import OMAStatements.S_aist_loebl_komlos_sos_conjecture

-- Reduction aist-loebl-komlos-sos-conjecture.R8 of Loebl–Komlós–Sós conjecture
-- Credit: @amsator
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Parity-of-`k` cut orthogonal to diam R2–R3, star R4, path R5, dense R6, spanning R7.

Literature: LKS induction and approximate embeddings often treat even/odd tree orders
separately (tree on `k+1` vertices); Zhao’s exact Loebl regime and Piguet–Stein
diameter arguments are uniform in parity, but the split is a standard packaging
that yields checkable H-goals pending merges of earlier R*.

* H1 — `Even k`.
* H2 — `Odd k`.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R8

open SimpleGraph

/-- LKS when `k` is even. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n → Even k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → Nonempty (T.Copy G)

/-- LKS when `k` is odd. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n → Odd k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → Nonempty (T.Copy G)

theorem main : H1 → H2 → type_of% @OMA.S_aist_loebl_komlos_sos_conjecture.main := by
  intro hEven hOdd n k hn G _ hS T hT
  cases Nat.even_or_odd k with
  | inl h => exact hEven n k hn h G hS T hT
  | inr h => exact hOdd n k hn h G hS T hT

end OMA.R_aist_loebl_komlos_sos_conjecture_R8
