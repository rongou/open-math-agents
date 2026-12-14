import OMAStatements.S_aist_loebl_komlos_sos_conjecture
import Mathlib.Combinatorics.SimpleGraph.Diam

-- Reduction aist-loebl-komlos-sos-conjecture.R3 of Loebl–Komlós–Sós conjecture
-- Credit: @amsator
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Finer diameter cut than R2 (receipt 65432), matching the literature stack:

* H1 — diameter ≤ 4: Barr–Johansson; independently Sun (LKS for diam ≤ 4).
  Diam ≤ 3 is elementary (stars / double stars).
* H2 — diameter = 5: Piguet–Stein, arXiv:0712.3382 / EJC 15 (2008) R106
  (main new case of that paper).
* H3 — diameter ≥ 6: open core (plus certain caterpillars in Piguet–Stein Thm 3,
  not encoded here).

Orthogonal to R1 PR #137637 (dense / k≤7 / sparse) and to R2 (≤5 vs ≥6).
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R3

open SimpleGraph

/-- Barr–Johansson / Sun: LKS for trees of diameter ≤ 4. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.diam ≤ 4 → Nonempty (T.Copy G)

/-- Piguet–Stein core: diameter exactly 5. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.diam = 5 → Nonempty (T.Copy G)

/-- Open remainder: diameter ≥ 6. -/
def H3 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → 6 ≤ T.diam → Nonempty (T.Copy G)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_aist_loebl_komlos_sos_conjecture.main := by
  intro h4 h5 h6 n k hn G _ hS T hT
  -- Trees are connected ⇒ diam = 0 only for trivial; use trichotomy on diam.
  have hconn : T.Connected := hT.connected
  have hne : T.ediam ≠ ⊤ := (T.connected_iff_ediam_ne_top).1
    (by
      -- Fin (k+1) is Finite and nonempty for trees
      have : Nonempty (Fin (k + 1)) := Fin.pos_iff_nonempty.mp (Nat.succ_pos _)
      exact hconn)
  -- Compare diam to 4 and 5.
  by_cases hle4 : T.diam ≤ 4
  · exact h4 n k hn G hS T hT hle4
  · by_cases heq5 : T.diam = 5
    · exact h5 n k hn G hS T hT heq5
    · have hge6 : 6 ≤ T.diam := by
        have : 4 < T.diam := Nat.lt_of_not_ge hle4
        omega
      exact h6 n k hn G hS T hT hge6

end OMA.R_aist_loebl_komlos_sos_conjecture_R3
