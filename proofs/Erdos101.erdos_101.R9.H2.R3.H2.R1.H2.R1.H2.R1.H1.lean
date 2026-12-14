import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting

-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2.H1,
-- solved in proofs/Erdos101.erdos_101.R9.H2.R3.H2.R1.H2.R1.H2.R2.H1.lean (LTS 8df6f28). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos101.erdos_101.R9.H2.R3.H2.R1.H2.R1.H2.R2.H1.lean (via LTS Wiki)

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro S L D t
  dsimp only
  intro _ full single rich
  let P := S.filter fun q => q.1 ∈ D
  let r := fun (q l : ℝ × ℝ) => q.2 = l.1 * q.1 + l.2
  have points : P.card = D.card * 3 :=
    (sum_card_fiberwise_eq_card_filter S D Prod.fst).symm.trans (sum_const_nat full)
  have lower : ∀ q ∈ P, t ≤ ((L.bipartiteAbove r q).card : ℝ) := by
    intro q hq
    exact (rich q (mem_filter.mp hq).1 (mem_filter.mp hq).2).le
  have upper : ∀ l ∈ L, ((P.bipartiteBelow r l).card : ℝ) ≤ 1 := by
    intro l hl
    have h : (P.bipartiteBelow r l).card = 1 := by
      simpa only [P, bipartiteBelow, filter_filter, r] using single l hl
    simp [h]
  have bound := card_nsmul_le_card_nsmul r lower upper
  simpa [nsmul_eq_mul, points, mul_comm] using bound
