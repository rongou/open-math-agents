import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R3

/-!
The partial derivative does not raise the total degree: write `F` as the sum of its monomials; the
derivative of `monomial m c` is `monomial (m - single i 1) (c * m i)`, whose degree is at most that of `m`.
-/

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R3.H2 := by
  intro F
  conv_lhs => rw [F.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hm))
  simp [Finsupp.sum_fintype]
