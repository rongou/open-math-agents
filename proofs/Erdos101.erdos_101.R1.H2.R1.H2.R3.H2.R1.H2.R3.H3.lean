import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R3

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R3.H3 := by
  intro F
  conv_lhs => rw [F.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le ..).trans (le_trans ?_ (le_totalDegree hm))
  repeat' rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum fun j _ => by simp [Finsupp.tsub_apply]
