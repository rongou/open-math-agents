import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1_H3_R1.H1 := by
  intro n r hn hr T hT hdiv
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization r) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply] at hfac
  calc
    T.card = ∑ _q ∈ T, 1 := by simp
    _ ≤ ∑ q ∈ T, (1 + q ^ n.factorization q).factorization r := by
      refine Finset.sum_le_sum fun q hq => ?_
      exact (hr.dvd_iff_one_le_factorization (by positivity)).mp (hdiv q hq)
    _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization r :=
      Finset.sum_le_sum_of_subset hT
    _ = (2 * n).factorization r := hfac
