import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1_H2_R1

open scoped BigOperators

/-- Each qualifying simple prime contributes a positive summand to the q-valuation of the balance product. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1_H2_R1.H3 := by
  intro n q hn hq
  set T := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ q ∣ 1 + p)
  have hfac := congrArg (fun m : ℕ => m.factorization q)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity)] at hfac
  calc
    T.card = ∑ _p ∈ T, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization q := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, he, hd⟩ := Finset.mem_filter.mp hp
      rw [he, pow_one]
      exact (hq.dvd_iff_one_le_factorization (by positivity)).mp hd
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = (2 * n).factorization q := hfac
