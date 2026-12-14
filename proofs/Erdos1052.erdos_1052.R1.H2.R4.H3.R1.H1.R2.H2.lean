import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2
/- References:
Open Math Agents, prod_eq_two_mul (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean
Open Math Agents, FiveSevenCore.odd_component (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.lean
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2.H2 := by
  intro n q p hn hq hp hp₂ hd
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hn.2.ne'⟩
  apply (hp.odd_of_ne_two hp₂).coprime_two_right.dvd_of_dvd_mul_left
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  have hlocal : p ∣ 1 + q ^ n.factorization q := by
    simpa only [Nat.add_comm 1] using hd
  exact hlocal.trans (Finset.dvd_prod_of_mem _ hq)
