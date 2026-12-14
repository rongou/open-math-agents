import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1.H1 := by
  intro n P hn hP
  let m := n / P ^ n.factorization P
  have hf : m.factorization = n.factorization.erase P := Nat.factorization_ordCompl n P
  have hs : m.primeFactors = n.primeFactors.erase P := by
    rw [← Nat.support_factorization, hf, Finsupp.support_erase, Nat.support_factorization]
  change (1 + P ^ n.factorization P) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 * n
  rw [hs, hf]
  calc
    _ = (1 + P ^ n.factorization P) *
        (∏ q ∈ n.primeFactors.erase P, (1 + q ^ n.factorization q)) := by
          congr 1
          exact Finset.prod_congr rfl fun q hq => by rw [Finsupp.erase_ne (Finset.mem_erase.mp hq).1]
    _ = _ := (Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) hP).trans
      (OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn)
