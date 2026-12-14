import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  classical
  intro a e u S hp balance
  let T := S.filter (fun q => 3 ∣ q + 1)
  have count : 3 ^ T.card ∣ ∏ p ∈ S, (1 + p) := by
    calc
      3 ^ T.card = ∏ _p ∈ T, 3 := by simp
      _ ∣ ∏ p ∈ T, (1 + p) := Finset.prod_dvd_prod_of_dvd _ _ fun p hm => by
        simpa [Nat.add_comm] using (Finset.mem_filter.mp hm).2
      _ ∣ ∏ p ∈ S, (1 + p) := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have cop : Nat.Coprime 3 (∏ p ∈ S, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hm
    exact (Nat.coprime_primes Nat.prime_three (hp p hm).1).mpr (Ne.symm (hp p hm).2)
  have hd := dvd_mul_of_dvd_right count u
  rw [balance] at hd
  have stripped := (cop.pow_left T.card).dvd_of_dvd_mul_right hd
  rw [← Nat.mul_assoc] at stripped
  have two : Nat.Coprime 3 2 := by decide
  have rest := ((two.mul_right (two.pow_right a)).pow_left T.card).dvd_of_dvd_mul_left stripped
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp rest
