import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2.H1 := by
  classical
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro z _ hz
    exact ⟨∅, ∅, by simp, by simp, by simpa using hz⟩
  | @insert p U hp ih =>
    intro z primes hz
    have prime := primes p (Finset.mem_insert_self p U)
    have rest := fun q (hq : q ∈ U) => primes q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp] at hz
    obtain ⟨d, he⟩ := hz
    have divides : p ∣ z * d := he ▸ dvd_mul_right _ _
    rcases prime.dvd_mul.mp divides with hz | hd
    · obtain ⟨a, rfl⟩ := hz
      rw [Nat.mul_assoc] at he
      obtain ⟨V, W, dis, rfl, ha⟩ := ih a rest ⟨d, Nat.eq_of_mul_eq_mul_left prime.pos he⟩
      simp only [Finset.mem_union, not_or] at hp
      exact ⟨insert p V, W, Finset.disjoint_insert_left.mpr ⟨hp.2, dis⟩,
        by ext; simp, by rw [Finset.prod_insert hp.1, ha]⟩
    · obtain ⟨a, rfl⟩ := hd
      rw [mul_left_comm z p a] at he
      obtain ⟨V, W, dis, rfl, hz⟩ := ih z rest ⟨a, Nat.eq_of_mul_eq_mul_left prime.pos he⟩
      simp only [Finset.mem_union, not_or] at hp
      exact ⟨V, insert p W, Finset.disjoint_insert_right.mpr ⟨hp.1, dis⟩,
        by ext; simp, hz⟩
