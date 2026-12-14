import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2.H1 := by
  classical
  intro r d S
  induction S using Finset.induction_on generalizing r with
  | empty =>
    intro _ hr
    exact ⟨r, by simpa using hr, ∅, by simp, by simp⟩
  | @insert p S hp ih =>
    intro primes hr
    have prime := primes p (Finset.mem_insert_self p S)
    have rest := fun q (hq : q ∈ S) => primes q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, mul_left_comm d p] at hr
    by_cases h : p ∣ r
    · obtain ⟨k, rfl⟩ := h
      obtain ⟨u, hu, T, hT, hk⟩ := ih k rest (Nat.dvd_of_mul_dvd_mul_left prime.pos hr)
      refine ⟨u, hu, insert p T, Finset.insert_subset_insert p hT, ?_⟩
      rw [Finset.prod_insert (fun ht => hp (hT ht)), hk, mul_left_comm]
    · have cop := (prime.coprime_iff_not_dvd.mpr h).symm
      obtain ⟨u, hu, T, hT, he⟩ := ih r rest (cop.dvd_of_dvd_mul_left hr)
      exact ⟨u, hu, T, hT.trans (Finset.subset_insert p S), he⟩
