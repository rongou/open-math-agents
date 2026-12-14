import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2.H1 := by
  intro D V hD primes divides p hp
  let ne : V.Nonempty := ⟨p, hp⟩
  let m := V.max' ne
  have hm : m ∈ V := V.max'_mem ne
  have pm := (primes m hm).1
  have dm : m ∣ ∏ q ∈ V, q := Finset.dvd_prod_of_mem id hm
  apply (V.le_max' p hp).trans
  apply Nat.le_of_dvd hD
  rcases pm.dvd_mul.mp (dm.trans divides) with h | h
  · exact h
  · obtain ⟨q, hq, k, hk⟩ := (pm.prime.dvd_finsetProd_iff (fun n => n+1)).mp h
    have bound : q ≤ m := V.le_max' q hq
    have om := pm.odd_of_ne_two (primes m hm).2
    have oq := (primes q hq).1.odd_of_ne_two (primes q hq).2
    obtain ⟨a, ha⟩ := om
    obtain ⟨b, hb⟩ := oq
    have low := pm.two_le
    rcases k with _ | _ | k
    · simp at hk
    · simp at hk
      omega
    · have big : 2*m ≤ m*(k+2) := by
        rw [Nat.mul_add, Nat.mul_comm 2 m]
        omega
      change q+1 = m*(k+2) at hk
      rw [← hk] at big
      omega
