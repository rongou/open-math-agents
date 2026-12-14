import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2_H1_R1.H2 := by
  intro c a U S hS heq p hp r hr hodd
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr1 : r ∣ 1 + p := Nat.dvd_of_mem_primeFactors hr
  have h1 : r ∣ U * ∏ q ∈ S, (1 + q) :=
    Dvd.dvd.mul_left (hr1.trans (Finset.dvd_prod_of_mem (fun q => 1 + q) hp)) U
  rw [heq] at h1
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) even_two
  have hn2 : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 h)
  rcases hrp.dvd_mul.1 h1 with h | h
  · rcases hrp.dvd_mul.1 h with h | h
    · exact absurd h hn2
    · rcases hrp.dvd_mul.1 h with h | h
      · exact absurd (hrp.dvd_of_dvd_pow h) hn2
      · exact Or.inl h
  · obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hrp.prime (fun q => q)).1 h
    right
    rw [(Nat.prime_dvd_prime_iff_eq hrp (hS q hq)).1 hrq]
    exact hq
