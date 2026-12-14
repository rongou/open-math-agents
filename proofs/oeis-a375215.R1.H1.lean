import OMAReductions.R_oeis_a375215_R1

theorem OMA.solution : OMA.R_oeis_a375215_R1.H1 := by
  intro n hn hne
  obtain ⟨⟨a, b, c⟩, hx⟩ := hne
  simp only [OMA.S_oeis_a375215.solutions, Set.mem_setOf_eq] at hx
  obtain ⟨ha, hb, hc, heq⟩ := hx
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  refine ⟨k, ?_⟩
  have heq' : (a ^ 2 ^ k) ^ m + (b ^ 2 ^ k) ^ m = c := by
    rwa [← pow_mul, ← pow_mul]
  have hA1 : 1 < a ^ 2 ^ k := Nat.one_lt_pow (pow_ne_zero k two_ne_zero) ha.one_lt
  have hB1 : 1 < b ^ 2 ^ k := Nat.one_lt_pow (pow_ne_zero k two_ne_zero) hb.one_lt
  have hd : a ^ 2 ^ k + b ^ 2 ^ k ∣ c :=
    heq' ▸ hm.nat_add_dvd_pow_add_pow _ _
  generalize a ^ 2 ^ k = A at heq' hA1 hd
  generalize b ^ 2 ^ k = B at heq' hB1 hd
  rcases (Nat.dvd_prime hc).mp hd with h1 | h2
  · omega
  · by_contra hne
    have hm1 : m ≠ 1 := fun h => hne (by rw [h, mul_one])
    have hm3 : 1 < m := by
      obtain ⟨j, rfl⟩ := hm
      omega
    have h3 : A < A ^ m := (pow_one A).symm.trans_lt (Nat.pow_lt_pow_right hA1 hm3)
    have h4 : B ≤ B ^ m := Nat.le_self_pow (by omega) B
    omega

