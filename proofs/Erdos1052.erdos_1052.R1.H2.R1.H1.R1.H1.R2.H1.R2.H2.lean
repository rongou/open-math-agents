import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R2
-- Credit: @josusanmartin
-- These are congruence facts: p = 3 mod 4 or 7 mod 8 forces 4 or 8 to divide p+1, and q^e = 1 mod 4 for q = 1 mod 4 or even e forces 1 + q^e = 2 mod 4.

lemma oma_two_pow_le_fact (x k : ℕ) (hx : x ≠ 0) (h : 2 ^ k ∣ x) : k ≤ x.factorization 2 :=
  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx).mp h

lemma oma_v2_one (x : ℕ) (h : x % 4 = 2) : x.factorization 2 = 1 := by
  have hx : x ≠ 0 := by omega
  apply le_antisymm
  · by_contra hc
    have h2 : 2 ≤ x.factorization 2 := by omega
    have h4 : 2 ^ 2 ∣ x := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx).mpr h2
    omega
  · exact oma_two_pow_le_fact x 1 hx (by omega)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R2.H2 := by
  intro n _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ _ h3
    exact oma_two_pow_le_fact (p + 1) 2 (by omega) (by omega)
  · intro p _ _ h7
    exact oma_two_pow_le_fact (p + 1) 3 (by omega) (by omega)
  · intro q _ h1
    apply oma_v2_one
    have : q ^ n.factorization q % 4 = 1 := by
      rw [Nat.pow_mod, h1]
      simp
    omega
  · intro q hq he
    have hq2 := Finset.mem_erase.mp hq
    have hqp := (Nat.mem_primeFactors.mp hq2.2).1
    have hodd : q % 2 = 1 := by
      rcases hqp.eq_two_or_odd with h | h
      · exact absurd h hq2.1
      · exact h
    obtain ⟨k, hk⟩ := he
    have hsq : q ^ 2 % 4 = 1 := by
      have hc : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rw [Nat.pow_mod]
      rcases hc with h | h <;> rw [h]
    have hpow : q ^ n.factorization q = (q ^ 2) ^ k := by
      rw [← pow_mul, hk]
      ring_nf
    apply oma_v2_one
    have : (q ^ 2) ^ k % 4 = 1 := by
      rw [Nat.pow_mod, hsq]
      simp
    omega
