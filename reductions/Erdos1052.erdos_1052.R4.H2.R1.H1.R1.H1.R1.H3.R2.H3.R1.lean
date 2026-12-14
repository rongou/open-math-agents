import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2_H3_R1

-- A primitive divisor at order twice a positive power of five.
def H1 : Prop :=
  ∀ q e k : ℕ, q.Prime → 0 < e → 0 < k → 5 ^ k ∣ e →
    ∃ p : ℕ, p.Prime ∧ p ∣ 1 + q ^ e ∧ 5 ^ k ∣ p - 1

-- Limit the depth of the congruence to one among odd prime divisors.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p k : ℕ, p.Prime → p ∣ n → 5 ^ k ∣ p - 1 → k ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2.H3 := by
  rintro hprim ⟨C, hC⟩
  refine ⟨C, fun n hn q hq _ => ?_⟩
  let e := n.factorization q
  let k := e.factorization 5
  change k ≤ C
  by_cases hk : k = 0
  · simp [hk]
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have he : 0 < e := hqprime.factorization_pos_of_dvd hn.2.ne'
    (Nat.mem_primeFactors.mp hq).2.1
  obtain ⟨p, hp, hpd, hmod⟩ := hprim q e k hqprime he (Nat.pos_of_ne_zero hk)
    (Nat.ordProj_dvd e 5)
  have hd := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hq
  rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hd
  rcases hp.dvd_mul.mp (dvd_trans hpd hd) with htwo | hn'
  · have hpeq := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp htwo
    rcases hpeq with h | h
    · exact (hp.ne_one h).elim
    · subst p
      have hfive : 5 ∣ 5 ^ k := dvd_pow_self 5 hk
      have hbad := dvd_trans hfive hmod
      norm_num at hbad
  · exact hC n hn p k hp hn' hmod

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H3_R2_H3_R1
