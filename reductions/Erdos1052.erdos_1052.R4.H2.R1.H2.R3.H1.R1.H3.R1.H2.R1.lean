import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1

-- The cyclotomic levels of orders 2 * 3 ^ j, for 2 ≤ j ≤ k + 1,
-- supply distinct primes congruent to one modulo nine.
def H1 : Prop :=
  ∀ q e k : ℕ, q.Prime → Odd e → 3 ^ (k + 1) ∣ e →
    k ≤ ((1 + q ^ e).primeFactors.filter (fun p => p % 9 = 1)).card

def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p % 9 = 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1.H2 := by
  rintro hlower ⟨C, hupper⟩
  refine ⟨(C + 1) + 1, ?_⟩
  intro n hn q hq _ he hd
  have hlocal : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact Finset.dvd_prod_of_mem _ hq
  have hsub : ((1 + q ^ n.factorization q).primeFactors.filter (fun p => p % 9 = 1)) ⊆
      n.primeFactors.filter (fun p => p % 9 = 1) := by
    intro p hp
    obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdiv := (Nat.dvd_of_mem_primeFactors hp).trans hlocal
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, ?_, hn.2.ne'⟩, hr⟩
    rcases hprime.dvd_mul.mp hdiv with ht | ht
    · have := Nat.dvd_prime Nat.prime_two |>.mp ht
      rcases this with h | h
      · exact (hprime.ne_one h).elim
      · subst p
        norm_num at hr
    · exact ht
  have hcount := hlower q _ (C + 1) (Nat.prime_of_mem_primeFactors hq) he hd
  exact (Nat.not_succ_le_self C) ((hcount.trans (Finset.card_le_card hsub)).trans (hupper n hn))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H3_R1_H2_R1
