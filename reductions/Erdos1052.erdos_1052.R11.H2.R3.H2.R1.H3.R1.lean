import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1_H3_R1

-- A primitive divisor of the Mersenne number of exponent 2a has order 2a.
def H1 : Prop :=
  ∀ a : ℕ, 5 < a → ∃ q : ℕ, q.Prime ∧ a < q ∧ q ∣ 1 + 2 ^ a

-- Control the odd primes of the cofactor supplied by the unitary sum at two.
def H2 : Prop :=
  ∃ B : ℕ, ∀ b m : ℕ, 0 < b → 0 < m → ¬ 5 ∣ m →
    (1 + 5 ^ b) * (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) =
      2 * (5 ^ b * m) →
    ∀ q ∈ m.primeFactors, q ∣ 1 + 2 ^ m.factorization 2 → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1.H3 := by
  rintro hlarge ⟨B, hbound⟩
  refine ⟨max 5 B, ?_⟩
  intro b m hb hm hfive he
  by_cases ha : m.factorization 2 ≤ 5
  · exact ha.trans (le_max_left _ _)
  obtain ⟨q, hq, hlt, hd⟩ := hlarge _ (by omega : 5 < m.factorization 2)
  have htwo : 2 ∣ m := by
    by_contra hn
    exact ha (by simp [Nat.factorization_eq_zero_of_not_dvd hn])
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hm.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ m.factorization p) hmem
  have hr := hd.trans (hprod.trans (dvd_mul_left _ (1 + 5 ^ b)))
  rw [he] at hr
  have hqm : q ∣ m := by
    rcases hq.dvd_mul.mp hr with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    rcases hq.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 5) (hq.dvd_of_dvd_pow h)
      omega
    exact h
  exact hlt.le.trans ((hbound b m hb hm hfive he q
    (Nat.mem_primeFactors.mpr ⟨hq, hqm, hm.ne'⟩) hd).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H2_R1_H3_R1
