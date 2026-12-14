import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R2_H2_R1

/-- Prime divisors propagate from the fixed core through the successors of
547 and 9661. Credit for the two divisor chains: @ptc-prover-bot. -/
def H1 : Prop :=
  ∀ (a : ℕ) (S : Finset ℕ), 0 < a →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^7*139^2 : ℕ)) →
    (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*139^2)*(∏ p ∈ S, p) →
    ({5,19,23,137,151,547,4831,9661} : Finset ℕ) ⊆ S

/-- Finiteness for the residual prime products after cancelling both chains. -/
def H2 : Prop :=
  {a : ℕ | a % 6 ≠ 3 ∧ 20 ≤ a ∧ ∃ T : Finset ℕ, 6 ≤ T.card ∧
    (∀ p ∈ T, p.Prime ∧ ¬ p ∣ 2^a*(3^7*139^2 : ℕ) ∧
      p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)) ∧
    (2^a+1)*1048576*(∏ p ∈ T, (p+1)) =
      2^a*1565001*(∏ p ∈ T, p)}.Finite

lemma forced_primes : H1 := by
  intro a S _ hp E'
  have dvd_core : ∀ r : ℕ, r ∣ ((1+3^7)*(1+139^2) : ℕ) →
      r ∣ (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) :=
    fun r h => Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _
  have dvd_S : ∀ r p : ℕ, p ∈ S → r ∣ p+1 →
      r ∣ (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) :=
    fun r p hpS h => Dvd.dvd.mul_left (h.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x + 1) hpS)) _
  have mem_of : ∀ r : ℕ, r.Prime → r ∣ (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) →
      ¬ r ∣ 2^(a+1)*(3^7*139^2 : ℕ) → r ∈ S := by
    intro r hr hr2 hcop
    have hd : r ∣ 2^(a+1)*(3^7*139^2 : ℕ)*(∏ p ∈ S,p) := by
      rw [← E']
      exact hr2
    rcases (Nat.prime_iff.mp hr).dvd_or_dvd hd with h | h
    · exact absurd h hcop
    · obtain ⟨p, hpS, hdp⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hr (hp p hpS).1).mp hdp]
  have cop : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (3^7*139^2 : ℕ) → ¬ r ∣ 2^(a+1)*(3^7*139^2 : ℕ) := by
    intro r hr hr2 hc h
    rcases (Nat.prime_iff.mp hr).dvd_or_dvd h with h | h
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact hc h
  have force_core : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (3^7*139^2 : ℕ) →
      r ∣ ((1+3^7)*(1+139^2) : ℕ) → r ∈ S :=
    fun r hr h2 hc hd => mem_of r hr (dvd_core r hd) (cop r hr h2 hc)
  have force_S : ∀ r p : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (3^7*139^2 : ℕ) → p ∈ S → r ∣ p+1 → r ∈ S :=
    fun r p hr h2 hc hpS hd => mem_of r hr (dvd_S r p hpS hd) (cop r hr h2 hc)
  have m547 : 547 ∈ S := force_core 547 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m9661 : 9661 ∈ S := force_core 9661 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m137 : 137 ∈ S := force_S 137 547 (by norm_num) (by norm_num) (by norm_num) m547 (by norm_num)
  have m4831 : 4831 ∈ S := force_S 4831 9661 (by norm_num) (by norm_num) (by norm_num) m9661 (by norm_num)
  have m23 : 23 ∈ S := force_S 23 137 (by norm_num) (by norm_num) (by norm_num) m137 (by norm_num)
  have m151 : 151 ∈ S := force_S 151 4831 (by norm_num) (by norm_num) (by norm_num) m4831 (by norm_num)
  have m19 : 19 ∈ S := force_S 19 151 (by norm_num) (by norm_num) (by norm_num) m151 (by norm_num)
  have m5 : 5 ∈ S := force_S 5 19 (by norm_num) (by norm_num) (by norm_num) m19 (by norm_num)
  intro p h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h | h | h | h <;> subst p <;> assumption

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R2.H2 := by
  intro hforce hfin
  apply hfin.subset
  rintro a ⟨h6, ha, S, hcard, _, hp, hbal⟩
  obtain ⟨_, _, E⟩ := Core42255027.balance_of_test (by omega : 0 < a) hp hbal
  let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
  have hF : F ⊆ S := hforce a S (by omega) hp E
  have hc : F.card = 8 := by change ({5,19,23,137,151,547,4831,9661} : Finset ℕ).card = 8; decide
  refine ⟨h6, ha, S \ F, ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hF, hc]
    omega
  · intro p h
    obtain ⟨hs, hf⟩ := Finset.mem_sdiff.mp h
    exact ⟨(hp p hs).1, (hp p hs).2, hf⟩
  · have hs := Finset.prod_sdiff (f := fun p : ℕ => p+1) hF
    have ht := Finset.prod_sdiff (f := fun p : ℕ => p) hF
    rw [← hs, ← ht, pow_succ 2 a] at E
    have hsucc : (∏ p ∈ F, (p+1)) = 1545573558783836160 := by norm_num [F]
    have hprod : (∏ p ∈ F, p) = 1153972346669178815 := by norm_num [F]
    rw [hsucc, hprod] at E
    nlinarith only [E]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R2_H2_R1
