import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H2_R1

/-- Bound the residual multiplicity after accounting for the factor supplied by two. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q ∈ n.primeFactors →
    q % 3 = 1 → 3 ≤ n.factorization q → Odd (n.factorization q) →
    let r := ((1 + q ^ n.factorization q) / (1 + q)).minFac
    2 ≤ n.factorization r →
      n.factorization r ≤ (1 + 2 ^ n.factorization 2).factorization r + C

/-- Each distinct odd source consumes another copy beyond those supplied by two. -/
def H2 : Prop :=
  ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n → r.Prime → r ≠ 2 →
    ∀ T : Finset ℕ, T ⊆ n.primeFactors → 2 ∉ T →
    (∀ q ∈ T, r ∣ 1 + q ^ n.factorization q) →
    (1 + 2 ^ n.factorization 2).factorization r + T.card ≤ n.factorization r

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨C, hC⟩ hcount
  refine ⟨C, ?_⟩
  intro n hn
  dsimp only
  intro r hr he
  obtain ⟨a, ha, har⟩ := Finset.mem_image.mp hr
  obtain ⟨ha', hm, hE, ho⟩ := Finset.mem_filter.mp ha
  have hcap := hC n a hn ha' hm hE ho
  dsimp only at hcap
  change ((1 + a ^ n.factorization a) / (1 + a)).minFac = r at har
  rw [har] at hcap
  have hprime := OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1.quotient_prime
    (Nat.prime_of_mem_primeFactors ha') (by omega) hE ho
  dsimp only at hprime
  rw [har] at hprime
  apply Nat.le_of_add_le_add_left
  apply le_trans (hcount n r hn hprime.1 hprime.2.1 _ _ _ _) (hcap he)
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · intro h
    obtain ⟨ht, _⟩ := Finset.mem_filter.mp h
    have hm2 := (Finset.mem_filter.mp ht).2.1
    norm_num at hm2
  · intro q hq
    obtain ⟨ht, hqr⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hm', hE', ho'⟩ := Finset.mem_filter.mp ht
    exact hqr ▸ (OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1.quotient_prime
      (Nat.prime_of_mem_primeFactors hp) (by omega) hE' ho').2.2

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H2_R1
