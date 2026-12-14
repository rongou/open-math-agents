import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1_H3_R1

-- A fixed finite prime support can contain the factors of only finitely
-- many numbers of the form two to the exponent plus one.
def H1 : Prop :=
  ∀ P : ℕ, ∃ B : ℕ, ∀ a : ℕ,
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q ≤ P) → a ≤ B

-- Bound the primes in the support of the admissible product solutions.
def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, ¬ 5 ∣ n →
    4 ≤ padicValNat 2 n → padicValNat 2 n % 4 ≠ 2 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4) →
    (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n →
    ∀ q ∈ n.primeFactors, q ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1.H3 := by
  rintro hs ⟨P, hP⟩
  obtain ⟨B, hB⟩ := hs (max 2 P)
  refine ⟨B, ?_⟩
  intro n h5 ha hr hp heq
  have hn : n ≠ 0 := fun h => h5 (h ▸ dvd_zero 5)
  have ht : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (dvd_iff_padicValNat_ne_zero hn).2 (by omega), hn⟩
  have hd : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p + 1) ht
  rw [Nat.factorization_def n Nat.prime_two] at hd
  apply hB
  intro q hq hdiv
  rcases hq.dvd_mul.mp (hdiv.trans hd) with h | h
  · exact (Nat.le_of_dvd (by decide) h).trans (le_max_left _ _)
  · exact (hP n h5 ha hr hp heq q (Nat.mem_primeFactors.mpr ⟨hq, h, hn⟩)).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R11_H2_R3_H3_R1_H3_R1
