import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      ∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        t < q → q ^ n.factorization q ∣ 1 + t ^ n.factorization t → n.primeFactors.card ≤ K

def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → n ≤ N

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1.H2 := by
  rintro ⟨K, hK⟩ hfinite
  obtain ⟨N, hN⟩ := hfinite K
  refine ⟨N, ?_⟩
  intro n hn hc q hq hmax t ht hlt hd
  have hmem := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hmem.2.2) hmem.2.1).trans
    (hN n hn (hK n hn hc q hq hmax t ht hlt hd))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R2
