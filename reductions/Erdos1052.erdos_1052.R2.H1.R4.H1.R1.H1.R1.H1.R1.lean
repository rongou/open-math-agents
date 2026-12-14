import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → R_even.Nonempty → 3 ∉ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    7 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 8 * c_even →
    n.primeFactors.card ≤ K

def H2 : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1.H1 := by
  rintro ⟨K, hK⟩ h
  obtain ⟨M, hM⟩ := h K
  refine ⟨M, ?_⟩
  intro n hn S E c hS hE h3 ha hs hv hc hr q hq
  have hmem := (Finset.mem_filter.mp hq).1
  have hnpos := (Nat.mem_primeFactors.mp hmem).2.2
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hnpos)
    (Nat.ordProj_dvd n q)).trans (hM n hn (hK n hn hS hE h3 ha hs hv hc hr))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1_H1_R1
