import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ V : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ k : ℕ, 5 ^ k ∣ 2 * n → k ≤ V

def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => Even (n.factorization q) ∧
      5 ∣ q + 1 ∧ q + 1 ∣ 2 * n)).card ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨V, hV⟩ ⟨E, hE⟩
  refine ⟨V + E, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun q => Odd (n.factorization q) ∧ 5 ∣ q + 1)
  have hs : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hdiv : (∏ q ∈ S, (5 : ℕ)) ∣ ∏ q ∈ S, (1 + q ^ n.factorization q) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨ho, hd⟩ := (Finset.mem_filter.mp hq).2
    apply dvd_trans hd
    simpa only [one_pow, Nat.add_comm 1] using ho.nat_add_dvd_pow_add_pow q 1
  have hall := Finset.prod_dvd_prod_of_subset S n.primeFactors
    (fun q => 1 + q ^ n.factorization q) hs
  rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hall
  have hcount := hV n hn S.card (by simpa using dvd_trans hdiv hall)
  apply le_trans _ (Nat.add_le_add hcount (hE n hn))
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hp, h5, hd⟩ := Finset.mem_filter.mp hq
  rcases Nat.even_or_odd (n.factorization q) with he | ho
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, he, h5, hd⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, ho, h5⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
