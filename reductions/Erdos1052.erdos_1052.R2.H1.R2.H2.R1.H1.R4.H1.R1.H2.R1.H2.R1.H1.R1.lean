import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1

-- The roots of a fixed positive order satisfy a polynomial of that degree.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ d : ℕ, 0 < d → ∀ s : Finset (ZMod p),
    (s.filter (fun a => orderOf a = d)).card ≤ d

-- Uniform sparsity of prime factors with large exponent when p also has large exponent.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → C < n.factorization p →
    (n.primeFactors.filter (fun q => q ≠ p ∧ C < n.factorization q)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1.H1 := by
  intro hroots
  rintro ⟨C, htail⟩
  refine ⟨C + C, ?_⟩
  intro n hn hc p hp ho hm he d
  by_cases hd : 0 < d ∧ d ≤ C + C
  · exact (hroots p hp d hd.1 _).trans hd.2
  specialize htail n hn hc p hp ho hm (by omega)
  apply le_trans (Finset.card_filter_le _ _)
  apply le_trans Finset.card_image_le
  apply le_trans _ (htail.trans (by omega : C ≤ C + C))
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq, hne, hdiv, hnot⟩ := Finset.mem_filter.mp hq
  apply Finset.mem_filter.mpr
  refine ⟨hq, hne, ?_⟩
  have hpos : 0 < n.factorization q := by
    by_contra! hz
    exact hnot (by simp [Nat.eq_zero_of_le_zero hz])
  have hle := Nat.le_of_dvd (by omega : 0 < n.factorization q + n.factorization q) hdiv
  have hdpos : 0 < d := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hdiv
    omega
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1
