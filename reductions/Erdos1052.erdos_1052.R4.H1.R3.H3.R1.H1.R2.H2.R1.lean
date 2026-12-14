import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H2_R1

-- Bound the number of distinct least factors of composite half-successors.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.divisors.filter (fun d => ¬ d.Prime ∧ d % 3 = 1 ∧
      n.factorization (2 * d - 1) = 1)).image Nat.minFac).card ≤ B

-- Bound the concentration of qualifying divisors among multiples of one prime.
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q.Prime →
    (n.divisors.filter (fun d => q ∣ d ∧ ¬ d.Prime ∧ d % 3 = 1 ∧
      n.factorization (2 * d - 1) = 1)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2.H2 := by
  rintro ⟨B, hB⟩ ⟨L, hL⟩
  refine ⟨L * B, fun n hn => ?_⟩
  let S := n.divisors.filter (fun d => ¬ d.Prime ∧ d % 3 = 1 ∧
    n.factorization (2 * d - 1) = 1)
  change S.card ≤ L * B
  apply le_trans (Finset.card_le_mul_card_image (f := Nat.minFac) S L ?_)
  · exact Nat.mul_le_mul_left L (hB n hn)
  intro q hq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
  have he := (Finset.mem_filter.mp ha).2.2.2
  have ha1 : a ≠ 1 := by
    rintro rfl
    simp at he
  apply le_trans (Finset.card_le_card ?_) (hL n hn _ (Nat.minFac_prime ha1))
  intro d hd
  obtain ⟨hs, hfac⟩ := Finset.mem_filter.mp hd
  obtain ⟨hdn, hprops⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hdn, hfac ▸ Nat.minFac_dvd d, hprops⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H2_R1
