import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1

-- Count occupied residues among roots of a fixed exact order.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ d : ℕ, (((n.primeFactors.filter (fun q => q ≠ p ∧
      d ∣ n.factorization q + n.factorization q ∧ ¬ d ∣ n.factorization q)).image
        (fun q : ℕ => (q : ZMod p))).filter (fun a => orderOf a = d)).card ≤ B

-- Count prime factors in one progression with the required exponent divisibility.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ a : ZMod p, (n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧
      orderOf a ∣ n.factorization q + n.factorization q ∧
      ¬ orderOf a ∣ n.factorization q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + B * A, ?_⟩
  intro n hn hc p hp ho hm he d
  specialize hA n hn hc p hp ho hm (by omega) d
  specialize hB n hn hc p hp ho hm (by omega)
  let s := n.primeFactors.filter (fun q => q ≠ p ∧ orderOf (q : ZMod p) = d ∧
    d ∣ n.factorization q + n.factorization q ∧ ¬ d ∣ n.factorization q)
  let f := fun q : ℕ => (q : ZMod p)
  have hi : (s.image f).card ≤ A := by
    apply le_trans _ hA
    apply Finset.card_le_card
    intro a ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hq', hne, hd, hdiv⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨hq', hne, hdiv⟩, rfl⟩, hd⟩
  have hf : ∀ a ∈ s.image f, (s.filter (fun q => f q = a)).card ≤ B := by
    intro a _
    apply le_trans _ (hB a)
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hs, rfl⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq', hne, hd, hdiv⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hq', hne, rfl, hd.symm ▸ hdiv⟩
  calc
    s.card ≤ B * (s.image f).card := Finset.card_le_mul_card_image s B hf
    _ ≤ B * A := Nat.mul_le_mul_left B hi
    _ ≤ A + B + B * A := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1
