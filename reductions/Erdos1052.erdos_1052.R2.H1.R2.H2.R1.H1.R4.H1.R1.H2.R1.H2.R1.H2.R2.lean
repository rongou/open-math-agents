import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R2

-- Count the distinct exponents represented in an eligible residue class.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ a : ZMod p, ((n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧
      orderOf a ∣ n.factorization q + n.factorization q ∧
      ¬ orderOf a ∣ n.factorization q)).image (fun q => n.factorization q)).card ≤ B

-- Bound the multiplicity in a single exponent layer of the progression.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (e : ℕ), orderOf a ∣ e + e → ¬ orderOf a ∣ e →
      (n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧
        n.factorization q = e)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + B * A, ?_⟩
  intro n hn hc p hp ho hm he a
  specialize hA n hn hc p hp ho hm (by omega) a
  specialize hB n hn hc p hp ho hm (by omega) a
  let s := (n.primeFactors.filter (fun q => q ≠ p ∧ (q : ZMod p) = a ∧
      orderOf a ∣ n.factorization q + n.factorization q ∧
      ¬ orderOf a ∣ n.factorization q))
  let f := fun q : ℕ => n.factorization q
  have hf : ∀ e ∈ s.image f, (s.filter (fun q => f q = e)).card ≤ B := by
    intro e hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_, _, _, hd, hnd⟩ := Finset.mem_filter.mp hr
    apply le_trans _ (hB (f r) hd hnd)
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hs, heq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq, hqp, ha, _⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hq, hqp, ha, heq⟩
  calc
    s.card ≤ B * (s.image f).card := Finset.card_le_mul_card_image s B hf
    _ ≤ B * A := Nat.mul_le_mul_left B hA
    _ ≤ A + B + B * A := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R2
