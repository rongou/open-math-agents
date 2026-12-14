import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Count the occupied residue classes among the roots modulo p.
def H1 : Prop :=
  ∃ K B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
      ∀ e : ℕ, K < e →
        ((n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ e ∧
          n.factorization q = e)).image (fun q => q % p)).card ≤ B

-- Bound the number of prime divisors lying in one fixed root class.
def H2 : Prop :=
  ∃ K B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
      ∀ e : ℕ, K < e → ∀ a : ℕ,
        ((n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ e ∧
          n.factorization q = e)).filter (fun q => q % p = a)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨K, A, hA⟩ ⟨L, C, hC⟩
  refine ⟨max K L, A + C + A * C, ?_⟩
  intro n hn hfour p hp hodd hmod hlarge e he
  let S := (n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ e ∧
          n.factorization q = e))
  let f := fun q : ℕ => q % p
  have hi : (S.image f).card ≤ A :=
    hA n hn hfour p hp hodd hmod (by omega) e (by omega)
  have hf (a : ℕ) : (S.filter (fun q => f q = a)).card ≤ C :=
    hC n hn hfour p hp hodd hmod (by omega) e (by omega) a
  change S.card ≤ _
  calc
    S.card = ∑ a ∈ S.image f, (S.filter (fun q => f q = a)).card :=
      Finset.card_eq_sum_card_fiberwise (fun q hq => Finset.mem_image_of_mem f hq)
    _ ≤ ∑ _a ∈ S.image f, C := Finset.sum_le_sum (fun a _ => hf a)
    _ = (S.image f).card * C := by simp
    _ ≤ A * C := Nat.mul_le_mul_right C hi
    _ ≤ _ := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
