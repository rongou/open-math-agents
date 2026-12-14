import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2_H2_R1

-- First control only the powerful part of the odd component.
def H1 : Prop :=
  ∃ S : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → n.factorization 3 = 1 →
    2 ≤ padicValNat 2 n →
    (∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      q ^ n.factorization q) ∈ S

-- With those prime powers fixed, bound the binary exponent while the
-- squarefree cofactor varies. The bound may depend on the fixed product.
def H2 : Prop :=
  ∀ d : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → n.factorization 3 = 1 →
    2 ≤ padicValNat 2 n →
    (∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      q ^ n.factorization q) = d → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2.H2 := by
  rintro ⟨S, hS⟩ h
  choose A hA using h
  refine ⟨S.sup A + 2, ?_⟩
  intro n hn hsq hthree ha
  have hd := hS n hn hsq hthree ha
  have hbound := (hA _ n hn hsq hthree ha rfl).trans (Finset.le_sup (f := A) hd)
  exact (Finset.card_filter_le _ _).trans
    ((OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn).trans (by omega))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2_H2_R1
