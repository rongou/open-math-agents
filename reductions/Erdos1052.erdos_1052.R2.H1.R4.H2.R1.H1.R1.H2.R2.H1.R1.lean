import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1_H2_R2_H1_R1

-- Bound the power of two dividing the successor of each eligible base.
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let T := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    4 ≤ S.card → 3 ∉ T → 4 ≤ n.factorization 2 →
    ∀ q ∈ T, 2 ^ (q + 1).factorization 2 ≤ P

-- Bound the odd part of the same successor.
def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let T := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    4 ≤ S.card → 3 ∉ T → 4 ≤ n.factorization 2 →
    ∀ q ∈ T, (q + 1) / 2 ^ (q + 1).factorization 2 ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * A, ?_⟩
  intro n hn S T hS hthree htwo q hq
  have ha := hA n hn hS hthree htwo q hq
  have hb := hB n hn hS hthree htwo q hq
  have hd : 2 ^ (q + 1).factorization 2 ∣ q + 1 := Nat.ordProj_dvd _ _
  have h := Nat.mul_le_mul hb ha
  rw [Nat.div_mul_cancel hd] at h
  exact (Nat.le_succ q).trans h

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1_H2_R2_H1_R1
