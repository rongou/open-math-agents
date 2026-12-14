import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R3_H2_R1

/-- A bounded number of odd prime-power components suffice to supply every
odd prime missing from the two-power component sum. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∃ S : Finset ℕ, S ⊆ n.primeFactors.erase 2 ∧ S.card ≤ B ∧
      ∀ q ∈ (n.primeFactors.erase 2) \ (2 ^ padicValNat 2 n + 1 : ℕ).primeFactors,
        ∃ p ∈ S, q ∣ p ^ n.factorization p + 1

/-- Uniform bound on the number of missing primes supplied by any one
odd prime-power component. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ p ∈ n.primeFactors.erase 2,
      (((n.primeFactors.erase 2) \ (2 ^ padicValNat 2 n + 1 : ℕ).primeFactors).filter
        (fun q => q ∣ p ^ n.factorization p + 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R3.H2 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B * C, fun n hn hs hc => ?_⟩
  obtain ⟨S, hS, hsize, hcover⟩ := hB n hn hs hc
  let Q := (n.primeFactors.erase 2) \ (2 ^ padicValNat 2 n + 1 : ℕ).primeFactors
  let F := fun p : ℕ => Q.filter (fun q => q ∣ p ^ n.factorization p + 1)
  have sub : Q ⊆ S.biUnion F := by
    intro q hq
    obtain ⟨p, hp, hd⟩ := hcover q hq
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hq, hd⟩⟩
  calc
    Q.card ≤ (S.biUnion F).card := Finset.card_le_card sub
    _ ≤ ∑ p ∈ S, (F p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, C := Finset.sum_le_sum fun p hp => hC n hn hs hc p (hS hp)
    _ = S.card * C := by simp
    _ ≤ B * C := Nat.mul_le_mul_right C hsize

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R3_H2_R1
