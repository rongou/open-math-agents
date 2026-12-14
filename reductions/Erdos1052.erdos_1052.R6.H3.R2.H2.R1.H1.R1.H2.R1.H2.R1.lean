import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ^ n.factorization r % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n →
    (n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ B

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ^ n.factorization r % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n →
    ∀ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro hcount hsingle p hp hodd
  obtain ⟨C, hC⟩ := hcount p hp hodd
  obtain ⟨B, hB⟩ := hsingle p hp hodd
  refine ⟨C * B, ?_⟩
  intro n hn ha hr hm h25 h41
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  let S := n.primeFactors.filter (fun q => p ∣ f q)
  have hc : S.card ≤ C := hC n hn ha hr hm h25 h41
  have he := congrArg (fun m : ℕ => m.factorization p)
    (OMA.R_Erdos1052_erdos_1052_R6_H3_R2.prod_eq_two_mul hn)
  change (∏ q ∈ n.primeFactors, f q).factorization p = (2 * n).factorization p at he
  rw [Nat.factorization_prod (fun q _ => by dsimp [f]; positivity),
    Finsupp.finsetSum_apply, Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply] at he
  calc
    n.factorization p ≤ ∑ q ∈ n.primeFactors, (f q).factorization p := by omega
    _ = ∑ q ∈ S, (f q).factorization p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hout
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun hd => hout (Finset.mem_filter.mpr ⟨hq, hd⟩)
    _ ≤ ∑ _q ∈ S, B := Finset.sum_le_sum fun q hq =>
      hB n hn ha hr hm h25 h41 q (Finset.mem_filter.mp hq).1
    _ ≤ C * B := by simpa using Nat.mul_le_mul_right B hc

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1
