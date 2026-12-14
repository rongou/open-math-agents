import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => 5 ∣ 1 + q ^ n.factorization q)).card ≤ C

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 5 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨C, hC⟩ ⟨B, hB⟩
  refine ⟨C * B, fun n hn k hd => ?_⟩
  have hp : Nat.Prime 5 := by decide
  have hn0 := hn.2.ne'
  have hk := (Nat.factorization_le_iff_dvd (pow_ne_zero k hp.ne_zero)
    (mul_ne_zero (by decide) hn0)).mpr hd 5
  rw [Nat.factorization_pow_self hp, ← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn,
    Nat.factorization_prod_apply (fun q _ => by positivity)] at hk
  let S := n.primeFactors.filter (fun q => 5 ∣ 1 + q ^ n.factorization q)
  have he : (∑ q ∈ S, (1 + q ^ n.factorization q).factorization 5) =
      ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 5 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hs
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hdq => hs (Finset.mem_filter.mpr ⟨hq, hdq⟩)
  rw [← he] at hk
  calc
    k ≤ _ := hk
    _ ≤ ∑ _q ∈ S, B := Finset.sum_le_sum fun q hq =>
      hB n hn q (Finset.mem_filter.mp hq).1
    _ = S.card * B := by simp
    _ ≤ C * B := Nat.mul_le_mul_right B (hC n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
