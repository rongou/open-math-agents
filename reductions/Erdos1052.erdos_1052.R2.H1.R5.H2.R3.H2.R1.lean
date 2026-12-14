import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R1

open Finset

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p
    Nat.gcd C (∏ q ∈ n.primeFactors.filter (fun q => ¬ Even (n.factorization q)), (q + 1)) ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p
    Nat.gcd C (∏ q ∈ n.primeFactors.filter (fun q => ¬ Even (n.factorization q)), ((1 + q ^ n.factorization q) / (q + 1))) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n hn hs
  let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
    p ^ n.factorization p
  let S := n.primeFactors.filter (fun q => ¬ Even (n.factorization q))
  let L := ∏ q ∈ S, (q + 1)
  let K := ∏ q ∈ S, ((1 + q ^ n.factorization q) / (q + 1))
  have split : (∏ q ∈ S, (1 + q ^ n.factorization q)) = L * K := by
    unfold L K
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    have ho : Odd (n.factorization q) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hq).2
    have hd : q + 1 ∣ 1 + q ^ n.factorization q := by
      simpa only [one_pow, Nat.add_comm 1] using ho.nat_add_dvd_pow_add_pow q 1
    rw [Nat.mul_comm, Nat.div_mul_cancel hd]
  change Nat.gcd C (∏ q ∈ S, (1 + q ^ n.factorization q)) ≤ A * B
  rw [split]
  have hL : 0 < L := Finset.prod_pos fun q _ => Nat.succ_pos q
  have hO : 0 < ∏ q ∈ S, (1 + q ^ n.factorization q) := Finset.prod_pos fun q _ => by omega
  rw [split] at hO
  have hK : 0 < K := Nat.pos_of_mul_pos_left hO
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right C hL)
    (Nat.gcd_pos_of_pos_right C hK)) (gcd_mul_dvd_mul_gcd C L K)).trans
      (Nat.mul_le_mul (hA n hn hs) (hB n hn hs))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R1
