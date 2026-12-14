import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H1_R1

/-- Bound the number of distinct sources of factors of three. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card →
    ((n.primeFactors.erase 3).filter (fun p =>
      3 ∣ 1 + p ^ n.factorization p)).card ≤ C

/-- Exclude one fixed power of three as a divisor of any single shifted power. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → ∀ p ∈ n.primeFactors.erase 3,
    ¬ 3 ^ (D + 1) ∣ 1 + p ^ n.factorization p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1.H1 := by
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨C * D, ?_⟩
  intro n hn h3 hk
  let T := n.primeFactors.erase 3
  let S := T.filter (fun p => 3 ∣ 1 + p ^ n.factorization p)
  let v := fun p : ℕ => (1 + p ^ n.factorization p).factorization 3
  have hs : S ⊆ T := Finset.filter_subset _ _
  have hsum : ∑ p ∈ S, v p = ∑ p ∈ T, v p := by
    apply Finset.sum_subset hs
    intro p hp hps
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => hps (Finset.mem_filter.mpr ⟨hp, hd⟩)
  have hv (p : ℕ) (hp : p ∈ S) : v p ≤ D := by
    by_contra! h
    apply hD n hn h3 hk p (hs hp)
    exact (pow_dvd_pow 3 h).trans (Nat.ordProj_dvd _ _)
  calc
    n.factorization 3 = ∑ p ∈ T, v p :=
      (OMA.R_Erdos1052_erdos_1052_R6_H2_R3.graham_three_adic_conservation hn h3).1.symm
    _ = ∑ p ∈ S, v p := hsum.symm
    _ ≤ ∑ p ∈ S, D := Finset.sum_le_sum hv
    _ = S.card * D := by simp
    _ ≤ C * D := Nat.mul_le_mul_right D (hC n hn h3 hk)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H1_R1
