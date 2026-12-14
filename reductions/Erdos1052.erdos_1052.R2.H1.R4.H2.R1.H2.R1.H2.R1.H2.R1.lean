import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

-- Count the prime powers whose unitary divisor sums contribute to q.
def H1 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    q ∈ R_odd → (n.primeFactors.filter (fun p => 0 < (1 + p ^ n.factorization p).factorization q)).card ≤ E

-- Bound the multiplicity contributed by a single unitary divisor sum.
def H2 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    q ∈ R_odd → ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1.H2 := by
  intro hcount hdepth q
  obtain ⟨C, hc⟩ := hcount q
  obtain ⟨D, hd⟩ := hdepth q
  refine ⟨C * D, ?_⟩
  intro n hn S R c hs hthree htwo hdiv hval hratio hq
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization q
  let T := n.primeFactors.filter (fun p => 0 < f p)
  have hC : T.card ≤ C := hc n hn hs hthree htwo hdiv hval hratio hq
  have hD := hd n hn hs hthree htwo hdiv hval hratio hq
  have hn0 := hn.2.ne'
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [← sum_udiv_eq_prod hn0]
    exact hsum
  have hv := congrArg (fun m : ℕ => m.factorization q) hbal
  simp only [Nat.factorization_prod_apply (g := fun p => 1 + p ^ n.factorization p)
    (fun p _ => by omega), Nat.factorization_mul (by decide : 2 ≠ 0) hn0,
    Finsupp.add_apply] at hv
  calc
    n.factorization q ≤ ∑ p ∈ n.primeFactors, f p := by dsimp [f]; omega
    _ = ∑ p ∈ T, f p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hout
      have : ¬ 0 < f p := fun h => hout (Finset.mem_filter.mpr ⟨hp, h⟩)
      omega
    _ ≤ ∑ _p ∈ T, D := Finset.sum_le_sum fun p hp => hD p (Finset.mem_filter.mp hp).1
    _ = T.card * D := by simp
    _ ≤ C * D := Nat.mul_le_mul_right _ hC

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1
