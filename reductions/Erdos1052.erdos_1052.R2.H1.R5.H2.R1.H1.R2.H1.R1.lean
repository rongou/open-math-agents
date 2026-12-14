import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    n.factorization 3 ≤ 1 → 3 ≤ n.factorization 2 →
    ∀ p ∈ n.primeFactors, p ≠ 2 → 2 ≤ n.factorization p →
      (n.primeFactors.filter (fun q => 0 < (1 + q ^ n.factorization q).factorization p)).card ≤ D

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    n.factorization 3 ≤ 1 → 3 ≤ n.factorization 2 →
    ∀ p ∈ n.primeFactors, p ≠ 2 → 2 ≤ n.factorization p →
      ∀ q ∈ n.primeFactors, p ^ (1 + q ^ n.factorization q).factorization p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H1_R2.H1 := by
  rintro ⟨D, hD⟩ ⟨B, hB⟩
  refine ⟨(B + 1) ^ D, ?_⟩
  intro n hn hs h3 h2 p hp hodd he
  let v := fun q : ℕ => (1 + q ^ n.factorization q).factorization p
  let donors := n.primeFactors.filter (fun q => 0 < v q)
  have hcard : donors.card ≤ D := hD n hn hs h3 h2 p hp hodd he
  have hsum : ∑ q ∈ n.primeFactors, v q = n.factorization p := by
    have hbal := congrArg (fun m : ℕ => m.factorization p)
      (OMA.R_Erdos1052_erdos_1052_R2_H1_R5.balance_eq hn)
    simpa only [v, Nat.factorization_prod (fun (q : ℕ) (_ : q ∈ n.primeFactors) => (by omega : 1 + q ^ n.factorization q ≠ 0)),
      Finsupp.finsetSum_apply, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
      Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two,
      Finsupp.single_eq_of_ne hodd, zero_add] using hbal
  have hrestrict : ∑ q ∈ donors, v q = ∑ q ∈ n.primeFactors, v q := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    by_contra! h
    exact hnot (Finset.mem_filter.mpr ⟨hq, by omega⟩)
  calc
    p ^ n.factorization p = ∏ q ∈ donors, p ^ v q := by
      rw [Finset.prod_pow_eq_pow_sum, hrestrict, hsum]
    _ ≤ ∏ _q ∈ donors, (B + 1) := by
      apply Finset.prod_le_prod'
      intro q hq
      exact (hB n hn hs h3 h2 p hp hodd he q (Finset.mem_filter.mp hq).1).trans (Nat.le_succ B)
    _ = (B + 1) ^ donors.card := Finset.prod_const _
    _ ≤ (B + 1) ^ D := Nat.pow_le_pow_right (by omega) hcard

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H1_R2_H1_R1
