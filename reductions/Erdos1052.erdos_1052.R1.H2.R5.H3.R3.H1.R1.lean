import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H1_R1

/-- Bound the number of prime powers whose successor is divisible by p. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → 2 ≤ n.factorization p →
    (n.primeFactors.filter fun q => p ∣ 1 + q ^ n.factorization q).card ≤ K

/-- Bound the multiplicity contributed by any single prime power successor. -/
def H2 : Prop :=
  ∃ V : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → 2 ≤ n.factorization p →
    ∀ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3.H1 := by
  classical
  rintro ⟨K, hK⟩ ⟨V, hV⟩
  refine ⟨K * V, fun n p hn hp hp2 hmin he => ?_⟩
  let f (q : ℕ) := 1 + q ^ n.factorization q
  let S := n.primeFactors.filter fun q => p ∣ f q
  have hnd : ¬ p ∣ 2 := fun h => hp2
    ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) Nat.prime_two).mp h)
  have hprod := congrArg (fun m : ℕ => m.factorization p)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (n.primeFactors.prod f).factorization p = (2 * n).factorization p at hprod
  rw [Nat.factorization_prod_apply (by intro q _; dsimp [f]; omega),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hprod
  calc
    n.factorization p = ∑ q ∈ n.primeFactors, (f q).factorization p := hprod.symm
    _ = ∑ q ∈ S, (f q).factorization p := by
      apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
      intro q hq hnot
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun h => hnot (Finset.mem_filter.mpr ⟨hq, h⟩)
    _ ≤ ∑ _q ∈ S, V := Finset.sum_le_sum fun q hq =>
      hV n p hn hp hp2 hmin he q (Finset.mem_filter.mp hq).1
    _ = S.card * V := by simp
    _ ≤ K * V := Nat.mul_le_mul_right V (hK n p hn hp hp2 hmin he)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3_H1_R1
