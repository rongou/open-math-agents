import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R2_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H1_R5 (balance_eq)

-- Lift the reduced exponent back to the full exponent and include the even divisor.
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → 0 < e →
    p ∣ 1 + q ^ (e % (p - 1)) → 2 * p ∣ 1 + q ^ e

-- After reserving the simple and dyadic unitary factors, bound the power
-- of the composite base that can still be extracted from the balance.
def H2 : Prop :=
  ∀ p : ℕ, ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    ∀ k : ℕ, (2 * p) ^ k * (∏ q ∈ n.primeFactors.filter
      (fun q => q = 2 ∨ n.factorization q = 1), (1 + q ^ n.factorization q)) ∣
        2 * n → k ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R2.H3 := by
  intro hlift hbudget p
  obtain ⟨b, hb⟩ := hbudget p
  refine ⟨b + 1, ?_⟩
  intro n hn hfour hp hodd hrep
  let T := n.primeFactors.filter (fun q => n.factorization q ≠ 1 ∧
    p ∣ 1 + q ^ (n.factorization q % (p - 1)))
  let U := T.erase 2
  let S := n.primeFactors.filter (fun q => q = 2 ∨ n.factorization q = 1)
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have hpow : (2 * p) ^ U.card ∣ ∏ q ∈ U, f q := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨hne, ht⟩ := Finset.mem_erase.mp hq
    obtain ⟨hq', _, hd⟩ := Finset.mem_filter.mp ht
    have he := Finsupp.mem_support_iff.mp (show q ∈ n.factorization.support from hq')
    exact hlift p q _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq') hodd hne (Nat.pos_of_ne_zero he) hd
  have hdis : Disjoint U S := by
    apply Finset.disjoint_left.mpr
    intro q hu hs
    obtain ⟨hne, ht⟩ := Finset.mem_erase.mp hu
    exact (Finset.mem_filter.mp hs).2.elim hne (Finset.mem_filter.mp ht).2.1
  have hsub : U ∪ S ⊆ n.primeFactors := by
    intro q hq
    rcases Finset.mem_union.mp hq with hu | hs
    · exact (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).1
    · exact (Finset.mem_filter.mp hs).1
  have hdiv : (2 * p) ^ U.card * (∏ q ∈ S, f q) ∣ 2 * n := by
    rw [← balance_eq hn]
    apply dvd_trans (mul_dvd_mul_right hpow _)
    rw [← Finset.prod_union hdis]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hbound := hb n hn hfour hp hodd hrep U.card hdiv
  change T.card ≤ b + 1
  by_cases htwo : 2 ∈ T
  · have := Finset.card_erase_add_one htwo
    dsimp [U] at hbound
    omega
  · simpa [U, Finset.erase_eq_of_notMem htwo] using hbound.trans (Nat.le_succ b)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R2_H3_R1
