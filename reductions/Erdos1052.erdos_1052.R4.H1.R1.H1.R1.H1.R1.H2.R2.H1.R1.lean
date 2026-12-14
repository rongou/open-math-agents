import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2

/-! Count odd prime valuations in the shifted components of a unitary perfect number. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1

open Finset

-- Count components whose shifted prime power has an odd valuation at some
-- odd prime congruent to two modulo three.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => (n.primeFactors.filter (fun p =>
      p ≠ 2 ∧ p % 3 = 2 ∧ Odd ((q ^ n.factorization q + 1).factorization p))).Nonempty)).card ≤ A

-- Bound the number of such primes in one shifted component.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    (n.primeFactors.filter (fun p =>
      p ≠ 2 ∧ p % 3 = 2 ∧ Odd ((q ^ n.factorization q + 1).factorization p))).card ≤ B

lemma sum_shift_valuations {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (∑ q ∈ n.primeFactors, (q ^ n.factorization q + 1).factorization p) =
      n.factorization p := by
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  simp_rw [Nat.add_comm 1] at hbal
  have h2 : ¬ p ∣ 2 := fun h => hp2
    ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  rw [← Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero (q ^ n.factorization q)),
    hbal, Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2, zero_add]


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B + 1, fun n hn => ?_⟩
  let block := fun q : ℕ => n.primeFactors.filter (fun p =>
    p ≠ 2 ∧ p % 3 = 2 ∧ Odd ((q ^ n.factorization q + 1).factorization p))
  let S := n.primeFactors.filter (fun q => (block q).Nonempty)
  have hsize : (S.biUnion block).card ≤ A * B :=
    (Finset.card_biUnion_le_card_mul S block B (fun q hq =>
      hB n hn q (Finset.mem_filter.mp hq).1)).trans (Nat.mul_le_mul_right B (hA n hn))
  apply (Finset.card_le_card (t := insert 2 (S.biUnion block)) ?_).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hsize 1))
  intro p hp
  obtain ⟨hpn, hr, ho⟩ := Finset.mem_filter.mp hp
  by_cases hp2 : p = 2
  · exact Finset.mem_insert.mpr (Or.inl hp2)
  · rw [← sum_shift_valuations hn (Nat.prime_of_mem_primeFactors hpn) hp2] at ho
    have hex : ∃ q ∈ n.primeFactors, Odd ((q ^ n.factorization q + 1).factorization p) := by
      by_contra! he
      exact (Nat.not_even_iff_odd.mpr ho) (Finset.even_sum _ fun q hq =>
        Nat.not_odd_iff_even.mp (he q hq))
    obtain ⟨q, hq, hodd⟩ := hex
    have hb : p ∈ block q := Finset.mem_filter.mpr ⟨hpn, hp2, hr, hodd⟩
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_filter.mpr ⟨hq, ⟨p, hb⟩⟩, hb⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1
