import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H2_R1

-- Count contributing factors supplied by the single binary prime power.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((1 + 2 ^ n.factorization 2 : ℕ).primeFactors.filter
      (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card ≤ A

-- Count distinct contributing factors in the union of the odd-prime sources.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (((n.primeFactors.erase 2).biUnion (fun p =>
      (1 + p ^ n.factorization p).primeFactors)).filter
      (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, fun n hn => ?_⟩
  apply le_trans _ (Nat.add_le_add (ha n hn) (hb n hn))
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq, hc⟩ := Finset.mem_filter.mp hq
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2
  rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hd
  obtain ⟨p, hp, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
  have hmem : q ∈ (1 + p ^ n.factorization p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hprime, hdiv, by positivity⟩
  by_cases he : p = 2
  · subst p
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hc⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_erase.mpr ⟨he, hp⟩, hmem⟩, hc⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1_H2_R1
