import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3

/-! Separate primes supplied twice by one factor from primes of multiplicity at least four. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H1_R1

/-- Bound primes of exponent two whose square is supplied by one shifted prime power. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ((n.primeFactors.erase 2).filter fun q => n.factorization q = 2 ∧
      ∃ p ∈ n.primeFactors, 2 ≤ (1 + p ^ n.factorization p).factorization q).card ≤ A

/-- Bound the number of distinct odd primes whose fourth powers divide the number. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ((n.primeFactors.erase 2).filter fun q => 4 ≤ n.factorization q).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3.H1 := by
  rintro ⟨A, hA⟩ ⟨C, hC⟩
  refine ⟨A + C, fun n hn hs => ?_⟩
  apply (Finset.card_le_card ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (hA n hn hs) (hC n hn hs)))
  intro q hq
  obtain ⟨hm, hall⟩ := Finset.mem_filter.mp hq
  obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hm
  have h := congrArg (fun m : ℕ => m.factorization q)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun p (_ : p ∈ n.primeFactors) =>
    (by positivity : 1 + p ^ n.factorization p ≠ 0)), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hne), zero_add] at h
  have he : Even (n.factorization q) := by
    rw [← h]
    exact Finset.even_sum _ hall
  have hpos : n.factorization q ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  by_cases h4 : 4 ≤ n.factorization q
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h4⟩)
  · obtain ⟨k, hk⟩ := he
    have h2 : n.factorization q = 2 := by omega
    apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨hm, h2, ?_⟩
    by_contra! hsmall
    have hz : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q = 0 := by
      intro p hmem
      obtain ⟨j, hj⟩ := hall p hmem
      have := hsmall p hmem
      omega
    exact hpos (h.symm.trans (Finset.sum_eq_zero hz))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H1_R1
