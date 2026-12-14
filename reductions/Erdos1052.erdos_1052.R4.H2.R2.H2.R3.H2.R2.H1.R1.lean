import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H2_R2_H1_R1

/-- Each fixed odd prime has bounded valuation on unitary perfect numbers. -/
def H1 : Prop :=
  ∃ b : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p : ℕ, p.Prime → p ≠ 2 → n.factorization p ≤ b p

/-- Two distinct sources and their common prime divisor cannot all grow arbitrarily large. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, q ≠ r →
      ∀ p : ℕ, p.Prime → p ∣ 1 + q ^ n.factorization q →
        p ∣ 1 + r ^ n.factorization r → min p (min q r) ≤ T

lemma source_count {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (ho : p ≠ 2) :
    (n.primeFactors.filter fun q => p ∣ 1 + q ^ n.factorization q).card ≤ n.factorization p := by
  let F := n.primeFactors.filter fun q => p ∣ 1 + q ^ n.factorization q
  have hd : p ^ F.card ∣ 2 * n := calc
    p ^ F.card = ∏ _q ∈ F, p := by rw [Finset.prod_const]
    _ ∣ ∏ q ∈ F, (1 + q ^ n.factorization q) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    _ ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hc := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp hd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two] at hc
  simpa [Finsupp.single_apply, ho, Ne.symm ho] using hc

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H2_R2.H1 := by
  classical
  rintro ⟨b, hb⟩ ⟨T, hT⟩
  let I := Finset.range (T + 1)
  let P := I.filter fun p => p.Prime ∧ p ≠ 2
  refine ⟨I.card + ∑ p ∈ P, b p, ?_⟩
  intro n hn
  let F := fun p : ℕ => n.primeFactors.filter fun q => p ∣ 1 + q ^ n.factorization q
  let L := n.primeFactors ∩ I
  refine ⟨L ∪ P.biUnion F, ?_, ?_, ?_⟩
  · apply Finset.union_subset
    · exact Finset.inter_subset_left
    · intro q hq
      obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp hq
      exact (Finset.mem_filter.mp h).1
  · apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add (Finset.card_le_card Finset.inter_subset_right)
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro p h
    obtain ⟨_, hp, ho⟩ := Finset.mem_filter.mp h
    exact (source_count hn hp ho).trans (hb n hn p hp ho)
  · intro q hq r hr hne hqs hrs p hp hd
    by_contra ho
    have large (s : ℕ) (hs : s ∈ n.primeFactors) (hout : s ∉ L ∪ P.biUnion F) : T < s := by
      by_contra! h
      exact hout (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hs, Finset.mem_range.mpr (by omega)⟩))
    have hq' := large q hq hqs
    have hr' := large r hr hrs
    have dq := hd.trans (Nat.gcd_dvd_left _ _)
    have dr := hd.trans (Nat.gcd_dvd_right _ _)
    have h := hT n hn q hq r hr hne p hp dq dr
    have hpI : p ∈ I := Finset.mem_range.mpr (by omega)
    exact hqs (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hpI, hp, ho⟩, Finset.mem_filter.mpr ⟨hq, dq⟩⟩))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H2_R2_H1_R1
