import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3

/-! Count bottom endpoints using Mersenne prime factors and the multiplicities of repeated odd primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R3

/-- Uniform count of prime divisors with a power of two as successor. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => (q + 1).primeFactors ⊆ {2})).card ≤ M

/-- Uniform total multiplicity of the repeated odd prime divisors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      n.factorization p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3.H1 := by
  classical
  rintro ⟨M, hM⟩ ⟨B, hB⟩
  refine ⟨M + B, ?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := n.primeFactors.filter (fun q => (q + 1).primeFactors ⊆ {2})
  let F := fun p : ℕ => S.filter (fun q => p ∣ q + 1)
  let g := fun q : ℕ => 1 + q ^ n.factorization q
  have hg : ∀ q ∈ S, g q = q + 1 := by
    intro q hq
    simp [g, (Finset.mem_filter.mp hq).2.2, Nat.add_comm]
  have bal : ∏ q ∈ n.primeFactors, g q = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have cover : S.filter (fun q => ∀ p ∈ S, ¬ p ∣ q + 1) ⊆ T ∪ R.biUnion F := by
    intro q hq
    obtain ⟨hs, hbot⟩ := Finset.mem_filter.mp hq
    have hqn := (Finset.mem_filter.mp hs).1
    apply Finset.mem_union.mpr
    by_cases ht : (q + 1).primeFactors ⊆ {2}
    · exact Or.inl (Finset.mem_filter.mpr ⟨hqn, ht⟩)
    right
    obtain ⟨p, hp, hout⟩ := Finset.not_subset.mp ht
    have hp2 : p ≠ 2 := by simpa using hout
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hdprod := Finset.dvd_prod_of_mem g hqn
    rw [bal, hg q hs] at hdprod
    have hpn := (hpp.dvd_mul.mp (hd.trans hdprod)).resolve_left
      (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h))
    have hm := Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn.2.ne'⟩
    have he : n.factorization p ≠ 1 := fun he =>
      hbot p (Finset.mem_filter.mpr ⟨hm, hp2, he⟩) hd
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hm, hp2, he⟩,
      Finset.mem_filter.mpr ⟨hs, hd⟩⟩
  have load : ∀ p ∈ R, (F p).card ≤ n.factorization p := by
    intro p hp
    obtain ⟨hm, hp2, _⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hm
    have hsub : F p ⊆ n.primeFactors :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hd := Finset.prod_dvd_prod_of_subset _ _ g hsub
    rw [bal] at hd
    have each : ∀ q ∈ F p, p ∣ g q := by
      intro q hq
      obtain ⟨hs, hdiv⟩ := Finset.mem_filter.mp hq
      rwa [hg q hs]
    have power : p ^ (F p).card ∣ 2 * n := by
      simpa using (Finset.prod_dvd_prod_of_dvd (fun _ => p) g each).trans hd
    have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hpp.ne_zero)
      (mul_ne_zero (by decide) hn.2.ne')).mpr power p
    simpa [hpp.factorization_pow, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
      Nat.prime_two.factorization, hp2] using hv
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hM n hn) (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum load).trans (hB n hn)))))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3_H1_R3
