import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2

/-! Count Mersenne primes by the factors in the completion equation. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2_H1_R1

/-- A Mersenne prime above three has odd order for the base two. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → 3 < p → p + 1 = 2 ^ (p + 1).log2 → ¬ p ∣ 2 ^ a + 1

/-- A bounded selection of shifts covers the Mersenne divisors occurring in shifts. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    ¬ 3 ∣ U →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      ∃ T ⊆ S, T.card ≤ K ∧ ∀ p ∈ S, p + 1 = 2 ^ (p + 1).log2 →
        (∃ q ∈ S, p ∣ 1 + q) → ∃ q ∈ T, p ∣ 1 + q

/-- A single shift has boundedly many Mersenne prime factors from the support. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    ¬ 3 ∣ U →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      ∀ q ∈ S, (S.filter (fun p => p + 1 = 2 ^ (p + 1).log2 ∧ p ∣ 1 + q)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2.H1 := by
  classical
  intro order cover localBound c hc hpow U hthree
  obtain ⟨B, hB⟩ := cover c hc hpow hthree
  obtain ⟨D, hD⟩ := localBound c hc hpow hthree
  refine ⟨(insert 3 U.primeFactors).card + B * D, ?_⟩
  intro a S ha hs hsub hp E
  obtain ⟨T, hTS, ht, hT⟩ := hB a S ha hs hsub hp E
  let F := fun q : ℕ => S.filter (fun p => p + 1 = 2 ^ (p + 1).log2 ∧ p ∣ 1 + q)
  have hu : U ≠ 0 := (Finset.prod_pos (fun p (_ : p ∈ c.primeFactors) =>
    show 0 < 1 + p ^ c.factorization p by omega)).ne'
  have incl : S.filter (fun p => p + 1 = 2 ^ (p + 1).log2) ⊆
      insert 3 U.primeFactors ∪ T.biUnion F := by
    intro p h
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp h
    have prime := (hp p hm).1
    have hd : p ∣ 2 * (2 ^ a * c) * ∏ q ∈ S, q :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hm) _
    rw [← E] at hd
    rcases prime.dvd_mul.mp hd with hhead | hshift
    · apply Finset.mem_union_left
      rcases prime.dvd_mul.mp hhead with htwo | hcore
      · have lower := (Finset.mem_Icc.mp (hsub hm)).1
        have eq : p = 3 := by
          by_contra hn
          exact order p a prime (by omega) he htwo
        simp [eq]
      · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨prime, hcore, hu⟩)
    · obtain ⟨q, hq, hdq⟩ := hT p hm he ((prime.prime.dvd_finsetProd_iff _).mp hshift)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q, hq, Finset.mem_filter.mpr ⟨hm, he, hdq⟩⟩)
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_biUnion_le_card_mul T F D
      (fun q hq => hD a S ha hs hsub hp E q (hTS hq))).trans (Nat.mul_le_mul_right D ht)) _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2_H1_R1
