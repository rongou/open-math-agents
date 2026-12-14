import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H2_R2

/-! Bound the total valuation outside one odd Euler factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H2_R2_H1_R1

-- Bound the number of Euler factors contributing to the support at five.
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Even (padicValNat 2 n) → 50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → ¬ 25 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 30 = 19) →
    (n.primeFactors.filter fun p => 5 ∣ 1 + p ^ n.factorization p).card ≤ C

-- Above a fixed power of five, the odd supplier is unique.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Even (padicValNat 2 n) → 50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → ¬ 25 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 30 = 19) →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors.erase 2,
      D < (1 + p ^ n.factorization p).factorization 5 →
      D < (1 + q ^ n.factorization q).factorization 5 → p = q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H2_R2.H1 := by
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨C * (D + 1), ?_⟩
  intro n hn he ha hm hd ht hw
  specialize hC n hn he ha hm hd ht hw
  specialize hD n hn he ha hm hd ht hw
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  let v := fun p : ℕ => (f p).factorization 5
  let s := n.primeFactors.filter fun p => 5 ∣ f p
  have hz (p : ℕ) (h : ¬ 5 ∣ f p) : v p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h
  have htwo : v 2 ≤ 1 := by
    by_contra! h
    have hh := (Nat.prime_five.pow_dvd_iff_le_factorization
      (show f 2 ≠ 0 by dsimp [f]; positivity)).mpr (show 2 ≤ v 2 by omega)
    exact ht (by simpa [f, Nat.factorization_def n Nat.prime_two, add_comm] using hh)
  have select : ∃ q ∈ n.primeFactors.erase 2, q ^ n.factorization q % 30 = 19 ∧
      ∀ p ∈ n.primeFactors.erase 2, p ≠ q → v p ≤ D := by
    by_cases hex : ∃ p ∈ n.primeFactors.erase 2, D < v p
    · obtain ⟨q, hq, hdeep⟩ := hex
      obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hq
      have h3 := hm q hqn hq2
      have ho : q ^ n.factorization q % 2 = 1 := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hqn).odd_of_ne_two hq2).pow
      have h5 : 5 ∣ f q := by
        by_contra h
        have := hz q h
        omega
      change 5 ∣ 1 + q ^ n.factorization q at h5
      refine ⟨q, hq, by omega, ?_⟩
      intro p hp hpq
      by_contra! h
      exact hpq (hD p hp q hq h hdeep)
    · obtain ⟨q, hq, hr⟩ := hw
      exact ⟨q, hq, hr, fun p hp _ => le_of_not_gt fun h => hex ⟨p, hp, h⟩⟩
  obtain ⟨q, hq, hr, hsmall⟩ := select
  refine ⟨q, hq, hr, ?_⟩
  have hqs : q ∈ s := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hq).2,
    show 5 ∣ 1 + q ^ n.factorization q by omega⟩
  have hsum := congrArg (fun m : ℕ => m.factorization 5)
    (OMA.R_Erdos1052_erdos_1052_R6_H3_R2.prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply] at hsum
  have hz2 : (2 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [hz2, zero_add] at hsum
  change ∑ p ∈ n.primeFactors, v p = n.factorization 5 at hsum
  have hfilter : ∑ p ∈ s, v p = ∑ p ∈ n.primeFactors, v p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hps
    exact hz p (fun h => hps (Finset.mem_filter.mpr ⟨hp, h⟩))
  rw [← hfilter, ← Finset.add_sum_erase _ _ hqs] at hsum
  have hb : ∑ p ∈ s.erase q, v p ≤ ∑ _p ∈ s.erase q, (D + 1) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpq, hps⟩ := Finset.mem_erase.mp hp
    by_cases h : p = 2
    · subst p
      omega
    · have := hsmall p (Finset.mem_erase.mpr ⟨h, (Finset.mem_filter.mp hps).1⟩) hpq
      omega
  simp only [Finset.sum_const, smul_eq_mul] at hb
  have hc : (s.erase q).card ≤ C := (Finset.card_le_card (Finset.erase_subset _ _)).trans hC
  have := hb.trans (Nat.mul_le_mul_right (D + 1) hc)
  change n.factorization 5 ≤ v q + C * (D + 1)
  omega

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H2_R2_H1_R1
