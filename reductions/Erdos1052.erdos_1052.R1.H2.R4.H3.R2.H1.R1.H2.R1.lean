import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1

/-- Bound the number of odd-quotient divisor indices carrying a new prime of the level. -/
def H1 : Prop := by
  classical
  exact ∀ j : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ p ∈ n.primeFactors,
    ∃ D : Finset ℕ, D.card ≤ A ∧ ∀ d : ℕ,
      (∃ k : ℕ, Odd k ∧ n.factorization p = d * k) →
      (∃ q ∈ (1 + p ^ d).primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      (1 + q).factorization 2 = j ∧
      (∀ e < d, (∃ t : ℕ, Odd t ∧ d = e * t) → ¬ q ∣ 1 + p ^ e)) → d ∈ D

/-- Bound the primes of the level appearing for the first time at one divisor index. -/
def H2 : Prop := by
  classical
  exact ∀ j : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ p ∈ n.primeFactors,
    ∀ d : ℕ, (∃ k : ℕ, Odd k ∧ n.factorization p = d * k) →
    ((1 + p ^ d).primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      (1 + q).factorization 2 = j ∧
      (∀ e < d, (∃ t : ℕ, Odd t ∧ d = e * t) → ¬ q ∣ 1 + p ^ e))).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1.H2 := by
  classical
  intro hindices hprimes j
  obtain ⟨A, hA⟩ := hindices j
  obtain ⟨B, hB⟩ := hprimes j
  refine ⟨A * B, fun n hn hns p hp => ?_⟩
  let I := fun d : ℕ => ∃ k : ℕ, Odd k ∧ n.factorization p = d * k
  let F := fun d : ℕ => (1 + p ^ d).primeFactors.filter (fun q =>
      q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      (1 + q).factorization 2 = j ∧
      (∀ e < d, (∃ t : ℕ, Odd t ∧ d = e * t) → ¬ q ∣ 1 + p ^ e))
  obtain ⟨D, hD, hcover⟩ := hA n hn hns p hp
  let S := D.filter I
  apply le_trans (Finset.card_le_card (t := S.biUnion F) ?_)
  · calc
      (S.biUnion F).card ≤ ∑ d ∈ S, (F d).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ S, B := Finset.sum_le_sum fun d hd =>
        hB n hn hns p hp d (Finset.mem_filter.mp hd).2
      _ = S.card * B := by simp
      _ ≤ A * B := Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans hD)
  · intro q hq
    obtain ⟨hqmem, hne, hrep, hodd, hj⟩ := Finset.mem_filter.mp hq
    let P := fun d : ℕ => I d ∧ q ∣ 1 + p ^ d
    have hex : ∃ d, P d :=
      ⟨n.factorization p, ⟨1, by decide, by simp⟩, Nat.dvd_of_mem_primeFactors hqmem⟩
    let d := Nat.find hex
    obtain ⟨hi, hdvd⟩ := Nat.find_spec hex
    have hnew : ∀ e < d, (∃ t : ℕ, Odd t ∧ d = e * t) → ¬ q ∣ 1 + p ^ e := by
      rintro e he ⟨t, ht, hdt⟩ hdiv
      obtain ⟨k, hk, hak⟩ := hi
      exact Nat.find_min hex he ⟨⟨t * k, ht.mul hk, by rw [hak, ← mul_assoc, ← hdt]⟩, hdiv⟩
    have hprime : q ∈ (1 + p ^ d).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hqmem, hdvd, by positivity⟩
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
      ⟨hcover d hi ⟨q, hprime, hne, hrep, hodd, hj, hnew⟩, hi⟩,
      Finset.mem_filter.mpr ⟨hprime, hne, hrep, hodd, hj, hnew⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1
