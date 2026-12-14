import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2

/-! Count small support primes by their multiplicative orders modulo those primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2_H2_R1

/-- Bound the divisor count of twice a support exponent. -/
def H1 : Prop :=
  ∃ a : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    ∀ r ∈ n.primeFactors, (2 * n.factorization r).divisors.card ≤ a

/-- Bound the small support primes belonging to any single multiplicative order. -/
def H2 : Prop :=
  ∃ k c : ℕ, 2 ≤ k ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    ∀ r ∈ n.primeFactors, ∀ d ∈ (2 * n.factorization r).divisors,
      ((n.primeFactors.erase 2).filter fun p =>
        orderOf (r : ZMod p) = d ∧ p ^ k ≤ 1 + r ^ n.factorization r).card ≤ c

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2.H2 := by
  classical
  intro ⟨a, ha⟩ ⟨k, c, hk, hc⟩
  refine ⟨k, c * a, hk, ?_⟩
  intro n hn hrep r hr
  let e := n.factorization r
  let s := (n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ e ∧ p ^ k ≤ 1 + r ^ e
  have he : e ≠ 0 := Finsupp.mem_support_iff.mp (show r ∈ n.factorization.support from hr)
  change s.card ≤ c * a
  apply le_trans _ (Nat.mul_le_mul_left c (ha n hn hrep r hr))
  apply Finset.card_le_mul_card_image_of_maps_to (f := fun p : ℕ => orderOf (r : ZMod p))
  · intro p hp
    obtain ⟨_, hd, _⟩ := Finset.mem_filter.mp hp
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at hz
    apply Nat.mem_divisors.mpr
    refine ⟨orderOf_dvd_iff_pow_eq_one.mpr ?_, Nat.mul_ne_zero (by decide) he⟩
    change (r : ZMod p) ^ (2 * e) = 1
    have hneg : (r : ZMod p) ^ e = -1 := by linear_combination hz
    rw [Nat.mul_comm, pow_mul, hneg]
    ring
  · intro d hd
    apply le_trans _ (hc n hn hrep r hr d hd)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hps, hord⟩ := Finset.mem_filter.mp hp
    obtain ⟨hmem, _, hsmall⟩ := Finset.mem_filter.mp hps
    exact Finset.mem_filter.mpr ⟨hmem, hord, hsmall⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2_H2_R1
