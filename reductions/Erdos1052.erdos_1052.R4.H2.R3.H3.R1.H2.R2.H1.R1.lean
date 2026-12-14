import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R2_H1_R1

open Finset

/-- Bound the number of divisors of twice a component exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → ∀ r ∈ n.primeFactors,
    (2 * n.factorization r).divisors.card ≤ A

/-- Bound the number of prime squares of a fixed multiplicative order coprime
to the prime, for an order dividing twice a component exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → ∀ r ∈ n.primeFactors,
    ∀ d ∈ (2 * n.factorization r).divisors, ∀ S : Finset ℕ,
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ d ∧ orderOf (r : ZMod (q ^ 2)) = d) →
      S.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R2.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * A, ?_⟩
  intro n hn r hr
  let e := n.factorization r
  let T := n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬ q ∣ e ∧ q ^ 2 ∣ 1 + r ^ e)
  let f (q : ℕ) := orderOf (r : ZMod (q ^ 2))
  have maps (q : ℕ) (hq : q ∈ T) : f q ∈ (2 * e).divisors := by
    obtain ⟨_, _, hqe, hs⟩ := mem_filter.mp hq
    have he : e ≠ 0 := fun hz => hqe (hz ▸ dvd_zero q)
    apply Nat.mem_divisors.mpr
    refine ⟨orderOf_dvd_of_pow_eq_one ?_, Nat.mul_ne_zero (by decide) he⟩
    have hz := (ZMod.natCast_eq_zero_iff (1 + r ^ e) (q ^ 2)).mpr hs
    push_cast at hz
    have hneg : (r : ZMod (q ^ 2)) ^ e = -1 := by linear_combination hz
    rw [Nat.mul_comm 2 e, pow_mul, hneg]
    norm_num
  change T.card ≤ B * A
  apply le_trans (card_le_mul_card_image_of_maps_to maps B ?_)
    (Nat.mul_le_mul_left B (hA n hn r hr))
  intro d hd
  apply hB n hn r hr d hd
  intro q hq
  obtain ⟨ht, hof⟩ := mem_filter.mp hq
  obtain ⟨hqn, htwo, hqe, _⟩ := mem_filter.mp ht
  have hp := Nat.prime_of_mem_primeFactors hqn
  refine ⟨hp, ?_, hof⟩
  intro hqd
  rcases hp.dvd_mul.mp (hqd.trans (Nat.mem_divisors.mp hd).1) with h | h
  · exact htwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · exact hqe h

end OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R2_H1_R1
