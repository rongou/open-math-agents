import OMAReductions.R_LehmerTotient_lehmer_totient_R1
import Mathlib

-- Product of at least two primes: at least 4, a product of a prime and a factor above 1, and its totient is multiplicative over the coprime prime factors.

namespace OMA.P_LehmerR1H1

theorem totient_prod (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    have hqp : Nat.Prime q := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hqp (hS' p hp)).mpr (fun h => hq (h ▸ hp))
    rw [Nat.totient_mul hcop, Nat.totient_prime hqp, ih hS']

theorem h1 : OMA.R_LehmerTotient_lehmer_totient_R1.H1 := by
  intro S hcard hS
  have hge : 2 ^ S.card ≤ ∏ p ∈ S, p := Finset.pow_card_le_prod S _ 2 fun p hp => (hS p hp).two_le
  have h4 : 4 ≤ 2 ^ S.card := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by norm_num) hcard
  refine ⟨by omega, ?_, totient_prod S hS⟩
  intro hpr
  have hpr' : Nat.Prime (∏ p ∈ S, p) := Nat.prime_iff.mpr hpr
  obtain ⟨q, hq⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [← Finset.mul_prod_erase S _ hq] at hpr'
  rcases Nat.prime_mul_iff.mp hpr' with ⟨_, h⟩ | ⟨_, h⟩
  · have hc : 1 ≤ (S.erase q).card := by rw [Finset.card_erase_of_mem hq]; omega
    have := Finset.pow_card_le_prod (S.erase q) _ 2
      fun p hp => (hS p (Finset.mem_of_mem_erase hp)).two_le
    have : 2 ≤ 2 ^ (S.erase q).card := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (S.erase q).card := Nat.pow_le_pow_right (by norm_num) hc
    omega
  · have := (hS q hq).two_le
    omega

end OMA.P_LehmerR1H1

theorem OMA.solution : OMA.R_LehmerTotient_lehmer_totient_R1.H1 := OMA.P_LehmerR1H1.h1
