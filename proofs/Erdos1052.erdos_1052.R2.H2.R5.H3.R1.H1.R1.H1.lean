import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1

open Finset

private theorem noMersenneSeed {p a : ℕ} (hp : p.Prime)
    (hm : ordCompl[2] (1 + p) = 1) (ha : Even a) : ¬ p ∣ 1 + 2 ^ a := by
  let k := (1 + p).factorization 2
  have hk : 2 ^ k = 1 + p := by
    simpa [k, hm] using Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hk2 : 2 ≤ k := by
    have hp2 := hp.two_le
    have hz : k ≠ 0 := by intro h; rw [h, pow_zero] at hk; omega
    have ho : k ≠ 1 := by intro h; rw [h, pow_one] at hk; omega
    omega
  have hf : 4 ∣ 2 ^ k := by
    simpa using pow_dvd_pow (2 : ℕ) hk2
  rw [hk] at hf
  have hmod := Nat.dvd_iff_mod_eq_zero.mp hf
  rw [Nat.add_mod] at hmod
  have hpmod : p % 4 = 3 := by omega
  let : Fact p.Prime := ⟨hp⟩
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1 + 2 ^ a) p).mpr hd
  push_cast at hz
  obtain ⟨j, rfl⟩ := ha
  have hsq : ((2 : ZMod p) ^ j) ^ 2 = -1 := by
    rw [← pow_mul, mul_two]
    linear_combination hz
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq) hpmod

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1.H1 := by
  intro a c ha he hc p hp hm hd
  have hcn : c ≠ 0 := by obtain ⟨k, hk⟩ := hc; omega
  have hpow : 2 ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hno : 2 ∉ c.primeFactors := fun h => hc.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have hpval (q : ℕ) (hq : q ∈ c.primeFactors) :
      (2 ^ a * c).factorization q = c.factorization q := by
    have hq2 : q ≠ 2 := fun h => hno (h ▸ hq)
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have hqnd : ¬ q ∣ 2 ^ a := fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp (hqprime.dvd_of_dvd_pow h))
    rw [Nat.factorization_mul hpow hcn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqnd, zero_add]
  have hprod : (∏ q ∈ c.primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    Finset.prod_congr rfl fun q hq => by rw [hpval q hq]
  rw [Nat.primeFactors_mul hpow hcn, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hno, hprod] at hd
  rw [Nat.factorization_mul hpow hcn, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero] at hd
  exact (hp.dvd_mul.mp hd).resolve_left (noMersenneSeed hp hm he)
