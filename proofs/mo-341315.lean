import OMAStatements.S_mo_341315
import Mathlib

open UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_mo_341315.main := by
  refine Set.infinite_iff_exists_gt.mpr fun B => ?_
  obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (B + 3)
  have ht : p < 2 ^ p := p.lt_two_pow_self
  let k := 2 ^ p - 1
  have hk : k + 1 = 2 ^ p := by omega
  refine ⟨p, ⟨hp, k, 1, by omega, le_rfl, by omega, ?_⟩, by omega⟩
  have hpow := Nat.ModEq.pow_totient (((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right (p + 1))
  simp only [Nat.totient_prime_pow_succ Nat.prime_two, Nat.reduceSub, mul_one, ← hk] at hpow
  obtain ⟨d, hd⟩ := hpow.symm.dvd'
  have hp1 : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (by omega)
  have hdpos : d ≠ 0 := by rintro rfl; simp at hd; omega
  have hdiv := radical_mul_dvd (a := 2 ^ (p + 1)) (b := d)
  rw [radical_pow 2 (by omega), radical_of_prime Nat.prime_two.prime, normalize_eq, ← hd] at hdiv
  have := Nat.le_of_dvd (by positivity) hdiv
  have := Nat.radical_le_self_iff.mpr hdpos
  have : 2 * d * p < p ^ k * p :=
    calc 2 * d * p ≤ 2 ^ (p + 1) * d := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (2 * d) ht.le]
      _ < _ := by rw [← hd, ← pow_succ]; omega
  have := Nat.lt_of_mul_lt_mul_right this
  simp
  omega
