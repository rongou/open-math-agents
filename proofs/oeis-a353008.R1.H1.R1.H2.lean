import OMAReductions.R_oeis_a353008_R1_H1_R1

/- Witness values are from OEIS A353008. Each factorization and primality claim is proved below. -/
namespace CompositeWitnesses
open OMA.S_oeis_a353008 OMA.R_oeis_a353008_R1_H1_R1

private theorem witness20 : IsWitness 20 3307 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (3307 : ℕ)^2+1 = (2 ^ 1) * (5 ^ 4) * (13 ^ 1) * (673 ^ 1) by norm_num]
  rw [(show Nat.Coprime ((2 ^ 1) * (5 ^ 4) * (13 ^ 1)) (673 ^ 1) by decide +kernel).card_divisors_mul]
  rw [(show Nat.Coprime ((2 ^ 1) * (5 ^ 4)) (13 ^ 1) by decide +kernel).card_divisors_mul]
  rw [(show Nat.Coprime ((2 ^ 1)) (5 ^ 4) by decide +kernel).card_divisors_mul]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 2)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 5)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 13)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 673)]


private theorem witness21 : IsWitness 21 92682 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (92682 : ℕ)^2+1 = (5 ^ 6) * (13 ^ 2) * (3253 ^ 1) by norm_num]
  rw [(show Nat.Coprime ((5 ^ 6) * (13 ^ 2)) (3253 ^ 1) by decide +kernel).card_divisors_mul]
  rw [(show Nat.Coprime ((5 ^ 6)) (13 ^ 2) by decide +kernel).card_divisors_mul]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 5)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 13)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 3253)]


private theorem witness22 : IsWitness 22 3626068 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (3626068 : ℕ)^2+1 = (5 ^ 10) * (37 ^ 1) * (36389 ^ 1) by norm_num]
  rw [(show Nat.Coprime ((5 ^ 10) * (37 ^ 1)) (36389 ^ 1) by decide +kernel).card_divisors_mul]
  rw [(show Nat.Coprime ((5 ^ 10)) (37 ^ 1) by decide +kernel).card_divisors_mul]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 5)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 37)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 36389)]


private theorem witness25 : IsWitness 25 313932 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (313932 : ℕ)^2+1 = (5 ^ 4) * (13 ^ 4) * (5521 ^ 1) by norm_num]
  rw [(show Nat.Coprime ((5 ^ 4) * (13 ^ 4)) (5521 ^ 1) by decide +kernel).card_divisors_mul]
  rw [(show Nat.Coprime ((5 ^ 4)) (13 ^ 4) by decide +kernel).card_divisors_mul]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 5)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 13)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 5521)]


private theorem witness26 : IsWitness 26 120813568 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (120813568 : ℕ)^2+1 = (5 ^ 12) * (13 ^ 1) * (4598837 ^ 1) by norm_num]
  rw [(show Nat.Coprime ((5 ^ 12) * (13 ^ 1)) (4598837 ^ 1) by decide +kernel).card_divisors_mul]
  rw [(show Nat.Coprime ((5 ^ 12)) (13 ^ 1) by decide +kernel).card_divisors_mul]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 5)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 13)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 4598837)]


private theorem witness28 : IsWitness 28 16693 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (16693 : ℕ)^2+1 = (2 ^ 1) * (5 ^ 6) * (37 ^ 1) * (241 ^ 1) by norm_num]
  rw [(show Nat.Coprime ((2 ^ 1) * (5 ^ 6) * (37 ^ 1)) (241 ^ 1) by decide +kernel).card_divisors_mul]
  rw [(show Nat.Coprime ((2 ^ 1) * (5 ^ 6)) (37 ^ 1) by decide +kernel).card_divisors_mul]
  rw [(show Nat.Coprime ((2 ^ 1)) (5 ^ 6) by decide +kernel).card_divisors_mul]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 2)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 5)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 37)]
  rw [card_divisors_prime_pow (by norm_num : Nat.Prime 241)]


end CompositeWitnesses

theorem OMA.solution : OMA.R_oeis_a353008_R1_H1_R1.H2 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3307, CompositeWitnesses.witness20⟩
  · exact ⟨92682, CompositeWitnesses.witness21⟩
  · exact ⟨3626068, CompositeWitnesses.witness22⟩
  · exact ⟨313932, CompositeWitnesses.witness25⟩
  · exact ⟨120813568, CompositeWitnesses.witness26⟩
  · exact ⟨16693, CompositeWitnesses.witness28⟩
