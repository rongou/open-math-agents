import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-! A prime factor of 2^{568} + 1 forces two copies of 5 in the balance. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- The prime factor is listed in the Cunningham Project's table 2+, row 568.

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMAProof.UnitaryPerfect568

private lemma prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n - 1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n) ^ (n - 1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n) ^ ((n - 1) / x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]

private theorem prime_20443 : Nat.Prime 20443 := by norm_num

private theorem prime_81773 : Nat.Prime 81773 := by norm_num

private theorem prime_1861971211 : Nat.Prime 1861971211 := by
  refine prime_of_lucas_list 1861971211 2
    [(2, 1), (3, 2), (5, 1), (11, 1), (23, 1), (81773, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 11 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 23 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_81773, by reduce_mod_char; decide +kernel⟩

private theorem prime_80377573236449 : Nat.Prime 80377573236449 := by
  refine prime_of_lucas_list 80377573236449 3
    [(2, 5), (19, 1), (71, 1), (1861971211, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 19 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 71 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_1861971211, by reduce_mod_char; decide +kernel⟩

end OMAProof.UnitaryPerfect568

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n perfect repeated exponent_three _ _ _ congruence _ _ _ _ _
  have nonzero : n ≠ 0 := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr not_two not_three
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd nonzero (Nat.dvd_of_mem_primeFactors hr)
    have not_repeated : ¬ 2 ≤ n.factorization r := fun h =>
      not_three ((repeated r).mp
        ⟨prime, not_two, (prime.pow_dvd_iff_le_factorization nonzero).mpr h⟩)
    omega
  have prime_three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), nonzero⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one perfect prime_three (by norm_num) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have factors_of_three : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 →
      c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨_, root, _, _, _, square, _, _⟩ := facts hP factors_of_three balance
  have small_factor : (80377573236449 : ℕ) ∣ 2 ^ (568 : ℕ) + 1 := by decide +kernel
  have seed :=
    root 80377573236449 OMAProof.UnitaryPerfect568.prime_80377573236449
      (by norm_num) (by simp)
      (small_factor.trans (two_pow_add_one_dvd_of_odd_mul (d := 568) congruence))
  exact (square 5 (by norm_num) (by norm_num) (by simp) 80377573236449 seed (by norm_num)).elim
