import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @quenzburn (weakening wrapper). The proof of T4Src.sol below is the merged proof of
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H1 (PR #59131 by @ReSparkOS), copied verbatim with its statement inlined; this step is that statement with extra hypotheses.


-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 568, so 2^568 + 1 divides 2^a + 1.
-- Forced simple primes of n: 80377573236449 (prime factor of 2^568 + 1).
-- Contradiction: 5 ^ 2 divides 80377573236449 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_1861971211 : Nat.Prime 1861971211 := by
  refine lucas_primality 1861971211 (2 : ZMod 1861971211) ?_ (fun q hq hd => ?_)
  · rw [show 1861971211 - 1 = 1861971210 from by norm_num]
    reduce_mod_char
  · have e : 1861971211 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 11 ^ 1, 23 ^ 1, 81773 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1861971211 - 1) / 2 = 930985605 from by norm_num]
      have h2 : (2 : ZMod 1861971211) ^ 930985605 = ((1861971210 : ℕ) : ZMod 1861971211) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1861971211 - 1) / 3 = 620657070 from by norm_num]
      have h2 : (2 : ZMod 1861971211) ^ 620657070 = ((651160036 : ℕ) : ZMod 1861971211) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1861971211 - 1) / 5 = 372394242 from by norm_num]
      have h2 : (2 : ZMod 1861971211) ^ 372394242 = ((1375540459 : ℕ) : ZMod 1861971211) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1861971211 - 1) / 11 = 169270110 from by norm_num]
      have h2 : (2 : ZMod 1861971211) ^ 169270110 = ((1290529909 : ℕ) : ZMod 1861971211) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1861971211 - 1) / 23 = 80955270 from by norm_num]
      have h2 : (2 : ZMod 1861971211) ^ 80955270 = ((859788676 : ℕ) : ZMod 1861971211) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1861971211 - 1) / 81773 = 22770 from by norm_num]
      have h2 : (2 : ZMod 1861971211) ^ 22770 = ((1094264837 : ℕ) : ZMod 1861971211) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_80377573236449 : Nat.Prime 80377573236449 := by
  refine lucas_primality 80377573236449 (3 : ZMod 80377573236449) ?_ (fun q hq hd => ?_)
  · rw [show 80377573236449 - 1 = 80377573236448 from by norm_num]
    reduce_mod_char
  · have e : 80377573236449 - 1 = [2 ^ 5, 19 ^ 1, 71 ^ 1, 1861971211 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (80377573236449 - 1) / 2 = 40188786618224 from by norm_num]
      have h2 : (3 : ZMod 80377573236449) ^ 40188786618224 = ((80377573236448 : ℕ) : ZMod 80377573236449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (80377573236449 - 1) / 19 = 4230398591392 from by norm_num]
      have h2 : (3 : ZMod 80377573236449) ^ 4230398591392 = ((44610553433601 : ℕ) : ZMod 80377573236449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (80377573236449 - 1) / 71 = 1132078496288 from by norm_num]
      have h2 : (3 : ZMod 80377573236449) ^ 1132078496288 = ((19877791231134 : ℕ) : ZMod 80377573236449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1861971211).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (80377573236449 - 1) / 1861971211 = 43168 from by norm_num]
      have h2 : (3 : ZMod 80377573236449) ^ 43168 = ((49244952705766 : ℕ) : ZMod 80377573236449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `568` when a power of `3` is the only repeated odd prime power. -/
theorem k_d568 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 568 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 568 = (2 ^ 200) ^ 2 * 2 ^ 168 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 168 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g80377573236449 : 80377573236449 ∈ P :=
    S2 80377573236449 prime_80377573236449 (by norm_num) (hnz (by norm_num)) (R 80377573236449 (by norm_num))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 80377573236449 g80377573236449 (by norm_num)

end OMA.Helpers

theorem T4Src.sol :
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 1136 = 568 → padicValNat 2 n ≤ A := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 568) = 568 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d568 hP E (two_pow_add_one_dvd_of_odd_mul (d := 568) hD)


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2
  obtain ⟨A, hA⟩ := T4Src.sol
  refine ⟨A, ?_⟩
  intros
  apply hA <;> assumption
