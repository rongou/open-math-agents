import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1
-- Credit: @quenzburn (weakening wrapper). The proof of T4Src.sol below is the merged proof of
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H2 (PR #59289 by @ReSparkOS), copied verbatim with its statement inlined; this step is that statement with extra hypotheses.


-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 584, so 2^584 + 1 divides 2^a + 1.
-- Forced simple primes of n: 32871186029052837857 (prime factor of 2^584 + 1); 126923 <- 32871186029052837857 (prime factor of 2^584 + 1).
-- Contradiction: 7 divides both 32871186029052837857 + 1 and 126923 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_32871186029052837857 : Nat.Prime 32871186029052837857 := by
  refine lucas_primality 32871186029052837857 (3 : ZMod 32871186029052837857) ?_ (fun q hq hd => ?_)
  · rw [show 32871186029052837857 - 1 = 32871186029052837856 from by norm_num]
    reduce_mod_char
  · have e : 32871186029052837857 - 1 = [2 ^ 5, 13 ^ 1, 73 ^ 1, 163 ^ 1, 209333 ^ 1, 31722973 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 2 = 16435593014526418928 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 16435593014526418928 = ((32871186029052837856 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 13 = 2528552771465602912 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 2528552771465602912 = ((10844240172637385508 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 73 = 450290219576066272 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 450290219576066272 = ((24124097947292484988 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 163 = 201663717969649312 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 201663717969649312 = ((1767697993014478811 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 209333 = 157028208782432 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 157028208782432 = ((28348540624187498680 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (32871186029052837857 - 1) / 31722973 = 1036195000672 from by norm_num]
      have h2 : (3 : ZMod 32871186029052837857) ^ 1036195000672 = ((25445273139286390166 : ℕ) : ZMod 32871186029052837857) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `584` when a power of `3` is the only repeated odd prime power. -/
theorem k_d584 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 584 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 584 = (2 ^ 200) ^ 2 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g32871186029052837857 : 32871186029052837857 ∈ P :=
    S2 32871186029052837857 prime_32871186029052837857 (by norm_num) (hnz (by norm_num)) (R 32871186029052837857 (by norm_num))
  have g126923 : 126923 ∈ P :=
    S1 126923 (by norm_num) (by norm_num) (hnz (by norm_num)) 32871186029052837857 g32871186029052837857 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 32871186029052837857 g32871186029052837857 126923 g126923 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem T4Src.sol :
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 1168 = 584 → padicValNat 2 n ≤ A := by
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
  have hD : n.factorization 2 % (2 * 584) = 584 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d584 hP E (two_pow_add_one_dvd_of_odd_mul (d := 584) hD)


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2
  obtain ⟨A, hA⟩ := T4Src.sol
  refine ⟨A, ?_⟩
  intros
  apply hA <;> assumption
