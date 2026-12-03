import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 1096, so 2^1096 + 1 divides 2^a + 1.
-- Forced simple primes of n: 457024161409 (prime factor of 2^1096 + 1).
-- Contradiction: 257 divides 2 ^ 1096 + 1 and also 457024161409 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

private lemma pow_ne_one_of_dvd_pow {P : ℕ} (a : ZMod P) {q z k E R : ℕ} (hq : q.Prime)
    (hz : z.Prime) (hqx : q ∣ z ^ k) (hE : (P - 1) / z = E) (hR : a ^ E = ((R : ℕ) : ZMod P))
    (hne : ((R : ℕ) : ZMod P) ≠ 1) : a ^ ((P - 1) / q) ≠ 1 := by
  have h1 := (Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqx)
  subst h1
  rw [hE, hR]
  exact hne

theorem prime_457024161409 : Nat.Prime 457024161409 := by
  refine lucas_primality 457024161409 (11 : ZMod 457024161409) ?_ (fun q hq hd => ?_)
  · rw [show 457024161409 - 1 = 457024161408 from by norm_num]
    reduce_mod_char
  · have e : 457024161409 - 1 = [2 ^ 7, 3 ^ 1, 19 ^ 1, 137 ^ 1, 457229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_dvd_pow 11 (z := 2) (k := 7) hq (by norm_num) hqx
        (E := 228512080704) (R := 457024161408) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 3) (k := 1) hq (by norm_num) hqx
        (E := 152341387136) (R := 380228427715) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 19) (k := 1) hq (by norm_num) hqx
        (E := 24053903232) (R := 9403826237) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 137) (k := 1) hq (by norm_num) hqx
        (E := 3335942784) (R := 90391415234) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 457229) (k := 1) hq (by norm_num) hqx
        (E := 999552) (R := 383738765660) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))

/-- `a` is not an odd multiple of `1096` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1096 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1096 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1096 = (2 ^ 200) ^ 5 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g457024161409 : 457024161409 ∈ P :=
    S2 457024161409 prime_457024161409 (by norm_num) (hnz (by norm_num)) (R 457024161409 (by norm_num))
  exact S4 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num)) 457024161409 g457024161409 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1.H3 := by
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
  have hD : n.factorization 2 % (2 * 1096) = 1096 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1096 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1096) hD)
