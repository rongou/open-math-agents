import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1
-- The class is empty, so A = 0 works: a is an odd multiple of 1448, so 2^1448 + 1 divides 2^a + 1.
-- Forced simple primes of n: 314001128134468111824455232504871308929 (prime factor of 2^1448 + 1); 2790019 <- 314001128134468111824455232504871308929 (prime factor of 2^1448 + 1).
-- Contradiction: 5 divides both 314001128134468111824455232504871308929 + 1 and 2790019 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem lcert {p : ℕ} (a : ZMod p) (L : List ℕ) (h : p - 1 = L.prod) (h1 : a ^ (p - 1) = 1)
    (hL : ∀ q ∈ L, q.Prime) (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem prime_54788053 : Nat.Prime 54788053 :=
  lcert 5 [2, 2, 3, 11, 415061] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_328728319 : Nat.Prime 328728319 :=
  lcert 3 [2, 3, 54788053] (by norm_num) (by reduce_mod_char) (by simp [prime_54788053] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_7889479657 : Nat.Prime 7889479657 :=
  lcert 5 [2, 2, 2, 3, 328728319] (by norm_num) (by reduce_mod_char) (by simp [prime_328728319] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_20481089189573 : Nat.Prime 20481089189573 :=
  lcert 2 [2, 2, 11, 59, 7889479657] (by norm_num) (by reduce_mod_char) (by simp [prime_7889479657] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_1869149729 : Nat.Prime 1869149729 :=
  lcert 3 [2, 2, 2, 2, 2, 17, 53, 241, 269] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_2692629810207157 : Nat.Prime 2692629810207157 :=
  lcert 2 [2, 2, 3, 120047, 1869149729] (by norm_num) (by reduce_mod_char) (by simp [prime_1869149729] <;> norm_num) (by simp; reduce_mod_char; decide)

theorem prime_314001128134468111824455232504871308929 : Nat.Prime 314001128134468111824455232504871308929 :=
  lcert 3 [2, 2, 2, 2, 2, 2, 2, 53, 181, 4637, 20481089189573, 2692629810207157] (by norm_num) (by reduce_mod_char) (by simp [prime_20481089189573, prime_2692629810207157] <;> norm_num) (by simp; reduce_mod_char; decide)

/-- `a` is not an odd multiple of `1448` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1448 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1448 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1448 = (2 ^ 200) ^ 7 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g314001128134468111824455232504871308929 : 314001128134468111824455232504871308929 ∈ P :=
    S2 314001128134468111824455232504871308929 prime_314001128134468111824455232504871308929 (by norm_num) (hnz (by norm_num)) (R 314001128134468111824455232504871308929 (by norm_num))
  have g2790019 : 2790019 ∈ P :=
    S1 2790019 (by norm_num) (by norm_num) (hnz (by norm_num)) 314001128134468111824455232504871308929 g314001128134468111824455232504871308929 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 314001128134468111824455232504871308929 g314001128134468111824455232504871308929 2790019 g2790019 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1.H3 := by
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
  have hD : n.factorization 2 % (2 * 1448) = 1448 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1448 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1448) hD)
