import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 1448, so 2^1448 + 1 divides 2^a + 1.
-- Forced simple primes of n: 314001128134468111824455232504871308929 (prime factor of 2^1448 + 1); 2790019 <- 314001128134468111824455232504871308929 (prime factor of 2^1448 + 1).
-- Contradiction: 5 divides both 314001128134468111824455232504871308929 + 1 and 2790019 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

/-- `pm a p f e = a ^ e % p` (binary powering with fuel `f`). -/
def pm (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | f + 1, e => if e = 0 then 1 % p else pm a p f (e / 2) ^ 2 * a ^ (e % 2) % p

theorem pm_eq (a p f e : ℕ) (h : e < 2 ^ f) : pm a p f e = a ^ e % p := by
  induction f generalizing e with
  | zero => simp at h; simp [h, pm]
  | succ f ih =>
    have : (a ^ (e / 2)) ^ 2 * a ^ (e % 2) = a ^ e := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']
    simp only [pm]
    split_ifs with h0
    · simp [h0]
    · rw [pow_succ] at h
      rw [ih _ (by omega), ← this]
      exact ((Nat.mod_modEq _ _).pow 2).mul_right _

/-- Lucas test: `p - 1 = (S ++ B).prod` with all factors prime, checked by the kernel. -/
theorem lp {p : ℕ} (a : ℕ) (S B : List ℕ) (hS : ∀ q ∈ S, q.Prime) (hB : ∀ q ∈ B, q.Prime)
    (h : (S ++ B).prod = p - 1 ∧ pm a p p (p - 1) = 1 ∧ ∀ q ∈ S ++ B, pm a p p ((p - 1) / q) ≠ 1) :
    p.Prime := by
  obtain ⟨h1, h2, h3⟩ := h
  have hQ : ∀ q ∈ S ++ B, q.Prime := List.forall_mem_append.2 ⟨hS, hB⟩
  have hp : 0 < (S ++ B).prod := List.prod_pos fun q hq => (hQ q hq).pos
  have hc : ∀ e, e < p → ((a : ZMod p) ^ e = 1 ↔ pm a p p e = 1) := by
    intro e he
    rw [pm_eq _ _ _ _ (he.trans Nat.lt_two_pow_self), ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show 1 < p by omega)]
  refine lucas_primality p a ((hc _ (by omega)).2 h2) fun q hq hd => ?_
  rw [← h1] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  rw [(Nat.prime_dvd_prime_iff_eq hq (hQ x hx)).1 hqx]
  exact fun h => h3 x hx ((hc _ ((Nat.div_le_self _ _).trans_lt (by omega))).1 h)

theorem prime_54788053 : Nat.Prime 54788053 := lp 5 [2, 2, 3, 11, 415061] [] (by norm_num) (by simp) (by decide +kernel)

theorem prime_328728319 : Nat.Prime 328728319 := lp 3 [2, 3] [54788053] (by norm_num) (by simp [prime_54788053]) (by decide +kernel)

theorem prime_7889479657 : Nat.Prime 7889479657 := lp 5 [2, 2, 2, 3] [328728319] (by norm_num) (by simp [prime_328728319]) (by decide +kernel)

theorem prime_20481089189573 : Nat.Prime 20481089189573 := lp 2 [2, 2, 11, 59] [7889479657] (by norm_num) (by simp [prime_7889479657]) (by decide +kernel)

theorem prime_1869149729 : Nat.Prime 1869149729 := lp 3 [2, 2, 2, 2, 2, 17, 53, 241, 269] [] (by norm_num) (by simp) (by decide +kernel)

theorem prime_2692629810207157 : Nat.Prime 2692629810207157 := lp 2 [2, 2, 3, 120047] [1869149729] (by norm_num) (by simp [prime_1869149729]) (by decide +kernel)

theorem prime_314001128134468111824455232504871308929 : Nat.Prime 314001128134468111824455232504871308929 := lp 3 [2, 2, 2, 2, 2, 2, 2, 53, 181, 4637] [20481089189573, 2692629810207157] (by norm_num) (by simp [prime_20481089189573, prime_2692629810207157]) (by decide +kernel)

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
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
