import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1
-- The class e = v41(n) = 2^16 mod 2^17 is impossible, so any A works.
-- p = 132287621890049 = 1009274459 * 2^17 + 1 is prime and divides 1 + 41^(2^16), hence 1 + 41^e,
-- so p is a simple prime of n. But 5 divides p + 1, while 5 divides 2^a + 1 (a = 2 mod 4),
-- and a prime of 2^a + 1 divides no p + 1. Same pattern as the parent's exponent_gap41.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one five_dvd_two_pow_add_one
  prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1 (prime_of_cert)

theorem gfn41_prime_3409711 : Nat.Prime 3409711 := by norm_num

set_option maxRecDepth 25000 in
theorem gfn41_prime_504637229 : Nat.Prime 504637229 := by
  apply prime_of_cert 504637229 2 [2, 2, 37, 3409711] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | exact gfn41_prime_3409711
    | norm_num

set_option maxRecDepth 25000 in
theorem gfn41_prime_1009274459 : Nat.Prime 1009274459 := by
  apply prime_of_cert 1009274459 2 [2, 504637229] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first
    | exact gfn41_prime_504637229
    | norm_num

set_option maxRecDepth 25000 in
theorem gfn41_prime_132287621890049 : Nat.Prime 132287621890049 := by
  apply prime_of_cert 132287621890049 3
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1009274459] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> first
    | exact gfn41_prime_1009274459
    | norm_num

theorem gfn41_square_residue (p k : ℕ) :
    41 ^ (2 ^ k) % p = ((fun x : ℕ => (x * x) % p)^[k]) (41 % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      41 ^ (2 ^ (k + 1)) % p = ((41 ^ (2 ^ k) % p) * (41 ^ (2 ^ k) % p)) % p := by
        rw [pow_succ (2 : ℕ) k, pow_mul, pow_two, Nat.mul_mod]
      _ = _ := by rw [ih, Function.iterate_succ_apply']

theorem gfn41_dvd : 132287621890049 ∣ 1 + 41 ^ (2 ^ 16) :=
  Nat.dvd_iff_mod_eq_zero.mpr (by rw [Nat.add_mod, gfn41_square_residue]; decide +kernel)

set_option maxRecDepth 65536 in
theorem gfn41_kill {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha4 : a % 4 = 2) (he : e % 131072 = 65536) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 41 → c ∉ ({41} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨_, _, _, lock2, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 41)) E
  have h5m : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_add_one ha4
  have hc5 : ∀ p ∈ P, ¬ 5 ∣ p + 1 := lock2 5 (by norm_num) (by decide) (hnz (by decide)) h5m
  have he' : e % (2 * 2 ^ 16) = 2 ^ 16 := by norm_num [he]
  have hd : 132287621890049 ∣ 1 + 41 ^ e :=
    gfn41_dvd.trans (one_add_pow_dvd_of_odd_mul (z := 41) he')
  have hpP : 132287621890049 ∈ P :=
    seed _ gfn41_prime_132287621890049 (by decide) (hnz (by decide)) hd
  exact hc5 _ hpP (by norm_num)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hS ha4 _ _ _ he _ _ _ _ _ _ _
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h41n, hs⟩ := simple_of_unique_repeated hn0 hS
  have h41pf : 41 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h41n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h41pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact gfn41_kill hP E ha4 he
