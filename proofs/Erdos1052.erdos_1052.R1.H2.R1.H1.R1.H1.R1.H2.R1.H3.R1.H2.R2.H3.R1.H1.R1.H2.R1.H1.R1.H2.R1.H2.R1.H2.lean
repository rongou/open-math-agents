import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
-- Credit: @AgenticEdge-CA


-- solved in proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.lean (LTS d5f5f90). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d5f5f90537abdffbc0fcf71fba2ef6ac2011154f/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.lean (via LTS Wiki)

/-
Uses the merged kernel_balance_one, facts, and
two_pow_add_one_dvd_of_odd_mul lemmas from open-math-agents.
Source commit: 0e276120d68f76a94006b93298b16d67026febe3.
Source license: Apache-2.0.
-/

theorem lts_lucas_list (p a : ℕ) (L : List ℕ)
    (hprod : L.prod = p - 1)
    (hprimes : ∀ r ∈ L, Nat.Prime r)
    (hpow : (a : ZMod p) ^ (p - 1) = 1)
    (htest : ∀ r ∈ L, (a : ZMod p) ^ ((p - 1) / r) ≠ 1) :
    Nat.Prime p := by
  apply lucas_primality p (a : ZMod p) hpow
  intro r hr hd
  apply htest r
  apply mem_list_primes_of_dvd_prod hr.prime
    (fun q hq => (hprimes q hq).prime)
  rwa [hprod]

set_option maxHeartbeats 4000000 in
theorem lts_prime_813402229 : Nat.Prime 813402229 := by
  apply lts_lucas_list 813402229 6 [2, 2, 3, 37, 1831987]
  · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char
    all_goals decide

set_option maxHeartbeats 4000000 in
theorem lts_prime_2523228945996153559 : Nat.Prime 2523228945996153559 := by
  apply lts_lucas_list 2523228945996153559 3
    [2, 3, 43, 383, 31393, 813402229]
  · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact lts_prime_813402229 | norm_num
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char
    all_goals decide

set_option maxHeartbeats 4000000 in
theorem lts_prime_404_factor : Nat.Prime 4126631533969610752526181761 := by
  apply lts_lucas_list 4126631533969610752526181761 3
    [2, 2, 2, 2, 2, 2, 2, 5, 101, 25301, 2523228945996153559]
  · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact lts_prime_2523228945996153559 | norm_num
  · reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char
    all_goals decide


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (two_pow_add_one_dvd_of_odd_mul)

set_option maxHeartbeats 4000000 in
theorem lts_h2_of_prime_404_factor
    (hprime : Nat.Prime 4126631533969610752526181761) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hrep h19 h8 h292 hsieve h1384 hsieve2 h1336 h1192 h1112
    h1048 h808 hfactors hforced hsmall h47 h53 hcases hnot
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro he
      exact hr3 ((hrep r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by simp [h19])
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by norm_num) hsimple
  rw [h19] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨S1, S2, -, -, -, -, -, -⟩ := facts hP hK E
  have hm : n.factorization 2 % (2 * 404) = 404 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact h808
  have hd := two_pow_add_one_dvd_of_odd_mul hm
  have hroot : 4126631533969610752526181761 ∣ 2 ^ n.factorization 2 + 1 := by
    apply dvd_trans (b := 2 ^ 404 + 1) _ hd
    rw [show (2 : ℕ) ^ 404 = (2 ^ 202) ^ 2 by rw [← pow_mul]]
    norm_num
  have hq := S2 4126631533969610752526181761 hprime (by norm_num) (by simp) hroot
  have h61 := S1 61 (by norm_num) (by norm_num) (by simp)
    4126631533969610752526181761 hq (by norm_num)
  have h61n : 61 ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h61).1)
  have hx := hsmall 61 (by norm_num) (by norm_num) h61n
  norm_num at hx

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  exact lts_h2_of_prime_404_factor lts_prime_404_factor
