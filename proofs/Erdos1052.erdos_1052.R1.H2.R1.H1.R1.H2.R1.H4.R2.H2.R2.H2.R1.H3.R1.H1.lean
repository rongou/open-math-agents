import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H3_R1
import Mathlib.Tactic.ReduceModChar

/- The order factors and previous balance-level exclusions appear in's #42629,
   lines 1658–1680 and 1792. also excluded level ten in #55832, line 409. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one five_dvd_two_pow_add_one
  prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1 (prime_of_cert)

private theorem prime_2383 : Nat.Prime 2383 := by norm_num

private theorem prime_652943 : Nat.Prime 652943 := by norm_num

private theorem prime_8745518543 : Nat.Prime 8745518543 := by
  apply prime_of_cert 8745518543 5 [2, 37, 181, 652943] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first
    | exact prime_652943
    | norm_num

private theorem prime_268662329640961 : Nat.Prime 268662329640961 := by
  apply prime_of_cert 268662329640961 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 8745518543] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_8745518543
    | norm_num

private theorem prime_194101 : Nat.Prime 194101 := by norm_num

private theorem divisor53 : 268662329640961 ∣ 1 + 53 ^ 1024 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  reduce_mod_char

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H3_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS ha4 _ _ _ he _ _ _ _ _ hbar
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h53n, hs⟩ := simple_of_unique_repeated hn0 hS
  have h53pf : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h53n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h53pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨child, _, _, lock, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := n.factorization 53) (by norm_num : Nat.Prime 53)) E
  have avoid {p : ℕ} (hp : p ≠ 53) : p ∉ ({53} : Finset ℕ) := fun h => hp (Finset.mem_singleton.mp h)
  have hroot := seed 268662329640961 prime_268662329640961 (by decide) (avoid (by decide))
    (divisor53.trans (one_add_pow_dvd_of_odd_mul (z := 53) he))
  have h194101 := child 194101 prime_194101 (by decide) (avoid (by decide)) _ hroot (by decide)
  have h37 := child 37 (by norm_num) (by decide) (avoid (by decide)) _ h194101 (by decide)
  exact hbar 37 (by norm_num) (by decide) (by decide)
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp h37).1)).2.1
