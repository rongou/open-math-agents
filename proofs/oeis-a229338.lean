import OMAStatements.S_oeis_a229338
import Mathlib

open Finset

theorem OMA.pw (s : Finset ℕ) :
    (∏ S ∈ s.powerset, ∏ d ∈ S, d) ^ 2 = (∏ d ∈ s, d) ^ 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_powerset_insert ha, prod_insert ha, card_insert_of_notMem ha,
      prod_congr rfl fun t ht => prod_insert fun h => ha (mem_powerset.1 ht h), prod_mul_distrib,
      prod_const, card_powerset, pow_succ 2, pow_mul, mul_pow a, ← ih]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a229338.main := by
  intro n hn
  refine (Nat.pow_left_inj two_ne_zero).1 ?_
  have hB : (∏ d ∈ n.divisors, d) ^ 2 = n ^ n.divisors.card := by
    rw [sq]; nth_rw 1 [← Nat.prod_div_divisors n fun d => d]
    rw [← prod_mul_distrib, ← prod_const]
    exact prod_congr rfl fun d hd => Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  rw [OMA.S_oeis_a229338.a, OMA.pw]
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h
  · simp
  obtain ⟨t, ht⟩ : ∃ t, n.divisors.card = t + 2 :=
    ⟨_, (Nat.sub_add_cancel (one_lt_card_iff.2 ⟨1, n, by simp; omega, by simp; omega, by omega⟩)).symm⟩
  rw [ht, pow_succ', pow_mul, hB, ht, Nat.add_sub_cancel]
  ring
