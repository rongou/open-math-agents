import OMAReductions.R_oeis_a218007_R1
import Mathlib

/-
Every n with 3000 < n <= 3020 is a sum of at most three primes.
The leftover is every n > 3020.
-/

namespace OMA.R_oeis_a218007_R1_H2_R1

private theorem at_3001 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3001 := by
  refine ⟨{3001}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_singleton] at ht
    subst ht
    right
    norm_num
  · decide

private theorem at_3002 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3002 := by
  refine ⟨{3, 2999}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3003 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3003 := by
  refine ⟨{2, 3001}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3004 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3004 := by
  refine ⟨{3, 3001}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3005 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3005 := by
  refine ⟨{3, 31, 2971}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · right; norm_num
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3006 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3006 := by
  refine ⟨{5, 3001}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3007 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3007 := by
  refine ⟨{3, 5, 2999}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · right; norm_num
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3008 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3008 := by
  refine ⟨{7, 3001}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3009 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3009 := by
  refine ⟨{3, 5, 3001}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · right; norm_num
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3010 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3010 := by
  refine ⟨{11, 2999}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3011 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3011 := by
  refine ⟨{3011}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_singleton] at ht
    subst ht
    right
    norm_num
  · decide

private theorem at_3012 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3012 := by
  refine ⟨{11, 3001}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3013 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3013 := by
  refine ⟨{2, 3011}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3014 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3014 := by
  refine ⟨{3, 3011}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3015 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3015 := by
  refine ⟨{3, 11, 3001}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · right; norm_num
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3016 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3016 := by
  refine ⟨{5, 3011}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3017 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3017 := by
  refine ⟨{3, 13, 3001}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · right; norm_num
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3018 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3018 := by
  refine ⟨{7, 3011}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem at_3019 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3019 := by
  refine ⟨{3019}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_singleton] at ht
    subst ht
    right
    norm_num
  · decide

private theorem at_3020 :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t =
      3020 := by
  refine ⟨{19, 3001}, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · right; norm_num
    · right; norm_num
  · decide

private theorem block (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n := by
  interval_cases n
  · exact at_3001
  · exact at_3002
  · exact at_3003
  · exact at_3004
  · exact at_3005
  · exact at_3006
  · exact at_3007
  · exact at_3008
  · exact at_3009
  · exact at_3010
  · exact at_3011
  · exact at_3012
  · exact at_3013
  · exact at_3014
  · exact at_3015
  · exact at_3016
  · exact at_3017
  · exact at_3018
  · exact at_3019
  · exact at_3020

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3020 →
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n

def H2 : Prop :=
  ∀ n : ℕ, 3020 < n →
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n

theorem H1_holds : H1 := by
  intro n hgt hle
  exact block n (Nat.succ_le_of_lt hgt) hle

theorem main : H1 → H2 → OMA.R_oeis_a218007_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 3020
  · exact h1 n hn hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a218007_R1_H2_R1
