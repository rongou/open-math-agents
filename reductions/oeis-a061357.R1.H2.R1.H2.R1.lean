import OMAReductions.R_oeis_a061357_R1_H2_R1
import Mathlib

/-
Every n with 6000 < n <= 6020 has k with both n - k and n + k prime.
The leftover is every n > 6020.
-/

namespace OMA.R_oeis_a061357_R1_H2_R1_H2_R1

private theorem at_6001 :
    ∃ k : ℕ, 0 < k ∧ k < 6001 ∧ (6001 - k).Prime ∧ (6001 + k).Prime := by
  exact ⟨78, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6002 :
    ∃ k : ℕ, 0 < k ∧ k < 6002 ∧ (6002 - k).Prime ∧ (6002 + k).Prime := by
  exact ⟨99, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6003 :
    ∃ k : ℕ, 0 < k ∧ k < 6003 ∧ (6003 - k).Prime ∧ (6003 + k).Prime := by
  exact ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6004 :
    ∃ k : ℕ, 0 < k ∧ k < 6004 ∧ (6004 - k).Prime ∧ (6004 + k).Prime := by
  exact ⟨147, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6005 :
    ∃ k : ℕ, 0 < k ∧ k < 6005 ∧ (6005 - k).Prime ∧ (6005 + k).Prime := by
  exact ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6006 :
    ∃ k : ℕ, 0 < k ∧ k < 6006 ∧ (6006 - k).Prime ∧ (6006 + k).Prime := by
  exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6007 :
    ∃ k : ℕ, 0 < k ∧ k < 6007 ∧ (6007 - k).Prime ∧ (6007 + k).Prime := by
  exact ⟨84, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6008 :
    ∃ k : ℕ, 0 < k ∧ k < 6008 ∧ (6008 - k).Prime ∧ (6008 + k).Prime := by
  exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6009 :
    ∃ k : ℕ, 0 < k ∧ k < 6009 ∧ (6009 - k).Prime ∧ (6009 + k).Prime := by
  exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6010 :
    ∃ k : ℕ, 0 < k ∧ k < 6010 ∧ (6010 - k).Prime ∧ (6010 + k).Prime := by
  exact ⟨57, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6011 :
    ∃ k : ℕ, 0 < k ∧ k < 6011 ∧ (6011 - k).Prime ∧ (6011 + k).Prime := by
  exact ⟨132, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6012 :
    ∃ k : ℕ, 0 < k ∧ k < 6012 ∧ (6012 - k).Prime ∧ (6012 + k).Prime := by
  exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6013 :
    ∃ k : ℕ, 0 < k ∧ k < 6013 ∧ (6013 - k).Prime ∧ (6013 + k).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6014 :
    ∃ k : ℕ, 0 < k ∧ k < 6014 ∧ (6014 - k).Prime ∧ (6014 + k).Prime := by
  exact ⟨33, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6015 :
    ∃ k : ℕ, 0 < k ∧ k < 6015 ∧ (6015 - k).Prime ∧ (6015 + k).Prime := by
  exact ⟨28, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6016 :
    ∃ k : ℕ, 0 < k ∧ k < 6016 ∧ (6016 - k).Prime ∧ (6016 + k).Prime := by
  exact ⟨63, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6017 :
    ∃ k : ℕ, 0 < k ∧ k < 6017 ∧ (6017 - k).Prime ∧ (6017 + k).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6018 :
    ∃ k : ℕ, 0 < k ∧ k < 6018 ∧ (6018 - k).Prime ∧ (6018 + k).Prime := by
  exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6019 :
    ∃ k : ℕ, 0 < k ∧ k < 6019 ∧ (6019 - k).Prime ∧ (6019 + k).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6020 :
    ∃ k : ℕ, 0 < k ∧ k < 6020 ∧ (6020 - k).Prime ∧ (6020 + k).Prime := by
  exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block (n : ℕ) (hlo : 6001 ≤ n) (hhi : n ≤ 6020) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact at_6001
  · exact at_6002
  · exact at_6003
  · exact at_6004
  · exact at_6005
  · exact at_6006
  · exact at_6007
  · exact at_6008
  · exact at_6009
  · exact at_6010
  · exact at_6011
  · exact at_6012
  · exact at_6013
  · exact at_6014
  · exact at_6015
  · exact at_6016
  · exact at_6017
  · exact at_6018
  · exact at_6019
  · exact at_6020

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → 6000 < n → n ≤ 6020 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → 6020 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime

theorem H1_holds : H1 := by
  intro n _ hgt hle
  exact block n (Nat.succ_le_of_lt hgt) hle

theorem main : H1 → H2 → OMA.R_oeis_a061357_R1_H2_R1.H2 := by
  intro h1 h2 n h4 hgt
  by_cases hle : n ≤ 6020
  · exact h1 n h4 hgt hle
  · exact h2 n h4 (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a061357_R1_H2_R1_H2_R1
