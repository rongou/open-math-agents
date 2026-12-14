import OMAReductions.R_oeis_a059965_R2
import Mathlib

/-
Every even n with 5 < n <= 80 is a sum of three primes.
The leftover is every even n > 80.
-/

namespace OMA.R_oeis_a059965_R2_H2_R1

private theorem at_6 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 6 := by
  exact ⟨2, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_8 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 8 := by
  exact ⟨2, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_10 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 10 := by
  exact ⟨2, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_12 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 12 := by
  exact ⟨2, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_14 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 14 := by
  exact ⟨2, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_16 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 16 := by
  exact ⟨2, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_18 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 18 := by
  exact ⟨2, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_20 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 20 := by
  exact ⟨2, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_22 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 22 := by
  exact ⟨2, 3, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_24 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 24 := by
  exact ⟨2, 3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_26 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 26 := by
  exact ⟨2, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_28 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 28 := by
  exact ⟨2, 3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_30 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 30 := by
  exact ⟨2, 5, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_32 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 32 := by
  exact ⟨2, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_34 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 34 := by
  exact ⟨2, 3, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_36 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 36 := by
  exact ⟨2, 3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_38 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 38 := by
  exact ⟨2, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_40 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 40 := by
  exact ⟨2, 7, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_42 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 42 := by
  exact ⟨2, 3, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_44 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 44 := by
  exact ⟨2, 5, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_46 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 46 := by
  exact ⟨2, 3, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_48 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 48 := by
  exact ⟨2, 3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_50 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 50 := by
  exact ⟨2, 5, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_52 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 52 := by
  exact ⟨2, 3, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_54 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 54 := by
  exact ⟨2, 5, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_56 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 56 := by
  exact ⟨2, 7, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_58 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 58 := by
  exact ⟨2, 3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_60 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 60 := by
  exact ⟨2, 5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_62 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 62 := by
  exact ⟨2, 7, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_64 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 64 := by
  exact ⟨2, 3, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_66 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 66 := by
  exact ⟨2, 3, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_68 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 68 := by
  exact ⟨2, 5, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_70 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 70 := by
  exact ⟨2, 7, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_72 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 72 := by
  exact ⟨2, 3, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_74 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 74 := by
  exact ⟨2, 5, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_76 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 76 := by
  exact ⟨2, 3, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_78 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 78 := by
  exact ⟨2, 3, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_80 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = 80 := by
  exact ⟨2, 5, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_6_25 (n : ℕ) (hlo : 6 ≤ n) (hhi : n ≤ 25) (heven : n % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact at_6
  · exact ((by decide : ¬ ((7 : ℕ) % 2 = 0)) heven).elim
  · exact at_8
  · exact ((by decide : ¬ ((9 : ℕ) % 2 = 0)) heven).elim
  · exact at_10
  · exact ((by decide : ¬ ((11 : ℕ) % 2 = 0)) heven).elim
  · exact at_12
  · exact ((by decide : ¬ ((13 : ℕ) % 2 = 0)) heven).elim
  · exact at_14
  · exact ((by decide : ¬ ((15 : ℕ) % 2 = 0)) heven).elim
  · exact at_16
  · exact ((by decide : ¬ ((17 : ℕ) % 2 = 0)) heven).elim
  · exact at_18
  · exact ((by decide : ¬ ((19 : ℕ) % 2 = 0)) heven).elim
  · exact at_20
  · exact ((by decide : ¬ ((21 : ℕ) % 2 = 0)) heven).elim
  · exact at_22
  · exact ((by decide : ¬ ((23 : ℕ) % 2 = 0)) heven).elim
  · exact at_24
  · exact ((by decide : ¬ ((25 : ℕ) % 2 = 0)) heven).elim

private theorem block_26_45 (n : ℕ) (hlo : 26 ≤ n) (hhi : n ≤ 45) (heven : n % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact at_26
  · exact ((by decide : ¬ ((27 : ℕ) % 2 = 0)) heven).elim
  · exact at_28
  · exact ((by decide : ¬ ((29 : ℕ) % 2 = 0)) heven).elim
  · exact at_30
  · exact ((by decide : ¬ ((31 : ℕ) % 2 = 0)) heven).elim
  · exact at_32
  · exact ((by decide : ¬ ((33 : ℕ) % 2 = 0)) heven).elim
  · exact at_34
  · exact ((by decide : ¬ ((35 : ℕ) % 2 = 0)) heven).elim
  · exact at_36
  · exact ((by decide : ¬ ((37 : ℕ) % 2 = 0)) heven).elim
  · exact at_38
  · exact ((by decide : ¬ ((39 : ℕ) % 2 = 0)) heven).elim
  · exact at_40
  · exact ((by decide : ¬ ((41 : ℕ) % 2 = 0)) heven).elim
  · exact at_42
  · exact ((by decide : ¬ ((43 : ℕ) % 2 = 0)) heven).elim
  · exact at_44
  · exact ((by decide : ¬ ((45 : ℕ) % 2 = 0)) heven).elim

private theorem block_46_65 (n : ℕ) (hlo : 46 ≤ n) (hhi : n ≤ 65) (heven : n % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact at_46
  · exact ((by decide : ¬ ((47 : ℕ) % 2 = 0)) heven).elim
  · exact at_48
  · exact ((by decide : ¬ ((49 : ℕ) % 2 = 0)) heven).elim
  · exact at_50
  · exact ((by decide : ¬ ((51 : ℕ) % 2 = 0)) heven).elim
  · exact at_52
  · exact ((by decide : ¬ ((53 : ℕ) % 2 = 0)) heven).elim
  · exact at_54
  · exact ((by decide : ¬ ((55 : ℕ) % 2 = 0)) heven).elim
  · exact at_56
  · exact ((by decide : ¬ ((57 : ℕ) % 2 = 0)) heven).elim
  · exact at_58
  · exact ((by decide : ¬ ((59 : ℕ) % 2 = 0)) heven).elim
  · exact at_60
  · exact ((by decide : ¬ ((61 : ℕ) % 2 = 0)) heven).elim
  · exact at_62
  · exact ((by decide : ¬ ((63 : ℕ) % 2 = 0)) heven).elim
  · exact at_64
  · exact ((by decide : ¬ ((65 : ℕ) % 2 = 0)) heven).elim

private theorem block_66_80 (n : ℕ) (hlo : 66 ≤ n) (hhi : n ≤ 80) (heven : n % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  interval_cases n
  · exact at_66
  · exact ((by decide : ¬ ((67 : ℕ) % 2 = 0)) heven).elim
  · exact at_68
  · exact ((by decide : ¬ ((69 : ℕ) % 2 = 0)) heven).elim
  · exact at_70
  · exact ((by decide : ¬ ((71 : ℕ) % 2 = 0)) heven).elim
  · exact at_72
  · exact ((by decide : ¬ ((73 : ℕ) % 2 = 0)) heven).elim
  · exact at_74
  · exact ((by decide : ¬ ((75 : ℕ) % 2 = 0)) heven).elim
  · exact at_76
  · exact ((by decide : ¬ ((77 : ℕ) % 2 = 0)) heven).elim
  · exact at_78
  · exact ((by decide : ¬ ((79 : ℕ) % 2 = 0)) heven).elim
  · exact at_80

private theorem band (n : ℕ) (hgt : 5 < n) (hle : n ≤ 80) (heven : n % 2 = 0) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  have h6 : 6 ≤ n := Nat.succ_le_of_lt hgt
  rcases Nat.lt_or_ge n 26 with h26 | h26
  · exact block_6_25 n h6 (Nat.lt_succ_iff.mp h26) heven
  rcases Nat.lt_or_ge n 46 with h46 | h46
  · exact block_26_45 n h26 (Nat.lt_succ_iff.mp h46) heven
  rcases Nat.lt_or_ge n 66 with h66 | h66
  · exact block_46_65 n h46 (Nat.lt_succ_iff.mp h66) heven
  exact block_66_80 n h66 hle heven

def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 5 < n → n ≤ 80 →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 80 < n →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n heven hgt hle
  exact band n hgt hle heven

theorem main : H1 → H2 → OMA.R_oeis_a059965_R2.H2 := by
  intro h1 h2 n heven hgt
  by_cases hle : n ≤ 80
  · exact h1 n heven hgt hle
  · exact h2 n heven (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a059965_R2_H2_R1
