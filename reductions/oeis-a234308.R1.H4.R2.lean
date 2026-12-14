import OMAReductions.R_oeis_a234308_R1
import Mathlib

/-
Every n with 5 < n <= 80 has k < n such that sigma(k) * phi(n - k) + 1 is a square.
The leftover is every n > 80.
-/

namespace OMA.R_oeis_a234308_R1_H4_R2

open ArithmeticFunction

private theorem at_6 :
    ∃ k x : ℕ, 0 < k ∧ k < 6 ∧ sigma 1 k * Nat.totient (6 - k) + 1 = x ^ 2 := by
  exact ⟨3, 3, by decide, by decide, by decide⟩

private theorem at_7 :
    ∃ k x : ℕ, 0 < k ∧ k < 7 ∧ sigma 1 k * Nat.totient (7 - k) + 1 = x ^ 2 := by
  exact ⟨3, 3, by decide, by decide, by decide⟩

private theorem at_8 :
    ∃ k x : ℕ, 0 < k ∧ k < 8 ∧ sigma 1 k * Nat.totient (8 - k) + 1 = x ^ 2 := by
  exact ⟨7, 3, by decide, by decide, by decide⟩

private theorem at_9 :
    ∃ k x : ℕ, 0 < k ∧ k < 9 ∧ sigma 1 k * Nat.totient (9 - k) + 1 = x ^ 2 := by
  exact ⟨3, 3, by decide, by decide, by decide⟩

private theorem at_10 :
    ∃ k x : ℕ, 0 < k ∧ k < 10 ∧ sigma 1 k * Nat.totient (10 - k) + 1 = x ^ 2 := by
  exact ⟨3, 5, by decide, by decide, by decide⟩

private theorem at_11 :
    ∃ k x : ℕ, 0 < k ∧ k < 11 ∧ sigma 1 k * Nat.totient (11 - k) + 1 = x ^ 2 := by
  exact ⟨6, 7, by decide, by decide, by decide⟩

private theorem at_12 :
    ∃ k x : ℕ, 0 < k ∧ k < 12 ∧ sigma 1 k * Nat.totient (12 - k) + 1 = x ^ 2 := by
  exact ⟨3, 5, by decide, by decide, by decide⟩

private theorem at_13 :
    ∃ k x : ℕ, 0 < k ∧ k < 13 ∧ sigma 1 k * Nat.totient (13 - k) + 1 = x ^ 2 := by
  exact ⟨5, 5, by decide, by decide, by decide⟩

private theorem at_14 :
    ∃ k x : ℕ, 0 < k ∧ k < 14 ∧ sigma 1 k * Nat.totient (14 - k) + 1 = x ^ 2 := by
  exact ⟨6, 7, by decide, by decide, by decide⟩

private theorem at_15 :
    ∃ k x : ℕ, 0 < k ∧ k < 15 ∧ sigma 1 k * Nat.totient (15 - k) + 1 = x ^ 2 := by
  exact ⟨5, 5, by decide, by decide, by decide⟩

private theorem at_16 :
    ∃ k x : ℕ, 0 < k ∧ k < 16 ∧ sigma 1 k * Nat.totient (16 - k) + 1 = x ^ 2 := by
  exact ⟨1, 3, by decide, by decide, by decide⟩

private theorem at_17 :
    ∃ k x : ℕ, 0 < k ∧ k < 17 ∧ sigma 1 k * Nat.totient (17 - k) + 1 = x ^ 2 := by
  exact ⟨1, 3, by decide, by decide, by decide⟩

private theorem at_18 :
    ∃ k x : ℕ, 0 < k ∧ k < 18 ∧ sigma 1 k * Nat.totient (18 - k) + 1 = x ^ 2 := by
  exact ⟨2, 5, by decide, by decide, by decide⟩

private theorem at_19 :
    ∃ k x : ℕ, 0 < k ∧ k < 19 ∧ sigma 1 k * Nat.totient (19 - k) + 1 = x ^ 2 := by
  exact ⟨2, 7, by decide, by decide, by decide⟩

private theorem at_20 :
    ∃ k x : ℕ, 0 < k ∧ k < 20 ∧ sigma 1 k * Nat.totient (20 - k) + 1 = x ^ 2 := by
  exact ⟨5, 7, by decide, by decide, by decide⟩

private theorem at_21 :
    ∃ k x : ℕ, 0 < k ∧ k < 21 ∧ sigma 1 k * Nat.totient (21 - k) + 1 = x ^ 2 := by
  exact ⟨1, 3, by decide, by decide, by decide⟩

private theorem at_22 :
    ∃ k x : ℕ, 0 < k ∧ k < 22 ∧ sigma 1 k * Nat.totient (22 - k) + 1 = x ^ 2 := by
  exact ⟨2, 5, by decide, by decide, by decide⟩

private theorem at_23 :
    ∃ k x : ℕ, 0 < k ∧ k < 23 ∧ sigma 1 k * Nat.totient (23 - k) + 1 = x ^ 2 := by
  exact ⟨8, 11, by decide, by decide, by decide⟩

private theorem at_24 :
    ∃ k x : ℕ, 0 < k ∧ k < 24 ∧ sigma 1 k * Nat.totient (24 - k) + 1 = x ^ 2 := by
  exact ⟨3, 7, by decide, by decide, by decide⟩

private theorem at_25 :
    ∃ k x : ℕ, 0 < k ∧ k < 25 ∧ sigma 1 k * Nat.totient (25 - k) + 1 = x ^ 2 := by
  exact ⟨1, 3, by decide, by decide, by decide⟩

private theorem at_26 :
    ∃ k x : ℕ, 0 < k ∧ k < 26 ∧ sigma 1 k * Nat.totient (26 - k) + 1 = x ^ 2 := by
  exact ⟨2, 5, by decide, by decide, by decide⟩

private theorem at_27 :
    ∃ k x : ℕ, 0 < k ∧ k < 27 ∧ sigma 1 k * Nat.totient (27 - k) + 1 = x ^ 2 := by
  exact ⟨10, 17, by decide, by decide, by decide⟩

private theorem at_28 :
    ∃ k x : ℕ, 0 < k ∧ k < 28 ∧ sigma 1 k * Nat.totient (28 - k) + 1 = x ^ 2 := by
  exact ⟨3, 9, by decide, by decide, by decide⟩

private theorem at_29 :
    ∃ k x : ℕ, 0 < k ∧ k < 29 ∧ sigma 1 k * Nat.totient (29 - k) + 1 = x ^ 2 := by
  exact ⟨3, 7, by decide, by decide, by decide⟩

private theorem at_30 :
    ∃ k x : ℕ, 0 < k ∧ k < 30 ∧ sigma 1 k * Nat.totient (30 - k) + 1 = x ^ 2 := by
  exact ⟨5, 11, by decide, by decide, by decide⟩

private theorem at_31 :
    ∃ k x : ℕ, 0 < k ∧ k < 31 ∧ sigma 1 k * Nat.totient (31 - k) + 1 = x ^ 2 := by
  exact ⟨1, 3, by decide, by decide, by decide⟩

private theorem at_32 :
    ∃ k x : ℕ, 0 < k ∧ k < 32 ∧ sigma 1 k * Nat.totient (32 - k) + 1 = x ^ 2 := by
  exact ⟨2, 5, by decide, by decide, by decide⟩

private theorem at_33 :
    ∃ k x : ℕ, 0 < k ∧ k < 33 ∧ sigma 1 k * Nat.totient (33 - k) + 1 = x ^ 2 := by
  exact ⟨11, 11, by decide, by decide, by decide⟩

private theorem at_34 :
    ∃ k x : ℕ, 0 < k ∧ k < 34 ∧ sigma 1 k * Nat.totient (34 - k) + 1 = x ^ 2 := by
  exact ⟨2, 7, by decide, by decide, by decide⟩

private theorem at_35 :
    ∃ k x : ℕ, 0 < k ∧ k < 35 ∧ sigma 1 k * Nat.totient (35 - k) + 1 = x ^ 2 := by
  exact ⟨5, 7, by decide, by decide, by decide⟩

private theorem at_36 :
    ∃ k x : ℕ, 0 < k ∧ k < 36 ∧ sigma 1 k * Nat.totient (36 - k) + 1 = x ^ 2 := by
  exact ⟨1, 5, by decide, by decide, by decide⟩

private theorem at_37 :
    ∃ k x : ℕ, 0 < k ∧ k < 37 ∧ sigma 1 k * Nat.totient (37 - k) + 1 = x ^ 2 := by
  exact ⟨6, 19, by decide, by decide, by decide⟩

private theorem at_38 :
    ∃ k x : ℕ, 0 < k ∧ k < 38 ∧ sigma 1 k * Nat.totient (38 - k) + 1 = x ^ 2 := by
  exact ⟨5, 11, by decide, by decide, by decide⟩

private theorem at_39 :
    ∃ k x : ℕ, 0 < k ∧ k < 39 ∧ sigma 1 k * Nat.totient (39 - k) + 1 = x ^ 2 := by
  exact ⟨3, 7, by decide, by decide, by decide⟩

private theorem at_40 :
    ∃ k x : ℕ, 0 < k ∧ k < 40 ∧ sigma 1 k * Nat.totient (40 - k) + 1 = x ^ 2 := by
  exact ⟨1, 5, by decide, by decide, by decide⟩

private theorem at_41 :
    ∃ k x : ℕ, 0 < k ∧ k < 41 ∧ sigma 1 k * Nat.totient (41 - k) + 1 = x ^ 2 := by
  exact ⟨6, 17, by decide, by decide, by decide⟩

private theorem at_42 :
    ∃ k x : ℕ, 0 < k ∧ k < 42 ∧ sigma 1 k * Nat.totient (42 - k) + 1 = x ^ 2 := by
  exact ⟨2, 7, by decide, by decide, by decide⟩

private theorem at_43 :
    ∃ k x : ℕ, 0 < k ∧ k < 43 ∧ sigma 1 k * Nat.totient (43 - k) + 1 = x ^ 2 := by
  exact ⟨2, 11, by decide, by decide, by decide⟩

private theorem at_44 :
    ∃ k x : ℕ, 0 < k ∧ k < 44 ∧ sigma 1 k * Nat.totient (44 - k) + 1 = x ^ 2 := by
  exact ⟨7, 17, by decide, by decide, by decide⟩

private theorem at_45 :
    ∃ k x : ℕ, 0 < k ∧ k < 45 ∧ sigma 1 k * Nat.totient (45 - k) + 1 = x ^ 2 := by
  exact ⟨3, 7, by decide, by decide, by decide⟩

private theorem at_46 :
    ∃ k x : ℕ, 0 < k ∧ k < 46 ∧ sigma 1 k * Nat.totient (46 - k) + 1 = x ^ 2 := by
  exact ⟨1, 5, by decide, by decide, by decide⟩

private theorem at_47 :
    ∃ k x : ℕ, 0 < k ∧ k < 47 ∧ sigma 1 k * Nat.totient (47 - k) + 1 = x ^ 2 := by
  exact ⟨3, 9, by decide, by decide, by decide⟩

private theorem at_48 :
    ∃ k x : ℕ, 0 < k ∧ k < 48 ∧ sigma 1 k * Nat.totient (48 - k) + 1 = x ^ 2 := by
  exact ⟨40, 19, by decide, by decide, by decide⟩

private theorem at_49 :
    ∃ k x : ℕ, 0 < k ∧ k < 49 ∧ sigma 1 k * Nat.totient (49 - k) + 1 = x ^ 2 := by
  exact ⟨4, 13, by decide, by decide, by decide⟩

private theorem at_50 :
    ∃ k x : ℕ, 0 < k ∧ k < 50 ∧ sigma 1 k * Nat.totient (50 - k) + 1 = x ^ 2 := by
  exact ⟨2, 7, by decide, by decide, by decide⟩

private theorem at_51 :
    ∃ k x : ℕ, 0 < k ∧ k < 51 ∧ sigma 1 k * Nat.totient (51 - k) + 1 = x ^ 2 := by
  exact ⟨6, 17, by decide, by decide, by decide⟩

private theorem at_52 :
    ∃ k x : ℕ, 0 < k ∧ k < 52 ∧ sigma 1 k * Nat.totient (52 - k) + 1 = x ^ 2 := by
  exact ⟨3, 13, by decide, by decide, by decide⟩

private theorem at_53 :
    ∃ k x : ℕ, 0 < k ∧ k < 53 ∧ sigma 1 k * Nat.totient (53 - k) + 1 = x ^ 2 := by
  exact ⟨1, 5, by decide, by decide, by decide⟩

private theorem at_54 :
    ∃ k x : ℕ, 0 < k ∧ k < 54 ∧ sigma 1 k * Nat.totient (54 - k) + 1 = x ^ 2 := by
  exact ⟨10, 19, by decide, by decide, by decide⟩

private theorem at_55 :
    ∃ k x : ℕ, 0 < k ∧ k < 55 ∧ sigma 1 k * Nat.totient (55 - k) + 1 = x ^ 2 := by
  exact ⟨4, 15, by decide, by decide, by decide⟩

private theorem at_56 :
    ∃ k x : ℕ, 0 < k ∧ k < 56 ∧ sigma 1 k * Nat.totient (56 - k) + 1 = x ^ 2 := by
  exact ⟨4, 13, by decide, by decide, by decide⟩

private theorem at_57 :
    ∃ k x : ℕ, 0 < k ∧ k < 57 ∧ sigma 1 k * Nat.totient (57 - k) + 1 = x ^ 2 := by
  exact ⟨1, 5, by decide, by decide, by decide⟩

private theorem at_58 :
    ∃ k x : ℕ, 0 < k ∧ k < 58 ∧ sigma 1 k * Nat.totient (58 - k) + 1 = x ^ 2 := by
  exact ⟨6, 17, by decide, by decide, by decide⟩

private theorem at_59 :
    ∃ k x : ℕ, 0 < k ∧ k < 59 ∧ sigma 1 k * Nat.totient (59 - k) + 1 = x ^ 2 := by
  exact ⟨6, 25, by decide, by decide, by decide⟩

private theorem at_60 :
    ∃ k x : ℕ, 0 < k ∧ k < 60 ∧ sigma 1 k * Nat.totient (60 - k) + 1 = x ^ 2 := by
  exact ⟨4, 13, by decide, by decide, by decide⟩

private theorem at_61 :
    ∃ k x : ℕ, 0 < k ∧ k < 61 ∧ sigma 1 k * Nat.totient (61 - k) + 1 = x ^ 2 := by
  exact ⟨13, 15, by decide, by decide, by decide⟩

private theorem at_62 :
    ∃ k x : ℕ, 0 < k ∧ k < 62 ∧ sigma 1 k * Nat.totient (62 - k) + 1 = x ^ 2 := by
  exact ⟨2, 7, by decide, by decide, by decide⟩

private theorem at_63 :
    ∃ k x : ℕ, 0 < k ∧ k < 63 ∧ sigma 1 k * Nat.totient (63 - k) + 1 = x ^ 2 := by
  exact ⟨5, 13, by decide, by decide, by decide⟩

private theorem at_64 :
    ∃ k x : ℕ, 0 < k ∧ k < 64 ∧ sigma 1 k * Nat.totient (64 - k) + 1 = x ^ 2 := by
  exact ⟨7, 17, by decide, by decide, by decide⟩

private theorem at_65 :
    ∃ k x : ℕ, 0 < k ∧ k < 65 ∧ sigma 1 k * Nat.totient (65 - k) + 1 = x ^ 2 := by
  exact ⟨3, 11, by decide, by decide, by decide⟩

private theorem at_66 :
    ∃ k x : ℕ, 0 < k ∧ k < 66 ∧ sigma 1 k * Nat.totient (66 - k) + 1 = x ^ 2 := by
  exact ⟨1, 7, by decide, by decide, by decide⟩

private theorem at_67 :
    ∃ k x : ℕ, 0 < k ∧ k < 67 ∧ sigma 1 k * Nat.totient (67 - k) + 1 = x ^ 2 := by
  exact ⟨11, 17, by decide, by decide, by decide⟩

private theorem at_68 :
    ∃ k x : ℕ, 0 < k ∧ k < 68 ∧ sigma 1 k * Nat.totient (68 - k) + 1 = x ^ 2 := by
  exact ⟨4, 15, by decide, by decide, by decide⟩

private theorem at_69 :
    ∃ k x : ℕ, 0 < k ∧ k < 69 ∧ sigma 1 k * Nat.totient (69 - k) + 1 = x ^ 2 := by
  exact ⟨3, 9, by decide, by decide, by decide⟩

private theorem at_70 :
    ∃ k x : ℕ, 0 < k ∧ k < 70 ∧ sigma 1 k * Nat.totient (70 - k) + 1 = x ^ 2 := by
  exact ⟨5, 17, by decide, by decide, by decide⟩

private theorem at_71 :
    ∃ k x : ℕ, 0 < k ∧ k < 71 ∧ sigma 1 k * Nat.totient (71 - k) + 1 = x ^ 2 := by
  exact ⟨1, 5, by decide, by decide, by decide⟩

private theorem at_72 :
    ∃ k x : ℕ, 0 < k ∧ k < 72 ∧ sigma 1 k * Nat.totient (72 - k) + 1 = x ^ 2 := by
  exact ⟨4, 15, by decide, by decide, by decide⟩

private theorem at_73 :
    ∃ k x : ℕ, 0 < k ∧ k < 73 ∧ sigma 1 k * Nat.totient (73 - k) + 1 = x ^ 2 := by
  exact ⟨1, 5, by decide, by decide, by decide⟩

private theorem at_74 :
    ∃ k x : ℕ, 0 < k ∧ k < 74 ∧ sigma 1 k * Nat.totient (74 - k) + 1 = x ^ 2 := by
  exact ⟨4, 13, by decide, by decide, by decide⟩

private theorem at_75 :
    ∃ k x : ℕ, 0 < k ∧ k < 75 ∧ sigma 1 k * Nat.totient (75 - k) + 1 = x ^ 2 := by
  exact ⟨6, 23, by decide, by decide, by decide⟩

private theorem at_76 :
    ∃ k x : ℕ, 0 < k ∧ k < 76 ∧ sigma 1 k * Nat.totient (76 - k) + 1 = x ^ 2 := by
  exact ⟨3, 17, by decide, by decide, by decide⟩

private theorem at_77 :
    ∃ k x : ℕ, 0 < k ∧ k < 77 ∧ sigma 1 k * Nat.totient (77 - k) + 1 = x ^ 2 := by
  exact ⟨2, 11, by decide, by decide, by decide⟩

private theorem at_78 :
    ∃ k x : ℕ, 0 < k ∧ k < 78 ∧ sigma 1 k * Nat.totient (78 - k) + 1 = x ^ 2 := by
  exact ⟨6, 17, by decide, by decide, by decide⟩

private theorem at_79 :
    ∃ k x : ℕ, 0 < k ∧ k < 79 ∧ sigma 1 k * Nat.totient (79 - k) + 1 = x ^ 2 := by
  exact ⟨1, 5, by decide, by decide, by decide⟩

private theorem at_80 :
    ∃ k x : ℕ, 0 < k ∧ k < 80 ∧ sigma 1 k * Nat.totient (80 - k) + 1 = x ^ 2 := by
  exact ⟨8, 19, by decide, by decide, by decide⟩

private theorem block_6_20 (n : ℕ) (hlo : 6 ≤ n) (hhi : n ≤ 20) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact at_6
  · exact at_7
  · exact at_8
  · exact at_9
  · exact at_10
  · exact at_11
  · exact at_12
  · exact at_13
  · exact at_14
  · exact at_15
  · exact at_16
  · exact at_17
  · exact at_18
  · exact at_19
  · exact at_20

private theorem block_21_35 (n : ℕ) (hlo : 21 ≤ n) (hhi : n ≤ 35) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact at_21
  · exact at_22
  · exact at_23
  · exact at_24
  · exact at_25
  · exact at_26
  · exact at_27
  · exact at_28
  · exact at_29
  · exact at_30
  · exact at_31
  · exact at_32
  · exact at_33
  · exact at_34
  · exact at_35

private theorem block_36_50 (n : ℕ) (hlo : 36 ≤ n) (hhi : n ≤ 50) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact at_36
  · exact at_37
  · exact at_38
  · exact at_39
  · exact at_40
  · exact at_41
  · exact at_42
  · exact at_43
  · exact at_44
  · exact at_45
  · exact at_46
  · exact at_47
  · exact at_48
  · exact at_49
  · exact at_50

private theorem block_51_65 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 65) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact at_51
  · exact at_52
  · exact at_53
  · exact at_54
  · exact at_55
  · exact at_56
  · exact at_57
  · exact at_58
  · exact at_59
  · exact at_60
  · exact at_61
  · exact at_62
  · exact at_63
  · exact at_64
  · exact at_65

private theorem block_66_80 (n : ℕ) (hlo : 66 ≤ n) (hhi : n ≤ 80) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact at_66
  · exact at_67
  · exact at_68
  · exact at_69
  · exact at_70
  · exact at_71
  · exact at_72
  · exact at_73
  · exact at_74
  · exact at_75
  · exact at_76
  · exact at_77
  · exact at_78
  · exact at_79
  · exact at_80

private theorem band (n : ℕ) (hgt : 5 < n) (hle : n ≤ 80) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  have h6 : 6 ≤ n := Nat.succ_le_of_lt hgt
  rcases Nat.lt_or_ge n 21 with h21 | h21
  · exact block_6_20 n h6 (Nat.lt_succ_iff.mp h21)
  rcases Nat.lt_or_ge n 36 with h36 | h36
  · exact block_21_35 n h21 (Nat.lt_succ_iff.mp h36)
  rcases Nat.lt_or_ge n 51 with h51 | h51
  · exact block_36_50 n h36 (Nat.lt_succ_iff.mp h51)
  rcases Nat.lt_or_ge n 66 with h66 | h66
  · exact block_51_65 n h51 (Nat.lt_succ_iff.mp h66)
  exact block_66_80 n h66 hle

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 80 →
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 80 < n →
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2

theorem H1_holds : H1 := by
  intro n hgt hle
  exact band n hgt hle

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1.H4 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 80
  · exact h1 n hn hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a234308_R1_H4_R2
