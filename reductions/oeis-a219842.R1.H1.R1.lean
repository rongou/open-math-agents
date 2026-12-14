import OMAReductions.R_oeis_a219842_R1
import Mathlib

/-
  Every n with 1 < n ≤ 151 is x + y with 0 < x ≤ y and 2xy + 1 prime.
  The leftover is every n with 151 < n ≤ 10^8.
-/

namespace OMA.R_oeis_a219842_R1_H1_R1

private theorem exists_2 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 2 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 3 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 4 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 5 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 6 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_7 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 7 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 8 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_9 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 9 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 10 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_11 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 11 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 12 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 13 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 14 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 15 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 16 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 17 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 18 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 19 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 20 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 21 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 22 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 23 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 24 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 25 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 26 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 27 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 28 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 29 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 30 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 31 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 32 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 33 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 34 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 33, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 35 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 36 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 37 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 38 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 39 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 40 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 41 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 42 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 43 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 44 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 45 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 44, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 46 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 47 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 48 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 49 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 50 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 48, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 51 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 52 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 51, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 53 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 54 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 55 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 56 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 57 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 56, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 58 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 59 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 57, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 60 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 61 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 62 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 63 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 64 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 65 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 62, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 66 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 65, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 67 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 68 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 69 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 68, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 70 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 71 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 72 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 70, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 73 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 70, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 74 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 75 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 74, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 76 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 75, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 77 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 78 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 74, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 79 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 78, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 80 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 78, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 81 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 82 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 81, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 83 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 75, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 84 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 85 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 78, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 86 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 87 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 88 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 89 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 87, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 90 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 91 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 92 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 93 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 94 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 91, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 95 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 93, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 96 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 97 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 98 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 99 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 100 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 101 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 102 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 103 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 104 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 105 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 106 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 107 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 108 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 109 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 110 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 111 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 112 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 113 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 114 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 115 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 116 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 117 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 118 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 119 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 120 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 121 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 122 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 123 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 124 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 125 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 126 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 125, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 127 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 128 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 125, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 129 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 130 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 126, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 131 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 132 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 133 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 134 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 135 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 134, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 136 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 135, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 137 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 135, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 138 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 135, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 139 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 140 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 141 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 140, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 142 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 143 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 144 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 142, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 145 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 142, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 146 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 144, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 147 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 146, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 148 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 144, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 149 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 146, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 150 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 148, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 151 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 145, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2_21 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 21) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
  · exact exists_21
private theorem exists_block_22_41 (n : ℕ) (hlo : 22 ≤ n) (hhi : n ≤ 41) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
  · exact exists_41
private theorem exists_block_42_61 (n : ℕ) (hlo : 42 ≤ n) (hhi : n ≤ 61) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
private theorem exists_block_62_81 (n : ℕ) (hlo : 62 ≤ n) (hhi : n ≤ 81) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
private theorem exists_block_82_101 (n : ℕ) (hlo : 82 ≤ n) (hhi : n ≤ 101) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
  · exact exists_101
private theorem exists_block_102_121 (n : ℕ) (hlo : 102 ≤ n) (hhi : n ≤ 121) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
private theorem exists_block_122_141 (n : ℕ) (hlo : 122 ≤ n) (hhi : n ≤ 141) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
  · exact exists_141
private theorem exists_block_142_151 (n : ℕ) (hlo : 142 ≤ n) (hhi : n ≤ 151) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151

private theorem exists_of_range (n : ℕ) (hn : 1 < n) (hN : n ≤ 151) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 22 with h22 | h22
  · exact exists_block_2_21 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h22)
  rcases Nat.lt_or_ge n 42 with h42 | h42
  · exact exists_block_22_41 n h22 (Nat.lt_succ_iff.mp h42)
  rcases Nat.lt_or_ge n 62 with h62 | h62
  · exact exists_block_42_61 n h42 (Nat.lt_succ_iff.mp h62)
  rcases Nat.lt_or_ge n 82 with h82 | h82
  · exact exists_block_62_81 n h62 (Nat.lt_succ_iff.mp h82)
  rcases Nat.lt_or_ge n 102 with h102 | h102
  · exact exists_block_82_101 n h82 (Nat.lt_succ_iff.mp h102)
  rcases Nat.lt_or_ge n 122 with h122 | h122
  · exact exists_block_102_121 n h102 (Nat.lt_succ_iff.mp h122)
  rcases Nat.lt_or_ge n 142 with h142 | h142
  · exact exists_block_122_141 n h122 (Nat.lt_succ_iff.mp h142)
  exact exists_block_142_151 n h142 hN

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 151 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 151 < n → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1.H1 := by
  intro h1 h2 n hl hN
  rcases Nat.lt_or_ge 151 n with h | h
  · exact h2 n h hN
  · exact h1 n hl h

end OMA.R_oeis_a219842_R1_H1_R1
