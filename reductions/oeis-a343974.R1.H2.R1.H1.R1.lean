import OMAReductions.R_oeis_a343974_R1_H2_R1
import Mathlib

/-
  Every n ≤ 200 is a + b with 6a+5, 6a+7 and 6b+7 all prime.
  The leftover is every n > 200.
-/

namespace OMA.R_oeis_a343974_R1_H2_R1_H1_R1

private theorem at_0 :
    ∃ a b : ℕ, a + b = 0 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1 :
    ∃ a b : ℕ, a + b = 1 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_2 :
    ∃ a b : ℕ, a + b = 2 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_3 :
    ∃ a b : ℕ, a + b = 3 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_4 :
    ∃ a b : ℕ, a + b = 4 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_5 :
    ∃ a b : ℕ, a + b = 5 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_6 :
    ∃ a b : ℕ, a + b = 6 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_7 :
    ∃ a b : ℕ, a + b = 7 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_8 :
    ∃ a b : ℕ, a + b = 8 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_9 :
    ∃ a b : ℕ, a + b = 9 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_10 :
    ∃ a b : ℕ, a + b = 10 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_11 :
    ∃ a b : ℕ, a + b = 11 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_12 :
    ∃ a b : ℕ, a + b = 12 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_13 :
    ∃ a b : ℕ, a + b = 13 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_14 :
    ∃ a b : ℕ, a + b = 14 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_15 :
    ∃ a b : ℕ, a + b = 15 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_16 :
    ∃ a b : ℕ, a + b = 16 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_17 :
    ∃ a b : ℕ, a + b = 17 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_18 :
    ∃ a b : ℕ, a + b = 18 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_19 :
    ∃ a b : ℕ, a + b = 19 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_20 :
    ∃ a b : ℕ, a + b = 20 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_21 :
    ∃ a b : ℕ, a + b = 21 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_22 :
    ∃ a b : ℕ, a + b = 22 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_23 :
    ∃ a b : ℕ, a + b = 23 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_24 :
    ∃ a b : ℕ, a + b = 24 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_25 :
    ∃ a b : ℕ, a + b = 25 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_26 :
    ∃ a b : ℕ, a + b = 26 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_27 :
    ∃ a b : ℕ, a + b = 27 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_28 :
    ∃ a b : ℕ, a + b = 28 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_29 :
    ∃ a b : ℕ, a + b = 29 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_30 :
    ∃ a b : ℕ, a + b = 30 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_31 :
    ∃ a b : ℕ, a + b = 31 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_32 :
    ∃ a b : ℕ, a + b = 32 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 32, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_33 :
    ∃ a b : ℕ, a + b = 33 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 32, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_34 :
    ∃ a b : ℕ, a + b = 34 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_35 :
    ∃ a b : ℕ, a + b = 35 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_36 :
    ∃ a b : ℕ, a + b = 36 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_37 :
    ∃ a b : ℕ, a + b = 37 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_38 :
    ∃ a b : ℕ, a + b = 38 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_39 :
    ∃ a b : ℕ, a + b = 39 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_40 :
    ∃ a b : ℕ, a + b = 40 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_41 :
    ∃ a b : ℕ, a + b = 41 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_42 :
    ∃ a b : ℕ, a + b = 42 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨6, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_43 :
    ∃ a b : ℕ, a + b = 43 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨4, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_44 :
    ∃ a b : ℕ, a + b = 44 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 44, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_45 :
    ∃ a b : ℕ, a + b = 45 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 45, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_46 :
    ∃ a b : ℕ, a + b = 46 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 46, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_47 :
    ∃ a b : ℕ, a + b = 47 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 46, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_48 :
    ∃ a b : ℕ, a + b = 48 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 46, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_49 :
    ∃ a b : ℕ, a + b = 49 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨4, 45, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_50 :
    ∃ a b : ℕ, a + b = 50 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 50, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_51 :
    ∃ a b : ℕ, a + b = 51 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 51, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_52 :
    ∃ a b : ℕ, a + b = 52 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 51, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_53 :
    ∃ a b : ℕ, a + b = 53 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 51, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_54 :
    ∃ a b : ℕ, a + b = 54 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 54, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_55 :
    ∃ a b : ℕ, a + b = 55 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 55, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_56 :
    ∃ a b : ℕ, a + b = 56 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 55, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_57 :
    ∃ a b : ℕ, a + b = 57 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 57, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_58 :
    ∃ a b : ℕ, a + b = 58 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 57, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_59 :
    ∃ a b : ℕ, a + b = 59 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 57, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_60 :
    ∃ a b : ℕ, a + b = 60 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 60, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_61 :
    ∃ a b : ℕ, a + b = 61 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_62 :
    ∃ a b : ℕ, a + b = 62 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 62, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_63 :
    ∃ a b : ℕ, a + b = 63 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 62, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_64 :
    ∃ a b : ℕ, a + b = 64 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 62, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_65 :
    ∃ a b : ℕ, a + b = 65 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 65, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_66 :
    ∃ a b : ℕ, a + b = 66 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 65, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_67 :
    ∃ a b : ℕ, a + b = 67 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_68 :
    ∃ a b : ℕ, a + b = 68 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_69 :
    ∃ a b : ℕ, a + b = 69 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_70 :
    ∃ a b : ℕ, a + b = 70 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_71 :
    ∃ a b : ℕ, a + b = 71 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_72 :
    ∃ a b : ℕ, a + b = 72 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 72, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_73 :
    ∃ a b : ℕ, a + b = 73 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 72, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_74 :
    ∃ a b : ℕ, a + b = 74 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 72, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_75 :
    ∃ a b : ℕ, a + b = 75 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 75, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_76 :
    ∃ a b : ℕ, a + b = 76 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 76, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_77 :
    ∃ a b : ℕ, a + b = 77 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 76, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_78 :
    ∃ a b : ℕ, a + b = 78 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 76, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_79 :
    ∃ a b : ℕ, a + b = 79 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨4, 75, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_80 :
    ∃ a b : ℕ, a + b = 80 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 80, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_81 :
    ∃ a b : ℕ, a + b = 81 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 80, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_82 :
    ∃ a b : ℕ, a + b = 82 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 82, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_83 :
    ∃ a b : ℕ, a + b = 83 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 82, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_84 :
    ∃ a b : ℕ, a + b = 84 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 82, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_85 :
    ∃ a b : ℕ, a + b = 85 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨9, 76, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_86 :
    ∃ a b : ℕ, a + b = 86 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_87 :
    ∃ a b : ℕ, a + b = 87 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_88 :
    ∃ a b : ℕ, a + b = 88 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_89 :
    ∃ a b : ℕ, a + b = 89 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_90 :
    ∃ a b : ℕ, a + b = 90 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_91 :
    ∃ a b : ℕ, a + b = 91 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_92 :
    ∃ a b : ℕ, a + b = 92 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_93 :
    ∃ a b : ℕ, a + b = 93 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨4, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_94 :
    ∃ a b : ℕ, a + b = 94 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_95 :
    ∃ a b : ℕ, a + b = 95 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_96 :
    ∃ a b : ℕ, a + b = 96 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_97 :
    ∃ a b : ℕ, a + b = 97 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_98 :
    ∃ a b : ℕ, a + b = 98 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨4, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_99 :
    ∃ a b : ℕ, a + b = 99 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_100 :
    ∃ a b : ℕ, a + b = 100 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_101 :
    ∃ a b : ℕ, a + b = 101 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_102 :
    ∃ a b : ℕ, a + b = 102 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_103 :
    ∃ a b : ℕ, a + b = 103 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_104 :
    ∃ a b : ℕ, a + b = 104 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_105 :
    ∃ a b : ℕ, a + b = 105 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_106 :
    ∃ a b : ℕ, a + b = 106 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_107 :
    ∃ a b : ℕ, a + b = 107 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_108 :
    ∃ a b : ℕ, a + b = 108 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_109 :
    ∃ a b : ℕ, a + b = 109 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_110 :
    ∃ a b : ℕ, a + b = 110 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_111 :
    ∃ a b : ℕ, a + b = 111 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_112 :
    ∃ a b : ℕ, a + b = 112 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_113 :
    ∃ a b : ℕ, a + b = 113 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_114 :
    ∃ a b : ℕ, a + b = 114 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_115 :
    ∃ a b : ℕ, a + b = 115 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_116 :
    ∃ a b : ℕ, a + b = 116 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_117 :
    ∃ a b : ℕ, a + b = 117 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_118 :
    ∃ a b : ℕ, a + b = 118 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_119 :
    ∃ a b : ℕ, a + b = 119 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_120 :
    ∃ a b : ℕ, a + b = 120 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_121 :
    ∃ a b : ℕ, a + b = 121 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_122 :
    ∃ a b : ℕ, a + b = 122 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_123 :
    ∃ a b : ℕ, a + b = 123 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_124 :
    ∃ a b : ℕ, a + b = 124 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_125 :
    ∃ a b : ℕ, a + b = 125 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 125, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_126 :
    ∃ a b : ℕ, a + b = 126 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 125, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_127 :
    ∃ a b : ℕ, a + b = 127 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_128 :
    ∃ a b : ℕ, a + b = 128 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_129 :
    ∃ a b : ℕ, a + b = 129 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_130 :
    ∃ a b : ℕ, a + b = 130 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 130, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_131 :
    ∃ a b : ℕ, a + b = 131 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 130, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_132 :
    ∃ a b : ℕ, a + b = 132 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 130, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_133 :
    ∃ a b : ℕ, a + b = 133 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨6, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_134 :
    ∃ a b : ℕ, a + b = 134 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 134, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_135 :
    ∃ a b : ℕ, a + b = 135 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 134, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_136 :
    ∃ a b : ℕ, a + b = 136 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 136, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_137 :
    ∃ a b : ℕ, a + b = 137 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_138 :
    ∃ a b : ℕ, a + b = 138 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_139 :
    ∃ a b : ℕ, a + b = 139 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_140 :
    ∃ a b : ℕ, a + b = 140 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨4, 136, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_141 :
    ∃ a b : ℕ, a + b = 141 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 141, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_142 :
    ∃ a b : ℕ, a + b = 142 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 142, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_143 :
    ∃ a b : ℕ, a + b = 143 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 142, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_144 :
    ∃ a b : ℕ, a + b = 144 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 142, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_145 :
    ∃ a b : ℕ, a + b = 145 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 145, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_146 :
    ∃ a b : ℕ, a + b = 146 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 146, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_147 :
    ∃ a b : ℕ, a + b = 147 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 146, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_148 :
    ∃ a b : ℕ, a + b = 148 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 146, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_149 :
    ∃ a b : ℕ, a + b = 149 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨4, 145, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_150 :
    ∃ a b : ℕ, a + b = 150 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 150, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_151 :
    ∃ a b : ℕ, a + b = 151 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 150, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_152 :
    ∃ a b : ℕ, a + b = 152 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 152, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_153 :
    ∃ a b : ℕ, a + b = 153 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 152, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_154 :
    ∃ a b : ℕ, a + b = 154 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 152, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_155 :
    ∃ a b : ℕ, a + b = 155 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 155, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_156 :
    ∃ a b : ℕ, a + b = 156 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 155, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_157 :
    ∃ a b : ℕ, a + b = 157 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 155, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_158 :
    ∃ a b : ℕ, a + b = 158 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨6, 152, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_159 :
    ∃ a b : ℕ, a + b = 159 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨4, 155, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_160 :
    ∃ a b : ℕ, a + b = 160 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 160, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_161 :
    ∃ a b : ℕ, a + b = 161 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 160, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_162 :
    ∃ a b : ℕ, a + b = 162 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 160, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_163 :
    ∃ a b : ℕ, a + b = 163 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨11, 152, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_164 :
    ∃ a b : ℕ, a + b = 164 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 164, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_165 :
    ∃ a b : ℕ, a + b = 165 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 165, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_166 :
    ∃ a b : ℕ, a + b = 166 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 165, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_167 :
    ∃ a b : ℕ, a + b = 167 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_168 :
    ∃ a b : ℕ, a + b = 168 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_169 :
    ∃ a b : ℕ, a + b = 169 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 169, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_170 :
    ∃ a b : ℕ, a + b = 170 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 169, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_171 :
    ∃ a b : ℕ, a + b = 171 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 171, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_172 :
    ∃ a b : ℕ, a + b = 172 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 172, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_173 :
    ∃ a b : ℕ, a + b = 173 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 172, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_174 :
    ∃ a b : ℕ, a + b = 174 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 174, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_175 :
    ∃ a b : ℕ, a + b = 175 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 174, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_176 :
    ∃ a b : ℕ, a + b = 176 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 176, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_177 :
    ∃ a b : ℕ, a + b = 177 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 177, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_178 :
    ∃ a b : ℕ, a + b = 178 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 177, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_179 :
    ∃ a b : ℕ, a + b = 179 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 177, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_180 :
    ∃ a b : ℕ, a + b = 180 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 180, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_181 :
    ∃ a b : ℕ, a + b = 181 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_182 :
    ∃ a b : ℕ, a + b = 182 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_183 :
    ∃ a b : ℕ, a + b = 183 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 181, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_184 :
    ∃ a b : ℕ, a + b = 184 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨4, 180, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_185 :
    ∃ a b : ℕ, a + b = 185 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 185, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_186 :
    ∃ a b : ℕ, a + b = 186 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 186, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_187 :
    ∃ a b : ℕ, a + b = 187 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 187, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_188 :
    ∃ a b : ℕ, a + b = 188 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 187, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_189 :
    ∃ a b : ℕ, a + b = 189 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 187, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_190 :
    ∃ a b : ℕ, a + b = 190 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨4, 186, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_191 :
    ∃ a b : ℕ, a + b = 191 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_192 :
    ∃ a b : ℕ, a + b = 192 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_193 :
    ∃ a b : ℕ, a + b = 193 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_194 :
    ∃ a b : ℕ, a + b = 194 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 194, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_195 :
    ∃ a b : ℕ, a + b = 195 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 194, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_196 :
    ∃ a b : ℕ, a + b = 196 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨2, 194, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_197 :
    ∃ a b : ℕ, a + b = 197 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨6, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_198 :
    ∃ a b : ℕ, a + b = 198 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨4, 194, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_199 :
    ∃ a b : ℕ, a + b = 199 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨0, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_200 :
    ∃ a b : ℕ, a + b = 200 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  exact ⟨1, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_0_19 (n : ℕ) (hn : 0 ≤ n) (hN : n ≤ 19) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact at_0
  · exact at_1
  · exact at_2
  · exact at_3
  · exact at_4
  · exact at_5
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

private theorem block_20_39 (n : ℕ) (hn : 20 ≤ n) (hN : n ≤ 39) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact at_20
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
  · exact at_36
  · exact at_37
  · exact at_38
  · exact at_39

private theorem block_40_59 (n : ℕ) (hn : 40 ≤ n) (hN : n ≤ 59) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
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
  · exact at_51
  · exact at_52
  · exact at_53
  · exact at_54
  · exact at_55
  · exact at_56
  · exact at_57
  · exact at_58
  · exact at_59

private theorem block_60_79 (n : ℕ) (hn : 60 ≤ n) (hN : n ≤ 79) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact at_60
  · exact at_61
  · exact at_62
  · exact at_63
  · exact at_64
  · exact at_65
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

private theorem block_80_99 (n : ℕ) (hn : 80 ≤ n) (hN : n ≤ 99) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact at_80
  · exact at_81
  · exact at_82
  · exact at_83
  · exact at_84
  · exact at_85
  · exact at_86
  · exact at_87
  · exact at_88
  · exact at_89
  · exact at_90
  · exact at_91
  · exact at_92
  · exact at_93
  · exact at_94
  · exact at_95
  · exact at_96
  · exact at_97
  · exact at_98
  · exact at_99

private theorem block_100_119 (n : ℕ) (hn : 100 ≤ n) (hN : n ≤ 119) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact at_100
  · exact at_101
  · exact at_102
  · exact at_103
  · exact at_104
  · exact at_105
  · exact at_106
  · exact at_107
  · exact at_108
  · exact at_109
  · exact at_110
  · exact at_111
  · exact at_112
  · exact at_113
  · exact at_114
  · exact at_115
  · exact at_116
  · exact at_117
  · exact at_118
  · exact at_119

private theorem block_120_139 (n : ℕ) (hn : 120 ≤ n) (hN : n ≤ 139) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact at_120
  · exact at_121
  · exact at_122
  · exact at_123
  · exact at_124
  · exact at_125
  · exact at_126
  · exact at_127
  · exact at_128
  · exact at_129
  · exact at_130
  · exact at_131
  · exact at_132
  · exact at_133
  · exact at_134
  · exact at_135
  · exact at_136
  · exact at_137
  · exact at_138
  · exact at_139

private theorem block_140_159 (n : ℕ) (hn : 140 ≤ n) (hN : n ≤ 159) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact at_140
  · exact at_141
  · exact at_142
  · exact at_143
  · exact at_144
  · exact at_145
  · exact at_146
  · exact at_147
  · exact at_148
  · exact at_149
  · exact at_150
  · exact at_151
  · exact at_152
  · exact at_153
  · exact at_154
  · exact at_155
  · exact at_156
  · exact at_157
  · exact at_158
  · exact at_159

private theorem block_160_179 (n : ℕ) (hn : 160 ≤ n) (hN : n ≤ 179) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact at_160
  · exact at_161
  · exact at_162
  · exact at_163
  · exact at_164
  · exact at_165
  · exact at_166
  · exact at_167
  · exact at_168
  · exact at_169
  · exact at_170
  · exact at_171
  · exact at_172
  · exact at_173
  · exact at_174
  · exact at_175
  · exact at_176
  · exact at_177
  · exact at_178
  · exact at_179

private theorem block_180_199 (n : ℕ) (hn : 180 ≤ n) (hN : n ≤ 199) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact at_180
  · exact at_181
  · exact at_182
  · exact at_183
  · exact at_184
  · exact at_185
  · exact at_186
  · exact at_187
  · exact at_188
  · exact at_189
  · exact at_190
  · exact at_191
  · exact at_192
  · exact at_193
  · exact at_194
  · exact at_195
  · exact at_196
  · exact at_197
  · exact at_198
  · exact at_199

private theorem block_200_200 (n : ℕ) (hn : 200 ≤ n) (hN : n ≤ 200) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact at_200

private theorem band (n : ℕ) (hN : n ≤ 200) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact block_0_19 n (Nat.zero_le _) (Nat.lt_succ_iff.mp h20)
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact block_20_39 n h20 (Nat.lt_succ_iff.mp h40)
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact block_40_59 n h40 (Nat.lt_succ_iff.mp h60)
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact block_60_79 n h60 (Nat.lt_succ_iff.mp h80)
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact block_80_99 n h80 (Nat.lt_succ_iff.mp h100)
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact block_100_119 n h100 (Nat.lt_succ_iff.mp h120)
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact block_120_139 n h120 (Nat.lt_succ_iff.mp h140)
  rcases Nat.lt_or_ge n 160 with h160 | h160
  · exact block_140_159 n h140 (Nat.lt_succ_iff.mp h160)
  rcases Nat.lt_or_ge n 180 with h180 | h180
  · exact block_160_179 n h160 (Nat.lt_succ_iff.mp h180)
  rcases Nat.lt_or_ge n 200 with h200 | h200
  · exact block_180_199 n h180 (Nat.lt_succ_iff.mp h200)
  · exact block_200_200 n h200 hN

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → ∃ a b : ℕ, a + b = n ∧
    (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ∃ a b : ℕ, a + b = n ∧
    (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

theorem H1_holds : H1 := by
  intro n hn
  exact band n hn

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1.H1 := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a343974_R1_H2_R1_H1_R1
