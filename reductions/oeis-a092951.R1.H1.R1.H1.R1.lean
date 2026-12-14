import OMAReductions.R_oeis_a092951_R1_H1_R1
import Mathlib

/-
  Every even n with 30 < n ≤ 180 and 2n + 1 composite has an odd k ≤ n with 2n + k^2 prime.
  The leftover is every such n > 180.
-/

namespace OMA.R_oeis_a092951_R1_H1_R1_H1_R1

private theorem exists_31 (he : 31 % 2 = 0) (hc : ¬ Nat.Prime (2 * 31 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 31 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 31 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_32 (he : 32 % 2 = 0) (hc : ¬ Nat.Prime (2 * 32 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 32 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 32 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 (he : 33 % 2 = 0) (hc : ¬ Nat.Prime (2 * 33 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 33 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 33 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_34 (he : 34 % 2 = 0) (hc : ¬ Nat.Prime (2 * 34 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 34 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 34 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 (he : 35 % 2 = 0) (hc : ¬ Nat.Prime (2 * 35 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 35 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 35 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_36 (he : 36 % 2 = 0) (hc : ¬ Nat.Prime (2 * 36 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 36 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 36 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_37 (he : 37 % 2 = 0) (hc : ¬ Nat.Prime (2 * 37 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 37 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 37 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_38 (he : 38 % 2 = 0) (hc : ¬ Nat.Prime (2 * 38 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 38 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 38 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 (he : 39 % 2 = 0) (hc : ¬ Nat.Prime (2 * 39 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 39 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 39 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_40 (he : 40 % 2 = 0) (hc : ¬ Nat.Prime (2 * 40 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 40 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 40 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 (he : 41 % 2 = 0) (hc : ¬ Nat.Prime (2 * 41 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 41 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 41 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_42 (he : 42 % 2 = 0) (hc : ¬ Nat.Prime (2 * 42 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 42 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 42 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 (he : 43 % 2 = 0) (hc : ¬ Nat.Prime (2 * 43 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 43 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 43 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_44 (he : 44 % 2 = 0) (hc : ¬ Nat.Prime (2 * 44 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 44 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 44 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_45 (he : 45 % 2 = 0) (hc : ¬ Nat.Prime (2 * 45 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 45 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 45 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_46 (he : 46 % 2 = 0) (hc : ¬ Nat.Prime (2 * 46 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 46 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 46 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 (he : 47 % 2 = 0) (hc : ¬ Nat.Prime (2 * 47 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 47 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 47 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_48 (he : 48 % 2 = 0) (hc : ¬ Nat.Prime (2 * 48 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 48 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 48 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_49 (he : 49 % 2 = 0) (hc : ¬ Nat.Prime (2 * 49 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 49 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 49 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_50 (he : 50 % 2 = 0) (hc : ¬ Nat.Prime (2 * 50 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 50 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 50 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_51 (he : 51 % 2 = 0) (hc : ¬ Nat.Prime (2 * 51 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 51 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 51 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_52 (he : 52 % 2 = 0) (hc : ¬ Nat.Prime (2 * 52 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 52 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 52 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 (he : 53 % 2 = 0) (hc : ¬ Nat.Prime (2 * 53 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 53 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 53 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_54 (he : 54 % 2 = 0) (hc : ¬ Nat.Prime (2 * 54 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 54 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 54 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_55 (he : 55 % 2 = 0) (hc : ¬ Nat.Prime (2 * 55 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 55 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 55 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_56 (he : 56 % 2 = 0) (hc : ¬ Nat.Prime (2 * 56 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 56 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 56 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_57 (he : 57 % 2 = 0) (hc : ¬ Nat.Prime (2 * 57 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 57 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 57 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_58 (he : 58 % 2 = 0) (hc : ¬ Nat.Prime (2 * 58 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 58 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 58 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 (he : 59 % 2 = 0) (hc : ¬ Nat.Prime (2 * 59 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 59 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 59 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_60 (he : 60 % 2 = 0) (hc : ¬ Nat.Prime (2 * 60 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 60 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 60 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 (he : 61 % 2 = 0) (hc : ¬ Nat.Prime (2 * 61 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 61 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 61 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_62 (he : 62 % 2 = 0) (hc : ¬ Nat.Prime (2 * 62 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 62 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 62 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (he : 63 % 2 = 0) (hc : ¬ Nat.Prime (2 * 63 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 63 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 63 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_64 (he : 64 % 2 = 0) (hc : ¬ Nat.Prime (2 * 64 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 64 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 64 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 (he : 65 % 2 = 0) (hc : ¬ Nat.Prime (2 * 65 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 65 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 65 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_66 (he : 66 % 2 = 0) (hc : ¬ Nat.Prime (2 * 66 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 66 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 66 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 (he : 67 % 2 = 0) (hc : ¬ Nat.Prime (2 * 67 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 67 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 67 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_68 (he : 68 % 2 = 0) (hc : ¬ Nat.Prime (2 * 68 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 68 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 68 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_69 (he : 69 % 2 = 0) (hc : ¬ Nat.Prime (2 * 69 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 69 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 69 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_70 (he : 70 % 2 = 0) (hc : ¬ Nat.Prime (2 * 70 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 70 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 70 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 (he : 71 % 2 = 0) (hc : ¬ Nat.Prime (2 * 71 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 71 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 71 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_72 (he : 72 % 2 = 0) (hc : ¬ Nat.Prime (2 * 72 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 72 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 72 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 (he : 73 % 2 = 0) (hc : ¬ Nat.Prime (2 * 73 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 73 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 73 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_74 (he : 74 % 2 = 0) (hc : ¬ Nat.Prime (2 * 74 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 74 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 74 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_75 (he : 75 % 2 = 0) (hc : ¬ Nat.Prime (2 * 75 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 75 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 75 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_76 (he : 76 % 2 = 0) (hc : ¬ Nat.Prime (2 * 76 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 76 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 76 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 (he : 77 % 2 = 0) (hc : ¬ Nat.Prime (2 * 77 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 77 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 77 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_78 (he : 78 % 2 = 0) (hc : ¬ Nat.Prime (2 * 78 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 78 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 78 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_79 (he : 79 % 2 = 0) (hc : ¬ Nat.Prime (2 * 79 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 79 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 79 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_80 (he : 80 % 2 = 0) (hc : ¬ Nat.Prime (2 * 80 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 80 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 80 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 (he : 81 % 2 = 0) (hc : ¬ Nat.Prime (2 * 81 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 81 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 81 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_82 (he : 82 % 2 = 0) (hc : ¬ Nat.Prime (2 * 82 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 82 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 82 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 (he : 83 % 2 = 0) (hc : ¬ Nat.Prime (2 * 83 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 83 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 83 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_84 (he : 84 % 2 = 0) (hc : ¬ Nat.Prime (2 * 84 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 84 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 84 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 (he : 85 % 2 = 0) (hc : ¬ Nat.Prime (2 * 85 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 85 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 85 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_86 (he : 86 % 2 = 0) (hc : ¬ Nat.Prime (2 * 86 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 86 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 86 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_87 (he : 87 % 2 = 0) (hc : ¬ Nat.Prime (2 * 87 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 87 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 87 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_88 (he : 88 % 2 = 0) (hc : ¬ Nat.Prime (2 * 88 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 88 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 88 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 (he : 89 % 2 = 0) (hc : ¬ Nat.Prime (2 * 89 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 89 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 89 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_90 (he : 90 % 2 = 0) (hc : ¬ Nat.Prime (2 * 90 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 90 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 90 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_91 (he : 91 % 2 = 0) (hc : ¬ Nat.Prime (2 * 91 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 91 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 91 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_92 (he : 92 % 2 = 0) (hc : ¬ Nat.Prime (2 * 92 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 92 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 92 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 (he : 93 % 2 = 0) (hc : ¬ Nat.Prime (2 * 93 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 93 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 93 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_94 (he : 94 % 2 = 0) (hc : ¬ Nat.Prime (2 * 94 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 94 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 94 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 (he : 95 % 2 = 0) (hc : ¬ Nat.Prime (2 * 95 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 95 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 95 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_96 (he : 96 % 2 = 0) (hc : ¬ Nat.Prime (2 * 96 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 96 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 96 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_97 (he : 97 % 2 = 0) (hc : ¬ Nat.Prime (2 * 97 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 97 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 97 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_98 (he : 98 % 2 = 0) (hc : ¬ Nat.Prime (2 * 98 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 98 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 98 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_99 (he : 99 % 2 = 0) (hc : ¬ Nat.Prime (2 * 99 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 99 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 99 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_100 (he : 100 % 2 = 0) (hc : ¬ Nat.Prime (2 * 100 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 100 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 100 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 (he : 101 % 2 = 0) (hc : ¬ Nat.Prime (2 * 101 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 101 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 101 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_102 (he : 102 % 2 = 0) (hc : ¬ Nat.Prime (2 * 102 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 102 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 102 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 (he : 103 % 2 = 0) (hc : ¬ Nat.Prime (2 * 103 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 103 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 103 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_104 (he : 104 % 2 = 0) (hc : ¬ Nat.Prime (2 * 104 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 104 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 104 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 (he : 105 % 2 = 0) (hc : ¬ Nat.Prime (2 * 105 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 105 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 105 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_106 (he : 106 % 2 = 0) (hc : ¬ Nat.Prime (2 * 106 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 106 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 106 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 (he : 107 % 2 = 0) (hc : ¬ Nat.Prime (2 * 107 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 107 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 107 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_108 (he : 108 % 2 = 0) (hc : ¬ Nat.Prime (2 * 108 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 108 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 108 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 (he : 109 % 2 = 0) (hc : ¬ Nat.Prime (2 * 109 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 109 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 109 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_110 (he : 110 % 2 = 0) (hc : ¬ Nat.Prime (2 * 110 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 110 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 110 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 (he : 111 % 2 = 0) (hc : ¬ Nat.Prime (2 * 111 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 111 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 111 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_112 (he : 112 % 2 = 0) (hc : ¬ Nat.Prime (2 * 112 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 112 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 112 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 (he : 113 % 2 = 0) (hc : ¬ Nat.Prime (2 * 113 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 113 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 113 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_114 (he : 114 % 2 = 0) (hc : ¬ Nat.Prime (2 * 114 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 114 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 114 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_115 (he : 115 % 2 = 0) (hc : ¬ Nat.Prime (2 * 115 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 115 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 115 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_116 (he : 116 % 2 = 0) (hc : ¬ Nat.Prime (2 * 116 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 116 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 116 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_117 (he : 117 % 2 = 0) (hc : ¬ Nat.Prime (2 * 117 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 117 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 117 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_118 (he : 118 % 2 = 0) (hc : ¬ Nat.Prime (2 * 118 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 118 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 118 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 (he : 119 % 2 = 0) (hc : ¬ Nat.Prime (2 * 119 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 119 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 119 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_120 (he : 120 % 2 = 0) (hc : ¬ Nat.Prime (2 * 120 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 120 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 120 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_121 (he : 121 % 2 = 0) (hc : ¬ Nat.Prime (2 * 121 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 121 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 121 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_122 (he : 122 % 2 = 0) (hc : ¬ Nat.Prime (2 * 122 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 122 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 122 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 (he : 123 % 2 = 0) (hc : ¬ Nat.Prime (2 * 123 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 123 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 123 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_124 (he : 124 % 2 = 0) (hc : ¬ Nat.Prime (2 * 124 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 124 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 124 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 (he : 125 % 2 = 0) (hc : ¬ Nat.Prime (2 * 125 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 125 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 125 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_126 (he : 126 % 2 = 0) (hc : ¬ Nat.Prime (2 * 126 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 126 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 126 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 (he : 127 % 2 = 0) (hc : ¬ Nat.Prime (2 * 127 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 127 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 127 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_128 (he : 128 % 2 = 0) (hc : ¬ Nat.Prime (2 * 128 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 128 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 128 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_129 (he : 129 % 2 = 0) (hc : ¬ Nat.Prime (2 * 129 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 129 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 129 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_130 (he : 130 % 2 = 0) (hc : ¬ Nat.Prime (2 * 130 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 130 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 130 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 (he : 131 % 2 = 0) (hc : ¬ Nat.Prime (2 * 131 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 131 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 131 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_132 (he : 132 % 2 = 0) (hc : ¬ Nat.Prime (2 * 132 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 132 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 132 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 (he : 133 % 2 = 0) (hc : ¬ Nat.Prime (2 * 133 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 133 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 133 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_134 (he : 134 % 2 = 0) (hc : ¬ Nat.Prime (2 * 134 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 134 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 134 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_135 (he : 135 % 2 = 0) (hc : ¬ Nat.Prime (2 * 135 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 135 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 135 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_136 (he : 136 % 2 = 0) (hc : ¬ Nat.Prime (2 * 136 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 136 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 136 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 (he : 137 % 2 = 0) (hc : ¬ Nat.Prime (2 * 137 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 137 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 137 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_138 (he : 138 % 2 = 0) (hc : ¬ Nat.Prime (2 * 138 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 138 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 138 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_139 (he : 139 % 2 = 0) (hc : ¬ Nat.Prime (2 * 139 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 139 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 139 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_140 (he : 140 % 2 = 0) (hc : ¬ Nat.Prime (2 * 140 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 140 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 140 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_141 (he : 141 % 2 = 0) (hc : ¬ Nat.Prime (2 * 141 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 141 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 141 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_142 (he : 142 % 2 = 0) (hc : ¬ Nat.Prime (2 * 142 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 142 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 142 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (he : 143 % 2 = 0) (hc : ¬ Nat.Prime (2 * 143 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 143 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 143 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_144 (he : 144 % 2 = 0) (hc : ¬ Nat.Prime (2 * 144 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 144 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 144 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 (he : 145 % 2 = 0) (hc : ¬ Nat.Prime (2 * 145 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 145 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 145 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_146 (he : 146 % 2 = 0) (hc : ¬ Nat.Prime (2 * 146 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 146 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 146 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_147 (he : 147 % 2 = 0) (hc : ¬ Nat.Prime (2 * 147 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 147 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 147 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_148 (he : 148 % 2 = 0) (hc : ¬ Nat.Prime (2 * 148 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 148 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 148 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 (he : 149 % 2 = 0) (hc : ¬ Nat.Prime (2 * 149 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 149 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 149 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_150 (he : 150 % 2 = 0) (hc : ¬ Nat.Prime (2 * 150 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 150 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 150 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 (he : 151 % 2 = 0) (hc : ¬ Nat.Prime (2 * 151 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 151 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 151 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_152 (he : 152 % 2 = 0) (hc : ¬ Nat.Prime (2 * 152 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 152 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 152 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 (he : 153 % 2 = 0) (hc : ¬ Nat.Prime (2 * 153 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 153 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 153 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_154 (he : 154 % 2 = 0) (hc : ¬ Nat.Prime (2 * 154 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 154 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 154 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 (he : 155 % 2 = 0) (hc : ¬ Nat.Prime (2 * 155 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 155 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 155 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_156 (he : 156 % 2 = 0) (hc : ¬ Nat.Prime (2 * 156 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 156 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 156 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_157 (he : 157 % 2 = 0) (hc : ¬ Nat.Prime (2 * 157 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 157 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 157 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_158 (he : 158 % 2 = 0) (hc : ¬ Nat.Prime (2 * 158 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 158 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 158 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_159 (he : 159 % 2 = 0) (hc : ¬ Nat.Prime (2 * 159 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 159 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 159 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_160 (he : 160 % 2 = 0) (hc : ¬ Nat.Prime (2 * 160 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 160 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 160 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 (he : 161 % 2 = 0) (hc : ¬ Nat.Prime (2 * 161 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 161 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 161 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_162 (he : 162 % 2 = 0) (hc : ¬ Nat.Prime (2 * 162 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 162 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 162 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 (he : 163 % 2 = 0) (hc : ¬ Nat.Prime (2 * 163 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 163 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 163 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_164 (he : 164 % 2 = 0) (hc : ¬ Nat.Prime (2 * 164 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 164 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 164 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 (he : 165 % 2 = 0) (hc : ¬ Nat.Prime (2 * 165 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 165 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 165 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_166 (he : 166 % 2 = 0) (hc : ¬ Nat.Prime (2 * 166 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 166 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 166 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 (he : 167 % 2 = 0) (hc : ¬ Nat.Prime (2 * 167 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 167 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 167 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_168 (he : 168 % 2 = 0) (hc : ¬ Nat.Prime (2 * 168 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 168 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 168 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_169 (he : 169 % 2 = 0) (hc : ¬ Nat.Prime (2 * 169 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 169 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 169 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_170 (he : 170 % 2 = 0) (hc : ¬ Nat.Prime (2 * 170 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 170 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 170 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 (he : 171 % 2 = 0) (hc : ¬ Nat.Prime (2 * 171 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 171 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 171 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_172 (he : 172 % 2 = 0) (hc : ¬ Nat.Prime (2 * 172 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 172 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 172 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 (he : 173 % 2 = 0) (hc : ¬ Nat.Prime (2 * 173 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 173 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 173 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_174 (he : 174 % 2 = 0) (hc : ¬ Nat.Prime (2 * 174 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 174 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 174 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_175 (he : 175 % 2 = 0) (hc : ¬ Nat.Prime (2 * 175 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 175 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 175 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_176 (he : 176 % 2 = 0) (hc : ¬ Nat.Prime (2 * 176 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 176 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 176 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_177 (he : 177 % 2 = 0) (hc : ¬ Nat.Prime (2 * 177 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 177 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 177 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_178 (he : 178 % 2 = 0) (hc : ¬ Nat.Prime (2 * 178 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 178 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 178 + k ^ 2) :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 (he : 179 % 2 = 0) (hc : ¬ Nat.Prime (2 * 179 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 179 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 179 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_180 (he : 180 % 2 = 0) (hc : ¬ Nat.Prime (2 * 180 + 1)) : ∃ k, 1 ≤ k ∧ k ≤ 180 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 180 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_31_50 (n : ℕ) (hlo : 31 ≤ n) (hhi : n ≤ 50) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_31 he hc
  · exact exists_32 he hc
  · exact exists_33 he hc
  · exact exists_34 he hc
  · exact exists_35 he hc
  · exact exists_36 he hc
  · exact exists_37 he hc
  · exact exists_38 he hc
  · exact exists_39 he hc
  · exact exists_40 he hc
  · exact exists_41 he hc
  · exact exists_42 he hc
  · exact exists_43 he hc
  · exact exists_44 he hc
  · exact exists_45 he hc
  · exact exists_46 he hc
  · exact exists_47 he hc
  · exact exists_48 he hc
  · exact exists_49 he hc
  · exact exists_50 he hc
private theorem exists_block_51_70 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 70) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_51 he hc
  · exact exists_52 he hc
  · exact exists_53 he hc
  · exact exists_54 he hc
  · exact exists_55 he hc
  · exact exists_56 he hc
  · exact exists_57 he hc
  · exact exists_58 he hc
  · exact exists_59 he hc
  · exact exists_60 he hc
  · exact exists_61 he hc
  · exact exists_62 he hc
  · exact exists_63 he hc
  · exact exists_64 he hc
  · exact exists_65 he hc
  · exact exists_66 he hc
  · exact exists_67 he hc
  · exact exists_68 he hc
  · exact exists_69 he hc
  · exact exists_70 he hc
private theorem exists_block_71_90 (n : ℕ) (hlo : 71 ≤ n) (hhi : n ≤ 90) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_71 he hc
  · exact exists_72 he hc
  · exact exists_73 he hc
  · exact exists_74 he hc
  · exact exists_75 he hc
  · exact exists_76 he hc
  · exact exists_77 he hc
  · exact exists_78 he hc
  · exact exists_79 he hc
  · exact exists_80 he hc
  · exact exists_81 he hc
  · exact exists_82 he hc
  · exact exists_83 he hc
  · exact exists_84 he hc
  · exact exists_85 he hc
  · exact exists_86 he hc
  · exact exists_87 he hc
  · exact exists_88 he hc
  · exact exists_89 he hc
  · exact exists_90 he hc
private theorem exists_block_91_110 (n : ℕ) (hlo : 91 ≤ n) (hhi : n ≤ 110) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_91 he hc
  · exact exists_92 he hc
  · exact exists_93 he hc
  · exact exists_94 he hc
  · exact exists_95 he hc
  · exact exists_96 he hc
  · exact exists_97 he hc
  · exact exists_98 he hc
  · exact exists_99 he hc
  · exact exists_100 he hc
  · exact exists_101 he hc
  · exact exists_102 he hc
  · exact exists_103 he hc
  · exact exists_104 he hc
  · exact exists_105 he hc
  · exact exists_106 he hc
  · exact exists_107 he hc
  · exact exists_108 he hc
  · exact exists_109 he hc
  · exact exists_110 he hc
private theorem exists_block_111_130 (n : ℕ) (hlo : 111 ≤ n) (hhi : n ≤ 130) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_111 he hc
  · exact exists_112 he hc
  · exact exists_113 he hc
  · exact exists_114 he hc
  · exact exists_115 he hc
  · exact exists_116 he hc
  · exact exists_117 he hc
  · exact exists_118 he hc
  · exact exists_119 he hc
  · exact exists_120 he hc
  · exact exists_121 he hc
  · exact exists_122 he hc
  · exact exists_123 he hc
  · exact exists_124 he hc
  · exact exists_125 he hc
  · exact exists_126 he hc
  · exact exists_127 he hc
  · exact exists_128 he hc
  · exact exists_129 he hc
  · exact exists_130 he hc
private theorem exists_block_131_150 (n : ℕ) (hlo : 131 ≤ n) (hhi : n ≤ 150) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_131 he hc
  · exact exists_132 he hc
  · exact exists_133 he hc
  · exact exists_134 he hc
  · exact exists_135 he hc
  · exact exists_136 he hc
  · exact exists_137 he hc
  · exact exists_138 he hc
  · exact exists_139 he hc
  · exact exists_140 he hc
  · exact exists_141 he hc
  · exact exists_142 he hc
  · exact exists_143 he hc
  · exact exists_144 he hc
  · exact exists_145 he hc
  · exact exists_146 he hc
  · exact exists_147 he hc
  · exact exists_148 he hc
  · exact exists_149 he hc
  · exact exists_150 he hc
private theorem exists_block_151_170 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 170) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_151 he hc
  · exact exists_152 he hc
  · exact exists_153 he hc
  · exact exists_154 he hc
  · exact exists_155 he hc
  · exact exists_156 he hc
  · exact exists_157 he hc
  · exact exists_158 he hc
  · exact exists_159 he hc
  · exact exists_160 he hc
  · exact exists_161 he hc
  · exact exists_162 he hc
  · exact exists_163 he hc
  · exact exists_164 he hc
  · exact exists_165 he hc
  · exact exists_166 he hc
  · exact exists_167 he hc
  · exact exists_168 he hc
  · exact exists_169 he hc
  · exact exists_170 he hc
private theorem exists_block_171_180 (n : ℕ) (hlo : 171 ≤ n) (hhi : n ≤ 180) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_171 he hc
  · exact exists_172 he hc
  · exact exists_173 he hc
  · exact exists_174 he hc
  · exact exists_175 he hc
  · exact exists_176 he hc
  · exact exists_177 he hc
  · exact exists_178 he hc
  · exact exists_179 he hc
  · exact exists_180 he hc

private theorem exists_of_range (n : ℕ) (hn : 30 < n) (hN : n ≤ 180) (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  rcases Nat.lt_or_ge n 51 with h51 | h51
  · exact exists_block_31_50 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h51) he hc
  rcases Nat.lt_or_ge n 71 with h71 | h71
  · exact exists_block_51_70 n h51 (Nat.lt_succ_iff.mp h71) he hc
  rcases Nat.lt_or_ge n 91 with h91 | h91
  · exact exists_block_71_90 n h71 (Nat.lt_succ_iff.mp h91) he hc
  rcases Nat.lt_or_ge n 111 with h111 | h111
  · exact exists_block_91_110 n h91 (Nat.lt_succ_iff.mp h111) he hc
  rcases Nat.lt_or_ge n 131 with h131 | h131
  · exact exists_block_111_130 n h111 (Nat.lt_succ_iff.mp h131) he hc
  rcases Nat.lt_or_ge n 151 with h151 | h151
  · exact exists_block_131_150 n h131 (Nat.lt_succ_iff.mp h151) he hc
  rcases Nat.lt_or_ge n 171 with h171 | h171
  · exact exists_block_151_170 n h151 (Nat.lt_succ_iff.mp h171) he hc
  exact exists_block_171_180 n h171 hN he hc

def H1 : Prop :=
  ∀ n : ℕ, 30 < n → n ≤ 180 → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 180 < n → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN he hc
  exact exists_of_range n hn hN he hc

theorem main : H1 → H2 → OMA.R_oeis_a092951_R1_H1_R1.H1 := by
  intro h1 h2 n hl he hc
  rcases Nat.lt_or_ge 180 n with h | h
  · exact h2 n h he hc
  · exact h1 n hl h he hc

end OMA.R_oeis_a092951_R1_H1_R1_H1_R1
