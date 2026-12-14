import OMAReductions.R_oeis_a099019_R1
import Mathlib

/-
  Every k ≡ 0 (mod 4) with 4 ≤ k ≤ 153 is a sum of two primes.
  The leftover is every such k > 153.
-/

namespace OMA.R_oeis_a099019_R1_H1_R1

private theorem exists_4 (hm : 4 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 4 ∨ p - q = 4) :=
  ⟨2, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_5 (hm : 5 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 5 ∨ p - q = 5) :=
  absurd hm (by norm_num)
private theorem exists_6 (hm : 6 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 6 ∨ p - q = 6) :=
  absurd hm (by norm_num)
private theorem exists_7 (hm : 7 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 7 ∨ p - q = 7) :=
  absurd hm (by norm_num)
private theorem exists_8 (hm : 8 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 8 ∨ p - q = 8) :=
  ⟨3, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_9 (hm : 9 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 9 ∨ p - q = 9) :=
  absurd hm (by norm_num)
private theorem exists_10 (hm : 10 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 10 ∨ p - q = 10) :=
  absurd hm (by norm_num)
private theorem exists_11 (hm : 11 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 11 ∨ p - q = 11) :=
  absurd hm (by norm_num)
private theorem exists_12 (hm : 12 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 12 ∨ p - q = 12) :=
  ⟨5, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_13 (hm : 13 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 13 ∨ p - q = 13) :=
  absurd hm (by norm_num)
private theorem exists_14 (hm : 14 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 14 ∨ p - q = 14) :=
  absurd hm (by norm_num)
private theorem exists_15 (hm : 15 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 15 ∨ p - q = 15) :=
  absurd hm (by norm_num)
private theorem exists_16 (hm : 16 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 16 ∨ p - q = 16) :=
  ⟨3, 13, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_17 (hm : 17 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 17 ∨ p - q = 17) :=
  absurd hm (by norm_num)
private theorem exists_18 (hm : 18 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 18 ∨ p - q = 18) :=
  absurd hm (by norm_num)
private theorem exists_19 (hm : 19 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 19 ∨ p - q = 19) :=
  absurd hm (by norm_num)
private theorem exists_20 (hm : 20 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 20 ∨ p - q = 20) :=
  ⟨3, 17, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_21 (hm : 21 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 21 ∨ p - q = 21) :=
  absurd hm (by norm_num)
private theorem exists_22 (hm : 22 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 22 ∨ p - q = 22) :=
  absurd hm (by norm_num)
private theorem exists_23 (hm : 23 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 23 ∨ p - q = 23) :=
  absurd hm (by norm_num)
private theorem exists_24 (hm : 24 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 24 ∨ p - q = 24) :=
  ⟨5, 19, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_25 (hm : 25 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 25 ∨ p - q = 25) :=
  absurd hm (by norm_num)
private theorem exists_26 (hm : 26 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 26 ∨ p - q = 26) :=
  absurd hm (by norm_num)
private theorem exists_27 (hm : 27 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 27 ∨ p - q = 27) :=
  absurd hm (by norm_num)
private theorem exists_28 (hm : 28 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 28 ∨ p - q = 28) :=
  ⟨5, 23, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_29 (hm : 29 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 29 ∨ p - q = 29) :=
  absurd hm (by norm_num)
private theorem exists_30 (hm : 30 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 30 ∨ p - q = 30) :=
  absurd hm (by norm_num)
private theorem exists_31 (hm : 31 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 31 ∨ p - q = 31) :=
  absurd hm (by norm_num)
private theorem exists_32 (hm : 32 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 32 ∨ p - q = 32) :=
  ⟨3, 29, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_33 (hm : 33 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 33 ∨ p - q = 33) :=
  absurd hm (by norm_num)
private theorem exists_34 (hm : 34 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 34 ∨ p - q = 34) :=
  absurd hm (by norm_num)
private theorem exists_35 (hm : 35 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 35 ∨ p - q = 35) :=
  absurd hm (by norm_num)
private theorem exists_36 (hm : 36 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 36 ∨ p - q = 36) :=
  ⟨5, 31, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_37 (hm : 37 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 37 ∨ p - q = 37) :=
  absurd hm (by norm_num)
private theorem exists_38 (hm : 38 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 38 ∨ p - q = 38) :=
  absurd hm (by norm_num)
private theorem exists_39 (hm : 39 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 39 ∨ p - q = 39) :=
  absurd hm (by norm_num)
private theorem exists_40 (hm : 40 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 40 ∨ p - q = 40) :=
  ⟨3, 37, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_41 (hm : 41 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 41 ∨ p - q = 41) :=
  absurd hm (by norm_num)
private theorem exists_42 (hm : 42 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 42 ∨ p - q = 42) :=
  absurd hm (by norm_num)
private theorem exists_43 (hm : 43 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 43 ∨ p - q = 43) :=
  absurd hm (by norm_num)
private theorem exists_44 (hm : 44 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 44 ∨ p - q = 44) :=
  ⟨3, 41, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_45 (hm : 45 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 45 ∨ p - q = 45) :=
  absurd hm (by norm_num)
private theorem exists_46 (hm : 46 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 46 ∨ p - q = 46) :=
  absurd hm (by norm_num)
private theorem exists_47 (hm : 47 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 47 ∨ p - q = 47) :=
  absurd hm (by norm_num)
private theorem exists_48 (hm : 48 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 48 ∨ p - q = 48) :=
  ⟨5, 43, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_49 (hm : 49 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 49 ∨ p - q = 49) :=
  absurd hm (by norm_num)
private theorem exists_50 (hm : 50 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 50 ∨ p - q = 50) :=
  absurd hm (by norm_num)
private theorem exists_51 (hm : 51 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 51 ∨ p - q = 51) :=
  absurd hm (by norm_num)
private theorem exists_52 (hm : 52 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 52 ∨ p - q = 52) :=
  ⟨5, 47, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_53 (hm : 53 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 53 ∨ p - q = 53) :=
  absurd hm (by norm_num)
private theorem exists_54 (hm : 54 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 54 ∨ p - q = 54) :=
  absurd hm (by norm_num)
private theorem exists_55 (hm : 55 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 55 ∨ p - q = 55) :=
  absurd hm (by norm_num)
private theorem exists_56 (hm : 56 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 56 ∨ p - q = 56) :=
  ⟨3, 53, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_57 (hm : 57 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 57 ∨ p - q = 57) :=
  absurd hm (by norm_num)
private theorem exists_58 (hm : 58 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 58 ∨ p - q = 58) :=
  absurd hm (by norm_num)
private theorem exists_59 (hm : 59 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 59 ∨ p - q = 59) :=
  absurd hm (by norm_num)
private theorem exists_60 (hm : 60 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 60 ∨ p - q = 60) :=
  ⟨7, 53, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_61 (hm : 61 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 61 ∨ p - q = 61) :=
  absurd hm (by norm_num)
private theorem exists_62 (hm : 62 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 62 ∨ p - q = 62) :=
  absurd hm (by norm_num)
private theorem exists_63 (hm : 63 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 63 ∨ p - q = 63) :=
  absurd hm (by norm_num)
private theorem exists_64 (hm : 64 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 64 ∨ p - q = 64) :=
  ⟨3, 61, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_65 (hm : 65 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 65 ∨ p - q = 65) :=
  absurd hm (by norm_num)
private theorem exists_66 (hm : 66 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 66 ∨ p - q = 66) :=
  absurd hm (by norm_num)
private theorem exists_67 (hm : 67 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 67 ∨ p - q = 67) :=
  absurd hm (by norm_num)
private theorem exists_68 (hm : 68 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 68 ∨ p - q = 68) :=
  ⟨7, 61, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_69 (hm : 69 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 69 ∨ p - q = 69) :=
  absurd hm (by norm_num)
private theorem exists_70 (hm : 70 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 70 ∨ p - q = 70) :=
  absurd hm (by norm_num)
private theorem exists_71 (hm : 71 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 71 ∨ p - q = 71) :=
  absurd hm (by norm_num)
private theorem exists_72 (hm : 72 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 72 ∨ p - q = 72) :=
  ⟨5, 67, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_73 (hm : 73 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 73 ∨ p - q = 73) :=
  absurd hm (by norm_num)
private theorem exists_74 (hm : 74 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 74 ∨ p - q = 74) :=
  absurd hm (by norm_num)
private theorem exists_75 (hm : 75 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 75 ∨ p - q = 75) :=
  absurd hm (by norm_num)
private theorem exists_76 (hm : 76 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 76 ∨ p - q = 76) :=
  ⟨3, 73, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_77 (hm : 77 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 77 ∨ p - q = 77) :=
  absurd hm (by norm_num)
private theorem exists_78 (hm : 78 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 78 ∨ p - q = 78) :=
  absurd hm (by norm_num)
private theorem exists_79 (hm : 79 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 79 ∨ p - q = 79) :=
  absurd hm (by norm_num)
private theorem exists_80 (hm : 80 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 80 ∨ p - q = 80) :=
  ⟨7, 73, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_81 (hm : 81 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 81 ∨ p - q = 81) :=
  absurd hm (by norm_num)
private theorem exists_82 (hm : 82 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 82 ∨ p - q = 82) :=
  absurd hm (by norm_num)
private theorem exists_83 (hm : 83 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 83 ∨ p - q = 83) :=
  absurd hm (by norm_num)
private theorem exists_84 (hm : 84 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 84 ∨ p - q = 84) :=
  ⟨5, 79, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_85 (hm : 85 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 85 ∨ p - q = 85) :=
  absurd hm (by norm_num)
private theorem exists_86 (hm : 86 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 86 ∨ p - q = 86) :=
  absurd hm (by norm_num)
private theorem exists_87 (hm : 87 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 87 ∨ p - q = 87) :=
  absurd hm (by norm_num)
private theorem exists_88 (hm : 88 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 88 ∨ p - q = 88) :=
  ⟨5, 83, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_89 (hm : 89 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 89 ∨ p - q = 89) :=
  absurd hm (by norm_num)
private theorem exists_90 (hm : 90 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 90 ∨ p - q = 90) :=
  absurd hm (by norm_num)
private theorem exists_91 (hm : 91 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 91 ∨ p - q = 91) :=
  absurd hm (by norm_num)
private theorem exists_92 (hm : 92 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 92 ∨ p - q = 92) :=
  ⟨3, 89, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_93 (hm : 93 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 93 ∨ p - q = 93) :=
  absurd hm (by norm_num)
private theorem exists_94 (hm : 94 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 94 ∨ p - q = 94) :=
  absurd hm (by norm_num)
private theorem exists_95 (hm : 95 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 95 ∨ p - q = 95) :=
  absurd hm (by norm_num)
private theorem exists_96 (hm : 96 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 96 ∨ p - q = 96) :=
  ⟨7, 89, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_97 (hm : 97 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 97 ∨ p - q = 97) :=
  absurd hm (by norm_num)
private theorem exists_98 (hm : 98 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 98 ∨ p - q = 98) :=
  absurd hm (by norm_num)
private theorem exists_99 (hm : 99 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 99 ∨ p - q = 99) :=
  absurd hm (by norm_num)
private theorem exists_100 (hm : 100 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 100 ∨ p - q = 100) :=
  ⟨3, 97, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_101 (hm : 101 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 101 ∨ p - q = 101) :=
  absurd hm (by norm_num)
private theorem exists_102 (hm : 102 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 102 ∨ p - q = 102) :=
  absurd hm (by norm_num)
private theorem exists_103 (hm : 103 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 103 ∨ p - q = 103) :=
  absurd hm (by norm_num)
private theorem exists_104 (hm : 104 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 104 ∨ p - q = 104) :=
  ⟨3, 101, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_105 (hm : 105 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 105 ∨ p - q = 105) :=
  absurd hm (by norm_num)
private theorem exists_106 (hm : 106 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 106 ∨ p - q = 106) :=
  absurd hm (by norm_num)
private theorem exists_107 (hm : 107 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 107 ∨ p - q = 107) :=
  absurd hm (by norm_num)
private theorem exists_108 (hm : 108 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 108 ∨ p - q = 108) :=
  ⟨5, 103, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_109 (hm : 109 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 109 ∨ p - q = 109) :=
  absurd hm (by norm_num)
private theorem exists_110 (hm : 110 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 110 ∨ p - q = 110) :=
  absurd hm (by norm_num)
private theorem exists_111 (hm : 111 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 111 ∨ p - q = 111) :=
  absurd hm (by norm_num)
private theorem exists_112 (hm : 112 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 112 ∨ p - q = 112) :=
  ⟨3, 109, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_113 (hm : 113 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 113 ∨ p - q = 113) :=
  absurd hm (by norm_num)
private theorem exists_114 (hm : 114 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 114 ∨ p - q = 114) :=
  absurd hm (by norm_num)
private theorem exists_115 (hm : 115 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 115 ∨ p - q = 115) :=
  absurd hm (by norm_num)
private theorem exists_116 (hm : 116 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 116 ∨ p - q = 116) :=
  ⟨3, 113, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_117 (hm : 117 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 117 ∨ p - q = 117) :=
  absurd hm (by norm_num)
private theorem exists_118 (hm : 118 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 118 ∨ p - q = 118) :=
  absurd hm (by norm_num)
private theorem exists_119 (hm : 119 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 119 ∨ p - q = 119) :=
  absurd hm (by norm_num)
private theorem exists_120 (hm : 120 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 120 ∨ p - q = 120) :=
  ⟨7, 113, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_121 (hm : 121 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 121 ∨ p - q = 121) :=
  absurd hm (by norm_num)
private theorem exists_122 (hm : 122 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 122 ∨ p - q = 122) :=
  absurd hm (by norm_num)
private theorem exists_123 (hm : 123 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 123 ∨ p - q = 123) :=
  absurd hm (by norm_num)
private theorem exists_124 (hm : 124 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 124 ∨ p - q = 124) :=
  ⟨11, 113, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_125 (hm : 125 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 125 ∨ p - q = 125) :=
  absurd hm (by norm_num)
private theorem exists_126 (hm : 126 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 126 ∨ p - q = 126) :=
  absurd hm (by norm_num)
private theorem exists_127 (hm : 127 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 127 ∨ p - q = 127) :=
  absurd hm (by norm_num)
private theorem exists_128 (hm : 128 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 128 ∨ p - q = 128) :=
  ⟨19, 109, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_129 (hm : 129 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 129 ∨ p - q = 129) :=
  absurd hm (by norm_num)
private theorem exists_130 (hm : 130 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 130 ∨ p - q = 130) :=
  absurd hm (by norm_num)
private theorem exists_131 (hm : 131 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 131 ∨ p - q = 131) :=
  absurd hm (by norm_num)
private theorem exists_132 (hm : 132 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 132 ∨ p - q = 132) :=
  ⟨5, 127, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_133 (hm : 133 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 133 ∨ p - q = 133) :=
  absurd hm (by norm_num)
private theorem exists_134 (hm : 134 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 134 ∨ p - q = 134) :=
  absurd hm (by norm_num)
private theorem exists_135 (hm : 135 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 135 ∨ p - q = 135) :=
  absurd hm (by norm_num)
private theorem exists_136 (hm : 136 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 136 ∨ p - q = 136) :=
  ⟨5, 131, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_137 (hm : 137 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 137 ∨ p - q = 137) :=
  absurd hm (by norm_num)
private theorem exists_138 (hm : 138 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 138 ∨ p - q = 138) :=
  absurd hm (by norm_num)
private theorem exists_139 (hm : 139 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 139 ∨ p - q = 139) :=
  absurd hm (by norm_num)
private theorem exists_140 (hm : 140 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 140 ∨ p - q = 140) :=
  ⟨3, 137, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_141 (hm : 141 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 141 ∨ p - q = 141) :=
  absurd hm (by norm_num)
private theorem exists_142 (hm : 142 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 142 ∨ p - q = 142) :=
  absurd hm (by norm_num)
private theorem exists_143 (hm : 143 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 143 ∨ p - q = 143) :=
  absurd hm (by norm_num)
private theorem exists_144 (hm : 144 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 144 ∨ p - q = 144) :=
  ⟨5, 139, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_145 (hm : 145 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 145 ∨ p - q = 145) :=
  absurd hm (by norm_num)
private theorem exists_146 (hm : 146 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 146 ∨ p - q = 146) :=
  absurd hm (by norm_num)
private theorem exists_147 (hm : 147 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 147 ∨ p - q = 147) :=
  absurd hm (by norm_num)
private theorem exists_148 (hm : 148 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 148 ∨ p - q = 148) :=
  ⟨11, 137, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_149 (hm : 149 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 149 ∨ p - q = 149) :=
  absurd hm (by norm_num)
private theorem exists_150 (hm : 150 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 150 ∨ p - q = 150) :=
  absurd hm (by norm_num)
private theorem exists_151 (hm : 151 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 151 ∨ p - q = 151) :=
  absurd hm (by norm_num)
private theorem exists_152 (hm : 152 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 152 ∨ p - q = 152) :=
  ⟨3, 149, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_153 (hm : 153 % 4 = 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = 153 ∨ p - q = 153) :=
  absurd hm (by norm_num)
private theorem exists_block_4_23 (k : ℕ) (hlo : 4 ≤ k) (hhi : k ≤ 23) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_4 hm
  · exact exists_5 hm
  · exact exists_6 hm
  · exact exists_7 hm
  · exact exists_8 hm
  · exact exists_9 hm
  · exact exists_10 hm
  · exact exists_11 hm
  · exact exists_12 hm
  · exact exists_13 hm
  · exact exists_14 hm
  · exact exists_15 hm
  · exact exists_16 hm
  · exact exists_17 hm
  · exact exists_18 hm
  · exact exists_19 hm
  · exact exists_20 hm
  · exact exists_21 hm
  · exact exists_22 hm
  · exact exists_23 hm
private theorem exists_block_24_43 (k : ℕ) (hlo : 24 ≤ k) (hhi : k ≤ 43) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_24 hm
  · exact exists_25 hm
  · exact exists_26 hm
  · exact exists_27 hm
  · exact exists_28 hm
  · exact exists_29 hm
  · exact exists_30 hm
  · exact exists_31 hm
  · exact exists_32 hm
  · exact exists_33 hm
  · exact exists_34 hm
  · exact exists_35 hm
  · exact exists_36 hm
  · exact exists_37 hm
  · exact exists_38 hm
  · exact exists_39 hm
  · exact exists_40 hm
  · exact exists_41 hm
  · exact exists_42 hm
  · exact exists_43 hm
private theorem exists_block_44_63 (k : ℕ) (hlo : 44 ≤ k) (hhi : k ≤ 63) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_44 hm
  · exact exists_45 hm
  · exact exists_46 hm
  · exact exists_47 hm
  · exact exists_48 hm
  · exact exists_49 hm
  · exact exists_50 hm
  · exact exists_51 hm
  · exact exists_52 hm
  · exact exists_53 hm
  · exact exists_54 hm
  · exact exists_55 hm
  · exact exists_56 hm
  · exact exists_57 hm
  · exact exists_58 hm
  · exact exists_59 hm
  · exact exists_60 hm
  · exact exists_61 hm
  · exact exists_62 hm
  · exact exists_63 hm
private theorem exists_block_64_83 (k : ℕ) (hlo : 64 ≤ k) (hhi : k ≤ 83) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_64 hm
  · exact exists_65 hm
  · exact exists_66 hm
  · exact exists_67 hm
  · exact exists_68 hm
  · exact exists_69 hm
  · exact exists_70 hm
  · exact exists_71 hm
  · exact exists_72 hm
  · exact exists_73 hm
  · exact exists_74 hm
  · exact exists_75 hm
  · exact exists_76 hm
  · exact exists_77 hm
  · exact exists_78 hm
  · exact exists_79 hm
  · exact exists_80 hm
  · exact exists_81 hm
  · exact exists_82 hm
  · exact exists_83 hm
private theorem exists_block_84_103 (k : ℕ) (hlo : 84 ≤ k) (hhi : k ≤ 103) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_84 hm
  · exact exists_85 hm
  · exact exists_86 hm
  · exact exists_87 hm
  · exact exists_88 hm
  · exact exists_89 hm
  · exact exists_90 hm
  · exact exists_91 hm
  · exact exists_92 hm
  · exact exists_93 hm
  · exact exists_94 hm
  · exact exists_95 hm
  · exact exists_96 hm
  · exact exists_97 hm
  · exact exists_98 hm
  · exact exists_99 hm
  · exact exists_100 hm
  · exact exists_101 hm
  · exact exists_102 hm
  · exact exists_103 hm
private theorem exists_block_104_123 (k : ℕ) (hlo : 104 ≤ k) (hhi : k ≤ 123) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_104 hm
  · exact exists_105 hm
  · exact exists_106 hm
  · exact exists_107 hm
  · exact exists_108 hm
  · exact exists_109 hm
  · exact exists_110 hm
  · exact exists_111 hm
  · exact exists_112 hm
  · exact exists_113 hm
  · exact exists_114 hm
  · exact exists_115 hm
  · exact exists_116 hm
  · exact exists_117 hm
  · exact exists_118 hm
  · exact exists_119 hm
  · exact exists_120 hm
  · exact exists_121 hm
  · exact exists_122 hm
  · exact exists_123 hm
private theorem exists_block_124_143 (k : ℕ) (hlo : 124 ≤ k) (hhi : k ≤ 143) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_124 hm
  · exact exists_125 hm
  · exact exists_126 hm
  · exact exists_127 hm
  · exact exists_128 hm
  · exact exists_129 hm
  · exact exists_130 hm
  · exact exists_131 hm
  · exact exists_132 hm
  · exact exists_133 hm
  · exact exists_134 hm
  · exact exists_135 hm
  · exact exists_136 hm
  · exact exists_137 hm
  · exact exists_138 hm
  · exact exists_139 hm
  · exact exists_140 hm
  · exact exists_141 hm
  · exact exists_142 hm
  · exact exists_143 hm
private theorem exists_block_144_153 (k : ℕ) (hlo : 144 ≤ k) (hhi : k ≤ 153) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  interval_cases k
  · exact exists_144 hm
  · exact exists_145 hm
  · exact exists_146 hm
  · exact exists_147 hm
  · exact exists_148 hm
  · exact exists_149 hm
  · exact exists_150 hm
  · exact exists_151 hm
  · exact exists_152 hm
  · exact exists_153 hm

private theorem exists_of_range (k : ℕ) (hn : 3 < k) (hN : k ≤ 153) (hm : k % 4 = 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
  rcases Nat.lt_or_ge k 24 with h24 | h24
  · exact exists_block_4_23 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h24) hm
  rcases Nat.lt_or_ge k 44 with h44 | h44
  · exact exists_block_24_43 k h24 (Nat.lt_succ_iff.mp h44) hm
  rcases Nat.lt_or_ge k 64 with h64 | h64
  · exact exists_block_44_63 k h44 (Nat.lt_succ_iff.mp h64) hm
  rcases Nat.lt_or_ge k 84 with h84 | h84
  · exact exists_block_64_83 k h64 (Nat.lt_succ_iff.mp h84) hm
  rcases Nat.lt_or_ge k 104 with h104 | h104
  · exact exists_block_84_103 k h84 (Nat.lt_succ_iff.mp h104) hm
  rcases Nat.lt_or_ge k 124 with h124 | h124
  · exact exists_block_104_123 k h104 (Nat.lt_succ_iff.mp h124) hm
  rcases Nat.lt_or_ge k 144 with h144 | h144
  · exact exists_block_124_143 k h124 (Nat.lt_succ_iff.mp h144) hm
  exact exists_block_144_153 k h144 hN hm

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 153 → k % 4 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k)

def H2 : Prop :=
  ∀ k : ℕ, 153 < k → k % 4 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k)

theorem H1_holds : H1 := by
  intro k hn hN hm
  exact exists_of_range k hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a099019_R1.H1 := by
  intro h1 h2 k hk hm
  rcases Nat.lt_or_ge 153 k with h | h
  · exact h2 k h hm
  · exact h1 k hk h hm

end OMA.R_oeis_a099019_R1_H1_R1
