import OMAReductions.R_oeis_a308621_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1150 is a sum of two triangular numbers and 2^c 5^(3d).
  The leftover is every n > 1150.
-/

namespace OMA.R_oeis_a308621_R1_H2_R1

private theorem exists_1001 : ∃ a b c d : ℕ, 1001 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 44, 0, 0, by norm_num⟩
private theorem exists_1002 : ∃ a b c d : ℕ, 1002 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 43, 0, 0, by norm_num⟩
private theorem exists_1003 : ∃ a b c d : ℕ, 1003 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 43, 1, 0, by norm_num⟩
private theorem exists_1004 : ∃ a b c d : ℕ, 1004 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 37, 0, 0, by norm_num⟩
private theorem exists_1005 : ∃ a b c d : ℕ, 1005 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 37, 1, 0, by norm_num⟩
private theorem exists_1006 : ∃ a b c d : ℕ, 1006 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 44, 0, 0, by norm_num⟩
private theorem exists_1007 : ∃ a b c d : ℕ, 1007 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 41, 0, 1, by norm_num⟩
private theorem exists_1008 : ∃ a b c d : ℕ, 1008 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 35, 0, 1, by norm_num⟩
private theorem exists_1009 : ∃ a b c d : ℕ, 1009 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 42, 0, 0, by norm_num⟩
private theorem exists_1010 : ∃ a b c d : ℕ, 1010 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 39, 0, 1, by norm_num⟩
private theorem exists_1011 : ∃ a b c d : ℕ, 1011 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 40, 0, 0, by norm_num⟩
private theorem exists_1012 : ∃ a b c d : ℕ, 1012 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 44, 0, 0, by norm_num⟩
private theorem exists_1013 : ∃ a b c d : ℕ, 1013 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 43, 0, 0, by norm_num⟩
private theorem exists_1014 : ∃ a b c d : ℕ, 1014 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 41, 0, 1, by norm_num⟩
private theorem exists_1015 : ∃ a b c d : ℕ, 1015 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 41, 0, 0, by norm_num⟩
private theorem exists_1016 : ∃ a b c d : ℕ, 1016 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 41, 1, 0, by norm_num⟩
private theorem exists_1017 : ∃ a b c d : ℕ, 1017 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 31, 2, 1, by norm_num⟩
private theorem exists_1018 : ∃ a b c d : ℕ, 1018 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 38, 0, 0, by norm_num⟩
private theorem exists_1019 : ∃ a b c d : ℕ, 1019 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 44, 0, 0, by norm_num⟩
private theorem exists_1020 : ∃ a b c d : ℕ, 1020 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 34, 0, 1, by norm_num⟩
private theorem exists_1021 : ∃ a b c d : ℕ, 1021 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 36, 1, 1, by norm_num⟩
private theorem exists_1022 : ∃ a b c d : ℕ, 1022 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 41, 0, 1, by norm_num⟩
private theorem exists_1023 : ∃ a b c d : ℕ, 1023 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 40, 0, 1, by norm_num⟩
private theorem exists_1024 : ∃ a b c d : ℕ, 1024 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 42, 0, 0, by norm_num⟩
private theorem exists_1025 : ∃ a b c d : ℕ, 1025 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 43, 0, 0, by norm_num⟩
private theorem exists_1026 : ∃ a b c d : ℕ, 1026 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 43, 1, 0, by norm_num⟩
private theorem exists_1027 : ∃ a b c d : ℕ, 1027 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 44, 0, 0, by norm_num⟩
private theorem exists_1028 : ∃ a b c d : ℕ, 1028 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 42, 0, 1, by norm_num⟩
private theorem exists_1029 : ∃ a b c d : ℕ, 1029 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 37, 0, 0, by norm_num⟩
private theorem exists_1030 : ∃ a b c d : ℕ, 1030 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 37, 1, 0, by norm_num⟩
private theorem exists_1031 : ∃ a b c d : ℕ, 1031 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 40, 0, 0, by norm_num⟩
private theorem exists_1032 : ∃ a b c d : ℕ, 1032 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 40, 1, 0, by norm_num⟩
private theorem exists_1033 : ∃ a b c d : ℕ, 1033 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 41, 0, 0, by norm_num⟩
private theorem exists_1034 : ∃ a b c d : ℕ, 1034 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 39, 0, 0, by norm_num⟩
private theorem exists_1035 : ∃ a b c d : ℕ, 1035 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 39, 1, 0, by norm_num⟩
private theorem exists_1036 : ∃ a b c d : ℕ, 1036 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 45, 0, 0, by norm_num⟩
private theorem exists_1037 : ∃ a b c d : ℕ, 1037 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 45, 0, 0, by norm_num⟩
private theorem exists_1038 : ∃ a b c d : ℕ, 1038 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 43, 0, 0, by norm_num⟩
private theorem exists_1039 : ∃ a b c d : ℕ, 1039 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 45, 0, 0, by norm_num⟩
private theorem exists_1040 : ∃ a b c d : ℕ, 1040 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 42, 0, 0, by norm_num⟩
private theorem exists_1041 : ∃ a b c d : ℕ, 1041 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 41, 0, 1, by norm_num⟩
private theorem exists_1042 : ∃ a b c d : ℕ, 1042 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 45, 0, 0, by norm_num⟩
private theorem exists_1043 : ∃ a b c d : ℕ, 1043 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 42, 0, 1, by norm_num⟩
private theorem exists_1044 : ∃ a b c d : ℕ, 1044 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 36, 0, 1, by norm_num⟩
private theorem exists_1045 : ∃ a b c d : ℕ, 1045 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 36, 0, 0, by norm_num⟩
private theorem exists_1046 : ∃ a b c d : ℕ, 1046 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 45, 0, 0, by norm_num⟩
private theorem exists_1047 : ∃ a b c d : ℕ, 1047 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 45, 1, 0, by norm_num⟩
private theorem exists_1048 : ∃ a b c d : ℕ, 1048 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 36, 2, 0, by norm_num⟩
private theorem exists_1049 : ∃ a b c d : ℕ, 1049 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 42, 0, 1, by norm_num⟩
private theorem exists_1050 : ∃ a b c d : ℕ, 1050 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 40, 0, 1, by norm_num⟩
private theorem exists_1051 : ∃ a b c d : ℕ, 1051 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 45, 0, 0, by norm_num⟩
private theorem exists_1052 : ∃ a b c d : ℕ, 1052 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 43, 0, 0, by norm_num⟩
private theorem exists_1053 : ∃ a b c d : ℕ, 1053 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 43, 1, 0, by norm_num⟩
private theorem exists_1054 : ∃ a b c d : ℕ, 1054 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 32, 1, 1, by norm_num⟩
private theorem exists_1055 : ∃ a b c d : ℕ, 1055 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 37, 0, 0, by norm_num⟩
private theorem exists_1056 : ∃ a b c d : ℕ, 1056 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 42, 0, 1, by norm_num⟩
private theorem exists_1057 : ∃ a b c d : ℕ, 1057 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 45, 0, 0, by norm_num⟩
private theorem exists_1058 : ∃ a b c d : ℕ, 1058 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 33, 0, 0, by norm_num⟩
private theorem exists_1059 : ∃ a b c d : ℕ, 1059 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 37, 0, 1, by norm_num⟩
private theorem exists_1060 : ∃ a b c d : ℕ, 1060 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 45, 2, 0, by norm_num⟩
private theorem exists_1061 : ∃ a b c d : ℕ, 1061 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 34, 0, 0, by norm_num⟩
private theorem exists_1062 : ∃ a b c d : ℕ, 1062 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 34, 1, 0, by norm_num⟩
private theorem exists_1063 : ∃ a b c d : ℕ, 1063 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 29, 1, 1, by norm_num⟩
private theorem exists_1064 : ∃ a b c d : ℕ, 1064 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 45, 0, 0, by norm_num⟩
private theorem exists_1065 : ∃ a b c d : ℕ, 1065 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 40, 0, 1, by norm_num⟩
private theorem exists_1066 : ∃ a b c d : ℕ, 1066 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 35, 0, 0, by norm_num⟩
private theorem exists_1067 : ∃ a b c d : ℕ, 1067 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 43, 0, 0, by norm_num⟩
private theorem exists_1068 : ∃ a b c d : ℕ, 1068 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 43, 1, 0, by norm_num⟩
private theorem exists_1069 : ∃ a b c d : ℕ, 1069 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 44, 0, 0, by norm_num⟩
private theorem exists_1070 : ∃ a b c d : ℕ, 1070 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 44, 1, 0, by norm_num⟩
private theorem exists_1071 : ∃ a b c d : ℕ, 1071 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 43, 0, 1, by norm_num⟩
private theorem exists_1072 : ∃ a b c d : ℕ, 1072 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 45, 0, 0, by norm_num⟩
private theorem exists_1073 : ∃ a b c d : ℕ, 1073 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 36, 0, 0, by norm_num⟩
private theorem exists_1074 : ∃ a b c d : ℕ, 1074 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 40, 0, 0, by norm_num⟩
private theorem exists_1075 : ∃ a b c d : ℕ, 1075 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 42, 0, 0, by norm_num⟩
private theorem exists_1076 : ∃ a b c d : ℕ, 1076 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 39, 0, 1, by norm_num⟩
private theorem exists_1077 : ∃ a b c d : ℕ, 1077 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 43, 0, 1, by norm_num⟩
private theorem exists_1078 : ∃ a b c d : ℕ, 1078 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 32, 1, 1, by norm_num⟩
private theorem exists_1079 : ∃ a b c d : ℕ, 1079 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 45, 3, 0, by norm_num⟩
private theorem exists_1080 : ∃ a b c d : ℕ, 1080 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 35, 0, 1, by norm_num⟩
private theorem exists_1081 : ∃ a b c d : ℕ, 1081 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 45, 0, 0, by norm_num⟩
private theorem exists_1082 : ∃ a b c d : ℕ, 1082 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 46, 0, 0, by norm_num⟩
private theorem exists_1083 : ∃ a b c d : ℕ, 1083 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 46, 0, 0, by norm_num⟩
private theorem exists_1084 : ∃ a b c d : ℕ, 1084 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 46, 1, 0, by norm_num⟩
private theorem exists_1085 : ∃ a b c d : ℕ, 1085 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 46, 0, 0, by norm_num⟩
private theorem exists_1086 : ∃ a b c d : ℕ, 1086 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 43, 0, 1, by norm_num⟩
private theorem exists_1087 : ∃ a b c d : ℕ, 1087 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 36, 1, 1, by norm_num⟩
private theorem exists_1088 : ∃ a b c d : ℕ, 1088 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 46, 0, 0, by norm_num⟩
private theorem exists_1089 : ∃ a b c d : ℕ, 1089 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 46, 1, 0, by norm_num⟩
private theorem exists_1090 : ∃ a b c d : ℕ, 1090 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 33, 0, 0, by norm_num⟩
private theorem exists_1091 : ∃ a b c d : ℕ, 1091 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 45, 0, 0, by norm_num⟩
private theorem exists_1092 : ∃ a b c d : ℕ, 1092 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 46, 0, 0, by norm_num⟩
private theorem exists_1093 : ∃ a b c d : ℕ, 1093 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 41, 0, 0, by norm_num⟩
private theorem exists_1094 : ∃ a b c d : ℕ, 1094 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 42, 0, 0, by norm_num⟩
private theorem exists_1095 : ∃ a b c d : ℕ, 1095 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 39, 0, 1, by norm_num⟩
private theorem exists_1096 : ∃ a b c d : ℕ, 1096 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 44, 0, 0, by norm_num⟩
private theorem exists_1097 : ∃ a b c d : ℕ, 1097 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 46, 0, 0, by norm_num⟩
private theorem exists_1098 : ∃ a b c d : ℕ, 1098 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 40, 0, 1, by norm_num⟩
private theorem exists_1099 : ∃ a b c d : ℕ, 1099 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 43, 0, 1, by norm_num⟩
private theorem exists_1100 : ∃ a b c d : ℕ, 1100 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 43, 0, 0, by norm_num⟩
private theorem exists_1101 : ∃ a b c d : ℕ, 1101 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 43, 1, 0, by norm_num⟩
private theorem exists_1102 : ∃ a b c d : ℕ, 1102 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 45, 0, 0, by norm_num⟩
private theorem exists_1103 : ∃ a b c d : ℕ, 1103 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 46, 0, 0, by norm_num⟩
private theorem exists_1104 : ∃ a b c d : ℕ, 1104 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 37, 0, 1, by norm_num⟩
private theorem exists_1105 : ∃ a b c d : ℕ, 1105 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 45, 2, 0, by norm_num⟩
private theorem exists_1106 : ∃ a b c d : ℕ, 1106 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 39, 0, 0, by norm_num⟩
private theorem exists_1107 : ∃ a b c d : ℕ, 1107 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 43, 0, 1, by norm_num⟩
private theorem exists_1108 : ∃ a b c d : ℕ, 1108 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 39, 1, 1, by norm_num⟩
private theorem exists_1109 : ∃ a b c d : ℕ, 1109 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 39, 2, 0, by norm_num⟩
private theorem exists_1110 : ∃ a b c d : ℕ, 1110 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 46, 0, 0, by norm_num⟩
private theorem exists_1111 : ∃ a b c d : ℕ, 1111 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 44, 0, 0, by norm_num⟩
private theorem exists_1112 : ∃ a b c d : ℕ, 1112 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 44, 1, 0, by norm_num⟩
private theorem exists_1113 : ∃ a b c d : ℕ, 1113 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 46, 2, 0, by norm_num⟩
private theorem exists_1114 : ∃ a b c d : ℕ, 1114 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 45, 0, 0, by norm_num⟩
private theorem exists_1115 : ∃ a b c d : ℕ, 1115 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 41, 0, 0, by norm_num⟩
private theorem exists_1116 : ∃ a b c d : ℕ, 1116 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 44, 0, 1, by norm_num⟩
private theorem exists_1117 : ∃ a b c d : ℕ, 1117 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 31, 0, 1, by norm_num⟩
private theorem exists_1118 : ∃ a b c d : ℕ, 1118 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 46, 0, 0, by norm_num⟩
private theorem exists_1119 : ∃ a b c d : ℕ, 1119 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 42, 0, 1, by norm_num⟩
private theorem exists_1120 : ∃ a b c d : ℕ, 1120 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 38, 0, 0, by norm_num⟩
private theorem exists_1121 : ∃ a b c d : ℕ, 1121 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 40, 0, 0, by norm_num⟩
private theorem exists_1122 : ∃ a b c d : ℕ, 1122 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 41, 0, 1, by norm_num⟩
private theorem exists_1123 : ∃ a b c d : ℕ, 1123 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 33, 0, 0, by norm_num⟩
private theorem exists_1124 : ∃ a b c d : ℕ, 1124 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 34, 0, 0, by norm_num⟩
private theorem exists_1125 : ∃ a b c d : ℕ, 1125 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 44, 0, 1, by norm_num⟩
private theorem exists_1126 : ∃ a b c d : ℕ, 1126 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 43, 0, 1, by norm_num⟩
private theorem exists_1127 : ∃ a b c d : ℕ, 1127 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 46, 0, 0, by norm_num⟩
private theorem exists_1128 : ∃ a b c d : ℕ, 1128 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 37, 0, 1, by norm_num⟩
private theorem exists_1129 : ∃ a b c d : ℕ, 1129 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 47, 0, 0, by norm_num⟩
private theorem exists_1130 : ∃ a b c d : ℕ, 1130 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 47, 0, 0, by norm_num⟩
private theorem exists_1131 : ∃ a b c d : ℕ, 1131 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 47, 1, 0, by norm_num⟩
private theorem exists_1132 : ∃ a b c d : ℕ, 1132 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 47, 0, 0, by norm_num⟩
private theorem exists_1133 : ∃ a b c d : ℕ, 1133 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 42, 0, 1, by norm_num⟩
private theorem exists_1134 : ∃ a b c d : ℕ, 1134 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 46, 3, 0, by norm_num⟩
private theorem exists_1135 : ∃ a b c d : ℕ, 1135 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 47, 0, 0, by norm_num⟩
private theorem exists_1136 : ∃ a b c d : ℕ, 1136 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 44, 0, 1, by norm_num⟩
private theorem exists_1137 : ∃ a b c d : ℕ, 1137 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 46, 0, 0, by norm_num⟩
private theorem exists_1138 : ∃ a b c d : ℕ, 1138 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 41, 0, 0, by norm_num⟩
private theorem exists_1139 : ∃ a b c d : ℕ, 1139 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 47, 0, 0, by norm_num⟩
private theorem exists_1140 : ∃ a b c d : ℕ, 1140 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 47, 1, 0, by norm_num⟩
private theorem exists_1141 : ∃ a b c d : ℕ, 1141 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 45, 0, 0, by norm_num⟩
private theorem exists_1142 : ∃ a b c d : ℕ, 1142 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 38, 0, 1, by norm_num⟩
private theorem exists_1143 : ∃ a b c d : ℕ, 1143 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 44, 0, 1, by norm_num⟩
private theorem exists_1144 : ∃ a b c d : ℕ, 1144 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 47, 0, 0, by norm_num⟩
private theorem exists_1145 : ∃ a b c d : ℕ, 1145 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 47, 1, 0, by norm_num⟩
private theorem exists_1146 : ∃ a b c d : ℕ, 1146 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 40, 0, 0, by norm_num⟩
private theorem exists_1147 : ∃ a b c d : ℕ, 1147 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 40, 1, 0, by norm_num⟩
private theorem exists_1148 : ∃ a b c d : ℕ, 1148 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 46, 0, 0, by norm_num⟩
private theorem exists_1149 : ∃ a b c d : ℕ, 1149 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 43, 0, 1, by norm_num⟩
private theorem exists_1150 : ∃ a b c d : ℕ, 1150 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 47, 0, 0, by norm_num⟩
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
private theorem exists_block_1021_1040 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1040) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
private theorem exists_block_1041_1060 (n : ℕ) (hlo : 1041 ≤ n) (hhi : n ≤ 1060) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
private theorem exists_block_1061_1080 (n : ℕ) (hlo : 1061 ≤ n) (hhi : n ≤ 1080) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
private theorem exists_block_1081_1100 (n : ℕ) (hlo : 1081 ≤ n) (hhi : n ≤ 1100) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
private theorem exists_block_1101_1120 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1120) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
private theorem exists_block_1121_1140 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1140) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
private theorem exists_block_1141_1150 (n : ℕ) (hlo : 1141 ≤ n) (hhi : n ≤ 1150) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150

private theorem exists_of_range (n : ℕ) (hn : 1000 < n) (hN : n ≤ 1150) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact exists_block_1001_1020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1021)
  rcases Nat.lt_or_ge n 1041 with h1041 | h1041
  · exact exists_block_1021_1040 n h1021 (Nat.lt_succ_iff.mp h1041)
  rcases Nat.lt_or_ge n 1061 with h1061 | h1061
  · exact exists_block_1041_1060 n h1041 (Nat.lt_succ_iff.mp h1061)
  rcases Nat.lt_or_ge n 1081 with h1081 | h1081
  · exact exists_block_1061_1080 n h1061 (Nat.lt_succ_iff.mp h1081)
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact exists_block_1081_1100 n h1081 (Nat.lt_succ_iff.mp h1101)
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact exists_block_1101_1120 n h1101 (Nat.lt_succ_iff.mp h1121)
  rcases Nat.lt_or_ge n 1141 with h1141 | h1141
  · exact exists_block_1121_1140 n h1121 (Nat.lt_succ_iff.mp h1141)
  exact exists_block_1141_1150 n h1141 hN

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a308621_R1_H2_R1
