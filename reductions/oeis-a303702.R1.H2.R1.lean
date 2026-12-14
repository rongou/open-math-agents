import OMAReductions.R_oeis_a303702_R1
import Mathlib

/-
  Every n with 1001 < n ≤ 1151 has 2n = p + 2^k + 3^m with p prime.
  The leftover is every n > 1151.
-/

namespace OMA.R_oeis_a303702_R1_H2_R1

private theorem exists_1002 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1002 :=
  ⟨1999, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1003 :=
  ⟨2003, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1004 :=
  ⟨2003, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1005 :=
  ⟨1999, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1006 :=
  ⟨1999, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1007 :=
  ⟨2011, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1008 :=
  ⟨2011, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1009 :=
  ⟨2011, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1010 :=
  ⟨2017, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1011 :=
  ⟨2017, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1012 :=
  ⟨2017, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1013 :=
  ⟨1997, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1014 :=
  ⟨2017, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1015 :=
  ⟨2027, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1016 :=
  ⟨2029, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1017 :=
  ⟨2029, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1018 :=
  ⟨2029, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1019 :=
  ⟨2027, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1020 :=
  ⟨2029, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1021 :=
  ⟨2039, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1022 :=
  ⟨2039, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1023 :=
  ⟨2017, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1024 :=
  ⟨2017, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1025 :=
  ⟨2039, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1026 :=
  ⟨1321, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1027 :=
  ⟨1321, 2, 6, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1028 :=
  ⟨2053, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1029 :=
  ⟨2053, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1030 :=
  ⟨2053, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1031 :=
  ⟨1979, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1032 :=
  ⟨2053, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1033 :=
  ⟨2063, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1034 :=
  ⟨2063, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1035 :=
  ⟨1987, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1036 :=
  ⟨2069, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1037 :=
  ⟨2069, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1038 :=
  ⟨1993, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1039 :=
  ⟨1993, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1040 :=
  ⟨2069, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1041 :=
  ⟨2053, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1042 :=
  ⟨2081, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1043 :=
  ⟨2083, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1044 :=
  ⟨2083, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1045 :=
  ⟨2087, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1046 :=
  ⟨2089, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1047 :=
  ⟨2089, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1048 :=
  ⟨2089, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1049 :=
  ⟨2087, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1050 :=
  ⟨2089, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1051 :=
  ⟨2099, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1052 :=
  ⟨2099, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1053 :=
  ⟨1861, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1054 :=
  ⟨1861, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1055 :=
  ⟨2099, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1056 :=
  ⟨2083, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1057 :=
  ⟨2111, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1058 :=
  ⟨2113, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1059 :=
  ⟨2113, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1060 :=
  ⟨2113, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1061 :=
  ⟨2111, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1062 :=
  ⟨2113, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1063 :=
  ⟨2113, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1064 :=
  ⟨2099, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1065 :=
  ⟨1399, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1066 :=
  ⟨2129, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1067 :=
  ⟨2131, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1068 :=
  ⟨2131, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1069 :=
  ⟨2131, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1070 :=
  ⟨2137, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1071 :=
  ⟨2137, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1072 :=
  ⟨2141, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1073 :=
  ⟨2143, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1074 :=
  ⟨2143, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1075 :=
  ⟨2143, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1076 :=
  ⟨2141, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1077 :=
  ⟨2143, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1078 :=
  ⟨2153, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1079 :=
  ⟨2153, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1080 :=
  ⟨2131, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1081 :=
  ⟨2131, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1082 :=
  ⟨2161, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1083 :=
  ⟨2161, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1084 :=
  ⟨2161, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1085 :=
  ⟨2141, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1086 :=
  ⟨2161, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1087 :=
  ⟨2161, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1088 :=
  ⟨1931, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1089 :=
  ⟨1933, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1090 :=
  ⟨1933, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1091 :=
  ⟨2179, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1092 :=
  ⟨2179, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1093 :=
  ⟨2179, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1094 :=
  ⟨2179, 3, 0, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1095 :=
  ⟨2, 0, 7, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1096 :=
  ⟨3, 1, 7, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1097 :=
  ⟨2111, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1098 :=
  ⟨2113, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1099 :=
  ⟨2113, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1100 :=
  ⟨11, 1, 7, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1101 :=
  ⟨1471, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1102 :=
  ⟨1471, 2, 6, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1103 :=
  ⟨2203, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1104 :=
  ⟨2203, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1105 :=
  ⟨2207, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1106 :=
  ⟨2207, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1107 :=
  ⟨2203, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1108 :=
  ⟨2213, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1109 :=
  ⟨2213, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1110 :=
  ⟨2137, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1111 :=
  ⟨2137, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1112 :=
  ⟨2221, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1113 :=
  ⟨2221, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1114 :=
  ⟨2221, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1115 :=
  ⟨1499, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1116 :=
  ⟨2221, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1117 :=
  ⟨2221, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1118 :=
  ⟨2207, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1119 :=
  ⟨1993, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1120 :=
  ⟨2237, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1121 :=
  ⟨2239, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1122 :=
  ⟨2239, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1123 :=
  ⟨2243, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1124 :=
  ⟨2243, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1125 :=
  ⟨2239, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1126 :=
  ⟨2239, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1127 :=
  ⟨2251, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1128 :=
  ⟨2251, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1129 :=
  ⟨2251, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1130 :=
  ⟨71, 1, 7, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1131 :=
  ⟨2251, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1132 :=
  ⟨2251, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1133 :=
  ⟨2237, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1134 :=
  ⟨2239, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1135 :=
  ⟨2267, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1136 :=
  ⟨2269, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1137 :=
  ⟨2269, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1138 :=
  ⟨2273, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1139 :=
  ⟨2273, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1140 :=
  ⟨2269, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1141 :=
  ⟨2269, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1142 :=
  ⟨2281, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1143 :=
  ⟨2281, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1144 :=
  ⟨2281, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1145 :=
  ⟨2287, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1146 :=
  ⟨2287, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1147 :=
  ⟨2287, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1148 :=
  ⟨2293, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1149 :=
  ⟨2293, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1150 :=
  ⟨2297, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1151 :=
  ⟨2297, 1, 1, by norm_num, by norm_num⟩
private theorem exists_block_1002_1021 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1021) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1021
private theorem exists_block_1022_1041 (n : ℕ) (hlo : 1022 ≤ n) (hhi : n ≤ 1041) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1041
private theorem exists_block_1042_1061 (n : ℕ) (hlo : 1042 ≤ n) (hhi : n ≤ 1061) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1061
private theorem exists_block_1062_1081 (n : ℕ) (hlo : 1062 ≤ n) (hhi : n ≤ 1081) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1081
private theorem exists_block_1082_1101 (n : ℕ) (hlo : 1082 ≤ n) (hhi : n ≤ 1101) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1101
private theorem exists_block_1102_1121 (n : ℕ) (hlo : 1102 ≤ n) (hhi : n ≤ 1121) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1121
private theorem exists_block_1122_1141 (n : ℕ) (hlo : 1122 ≤ n) (hhi : n ≤ 1141) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1141
private theorem exists_block_1142_1151 (n : ℕ) (hlo : 1142 ≤ n) (hhi : n ≤ 1151) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
  · exact exists_1151

private theorem exists_of_range (n : ℕ) (hn : 1001 < n) (hN : n ≤ 1151) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  rcases Nat.lt_or_ge n 1022 with h1022 | h1022
  · exact exists_block_1002_1021 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1022)
  rcases Nat.lt_or_ge n 1042 with h1042 | h1042
  · exact exists_block_1022_1041 n h1022 (Nat.lt_succ_iff.mp h1042)
  rcases Nat.lt_or_ge n 1062 with h1062 | h1062
  · exact exists_block_1042_1061 n h1042 (Nat.lt_succ_iff.mp h1062)
  rcases Nat.lt_or_ge n 1082 with h1082 | h1082
  · exact exists_block_1062_1081 n h1062 (Nat.lt_succ_iff.mp h1082)
  rcases Nat.lt_or_ge n 1102 with h1102 | h1102
  · exact exists_block_1082_1101 n h1082 (Nat.lt_succ_iff.mp h1102)
  rcases Nat.lt_or_ge n 1122 with h1122 | h1122
  · exact exists_block_1102_1121 n h1102 (Nat.lt_succ_iff.mp h1122)
  rcases Nat.lt_or_ge n 1142 with h1142 | h1142
  · exact exists_block_1122_1141 n h1122 (Nat.lt_succ_iff.mp h1142)
  exact exists_block_1142_1151 n h1142 hN

def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → n ≤ 1151 → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 1151 < n → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1.H2 := by
  intro h1 h2 n h1n hl
  rcases Nat.lt_or_ge 1151 n with h | h
  · exact h2 n h h1n
  · exact h1 n hl h

end OMA.R_oeis_a303702_R1_H2_R1
