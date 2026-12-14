import OMAReductions.R_oeis_a082467_R1_H2_R1
import Mathlib

/-
  Every n with 1003 < n ≤ 1153 has primes p + q = 2n.
  The leftover is every such n > 1153 (with the parent side conditions).
-/

namespace OMA.R_oeis_a082467_R1_H2_R1_H1_R1

private theorem exists_1004 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1004 :=
  ⟨5, 2003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1005 :=
  ⟨7, 2003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1006 :=
  ⟨13, 1999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1007 :=
  ⟨3, 2011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1008 :=
  ⟨5, 2011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1009 :=
  ⟨7, 2011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1010 :=
  ⟨3, 2017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1011 :=
  ⟨5, 2017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1012 :=
  ⟨7, 2017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1013 :=
  ⟨23, 2003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1014 :=
  ⟨11, 2017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1015 :=
  ⟨3, 2027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1016 :=
  ⟨3, 2029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1017 :=
  ⟨5, 2029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1018 :=
  ⟨7, 2029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1019 :=
  ⟨11, 2027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1020 :=
  ⟨11, 2029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1021 :=
  ⟨3, 2039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1022 :=
  ⟨5, 2039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1023 :=
  ⟨7, 2039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1024 :=
  ⟨19, 2029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1025 :=
  ⟨11, 2039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1026 :=
  ⟨13, 2039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1027 :=
  ⟨37, 2017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1028 :=
  ⟨3, 2053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1029 :=
  ⟨5, 2053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1030 :=
  ⟨7, 2053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1031 :=
  ⟨23, 2039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1032 :=
  ⟨11, 2053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1033 :=
  ⟨3, 2063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1034 :=
  ⟨5, 2063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1035 :=
  ⟨7, 2063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1036 :=
  ⟨3, 2069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1037 :=
  ⟨5, 2069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1038 :=
  ⟨7, 2069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1039 :=
  ⟨61, 2017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1040 :=
  ⟨11, 2069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1041 :=
  ⟨13, 2069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1042 :=
  ⟨3, 2081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1043 :=
  ⟨3, 2083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1044 :=
  ⟨5, 2083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1045 :=
  ⟨3, 2087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1046 :=
  ⟨3, 2089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1047 :=
  ⟨5, 2089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1048 :=
  ⟨7, 2089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1049 :=
  ⟨11, 2087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1050 :=
  ⟨11, 2089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1051 :=
  ⟨3, 2099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1052 :=
  ⟨5, 2099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1053 :=
  ⟨7, 2099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1054 :=
  ⟨19, 2089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1055 :=
  ⟨11, 2099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1056 :=
  ⟨13, 2099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1057 :=
  ⟨3, 2111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1058 :=
  ⟨3, 2113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1059 :=
  ⟨5, 2113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1060 :=
  ⟨7, 2113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1061 :=
  ⟨11, 2111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1062 :=
  ⟨11, 2113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1063 :=
  ⟨13, 2113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1064 :=
  ⟨17, 2111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1065 :=
  ⟨17, 2113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1066 :=
  ⟨3, 2129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1067 :=
  ⟨3, 2131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1068 :=
  ⟨5, 2131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1069 :=
  ⟨7, 2131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1070 :=
  ⟨3, 2137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1071 :=
  ⟨5, 2137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1072 :=
  ⟨3, 2141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1073 :=
  ⟨3, 2143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1074 :=
  ⟨5, 2143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1075 :=
  ⟨7, 2143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1076 :=
  ⟨11, 2141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1077 :=
  ⟨11, 2143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1078 :=
  ⟨3, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1079 :=
  ⟨5, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1080 :=
  ⟨7, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1081 :=
  ⟨19, 2143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1082 :=
  ⟨3, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1083 :=
  ⟨5, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1084 :=
  ⟨7, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1085 :=
  ⟨17, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1086 :=
  ⟨11, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1087 :=
  ⟨13, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1088 :=
  ⟨23, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1089 :=
  ⟨17, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1090 :=
  ⟨19, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1091 :=
  ⟨3, 2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1092 :=
  ⟨5, 2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1093 :=
  ⟨7, 2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1094 :=
  ⟨47, 2141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1095 :=
  ⟨11, 2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1096 :=
  ⟨13, 2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1097 :=
  ⟨41, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1098 :=
  ⟨17, 2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1099 :=
  ⟨19, 2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1100 :=
  ⟨47, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1101 :=
  ⟨23, 2179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1102 :=
  ⟨43, 2161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1103 :=
  ⟨3, 2203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1104 :=
  ⟨5, 2203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1105 :=
  ⟨3, 2207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1106 :=
  ⟨5, 2207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1107 :=
  ⟨7, 2207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1108 :=
  ⟨3, 2213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1109 :=
  ⟨5, 2213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1110 :=
  ⟨7, 2213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1111 :=
  ⟨19, 2203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1112 :=
  ⟨3, 2221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1113 :=
  ⟨5, 2221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1114 :=
  ⟨7, 2221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1115 :=
  ⟨17, 2213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1116 :=
  ⟨11, 2221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1117 :=
  ⟨13, 2221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1118 :=
  ⟨23, 2213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1119 :=
  ⟨17, 2221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1120 :=
  ⟨3, 2237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1121 :=
  ⟨3, 2239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1122 :=
  ⟨5, 2239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1123 :=
  ⟨3, 2243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1124 :=
  ⟨5, 2243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1125 :=
  ⟨7, 2243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1126 :=
  ⟨13, 2239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1127 :=
  ⟨3, 2251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1128 :=
  ⟨5, 2251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1129 :=
  ⟨7, 2251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1130 :=
  ⟨17, 2243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1131 :=
  ⟨11, 2251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1132 :=
  ⟨13, 2251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1133 :=
  ⟨23, 2243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1134 :=
  ⟨17, 2251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1135 :=
  ⟨3, 2267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1136 :=
  ⟨3, 2269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1137 :=
  ⟨5, 2269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1138 :=
  ⟨3, 2273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1139 :=
  ⟨5, 2273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1140 :=
  ⟨7, 2273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1141 :=
  ⟨13, 2269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1142 :=
  ⟨3, 2281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1143 :=
  ⟨5, 2281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1144 :=
  ⟨7, 2281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1145 :=
  ⟨3, 2287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1146 :=
  ⟨5, 2287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1147 :=
  ⟨7, 2287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1148 :=
  ⟨3, 2293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1149 :=
  ⟨5, 2293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1150 :=
  ⟨3, 2297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1151 :=
  ⟨5, 2297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1152 :=
  ⟨7, 2297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * 1153 :=
  ⟨13, 2293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1004_1023 (n : ℕ) (hlo : 1004 ≤ n) (hhi : n ≤ 1023) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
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
  · exact exists_1022
  · exact exists_1023
private theorem exists_block_1024_1043 (n : ℕ) (hlo : 1024 ≤ n) (hhi : n ≤ 1043) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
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
  · exact exists_1042
  · exact exists_1043
private theorem exists_block_1044_1063 (n : ℕ) (hlo : 1044 ≤ n) (hhi : n ≤ 1063) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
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
  · exact exists_1062
  · exact exists_1063
private theorem exists_block_1064_1083 (n : ℕ) (hlo : 1064 ≤ n) (hhi : n ≤ 1083) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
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
  · exact exists_1082
  · exact exists_1083
private theorem exists_block_1084_1103 (n : ℕ) (hlo : 1084 ≤ n) (hhi : n ≤ 1103) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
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
  · exact exists_1102
  · exact exists_1103
private theorem exists_block_1104_1123 (n : ℕ) (hlo : 1104 ≤ n) (hhi : n ≤ 1123) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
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
  · exact exists_1122
  · exact exists_1123
private theorem exists_block_1124_1143 (n : ℕ) (hlo : 1124 ≤ n) (hhi : n ≤ 1143) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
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
  · exact exists_1142
  · exact exists_1143
private theorem exists_block_1144_1153 (n : ℕ) (hlo : 1144 ≤ n) (hhi : n ≤ 1153) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  interval_cases n
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153

private theorem exists_of_range (n : ℕ) (hn : 1003 < n) (hN : n ≤ 1153) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  rcases Nat.lt_or_ge n 1024 with h1024 | h1024
  · exact exists_block_1004_1023 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1024)
  rcases Nat.lt_or_ge n 1044 with h1044 | h1044
  · exact exists_block_1024_1043 n h1024 (Nat.lt_succ_iff.mp h1044)
  rcases Nat.lt_or_ge n 1064 with h1064 | h1064
  · exact exists_block_1044_1063 n h1044 (Nat.lt_succ_iff.mp h1064)
  rcases Nat.lt_or_ge n 1084 with h1084 | h1084
  · exact exists_block_1064_1083 n h1064 (Nat.lt_succ_iff.mp h1084)
  rcases Nat.lt_or_ge n 1104 with h1104 | h1104
  · exact exists_block_1084_1103 n h1084 (Nat.lt_succ_iff.mp h1104)
  rcases Nat.lt_or_ge n 1124 with h1124 | h1124
  · exact exists_block_1104_1123 n h1104 (Nat.lt_succ_iff.mp h1124)
  rcases Nat.lt_or_ge n 1144 with h1144 | h1144
  · exact exists_block_1124_1143 n h1124 (Nat.lt_succ_iff.mp h1144)
  exact exists_block_1144_1153 n h1144 hN

def H1 : Prop :=
  ∀ n : ℕ, 1003 < n → n ≤ 1153 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 1153 < n → ¬ Nat.Prime n → ¬ Nat.Prime (2 * n - 3) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a082467_R1_H2_R1.H1 := by
  intro h1 h2 n hl a b
  rcases Nat.lt_or_ge 1153 n with h | h
  · exact h2 n h a b
  · exact h1 n hl h

end OMA.R_oeis_a082467_R1_H2_R1_H1_R1
