import OMAReductions.R_oeis_a196660_R1_H2_R2
import Mathlib

/-
  Every odd n with 1001 < n ≤ 1151 has a prime p < n*n with 2n ∣ p + 1.
  The leftover is every odd n > 1151.
-/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1

private theorem exists_1002 (ho : Odd 1002) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1002) ∣ p + 1 ∧ p < 1002 * 1002 :=
  absurd ho (by decide)
private theorem exists_1003 (ho : Odd 1003) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1003) ∣ p + 1 ∧ p < 1003 * 1003 :=
  ⟨24071, by norm_num, ⟨12, by norm_num⟩, by norm_num⟩
private theorem exists_1004 (ho : Odd 1004) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1004) ∣ p + 1 ∧ p < 1004 * 1004 :=
  absurd ho (by decide)
private theorem exists_1005 (ho : Odd 1005) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1005) ∣ p + 1 ∧ p < 1005 * 1005 :=
  ⟨4019, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1006 (ho : Odd 1006) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1006) ∣ p + 1 ∧ p < 1006 * 1006 :=
  absurd ho (by decide)
private theorem exists_1007 (ho : Odd 1007) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1007) ∣ p + 1 ∧ p < 1007 * 1007 :=
  ⟨4027, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1008 (ho : Odd 1008) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1008) ∣ p + 1 ∧ p < 1008 * 1008 :=
  absurd ho (by decide)
private theorem exists_1009 (ho : Odd 1009) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1009) ∣ p + 1 ∧ p < 1009 * 1009 :=
  ⟨2017, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1010 (ho : Odd 1010) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1010) ∣ p + 1 ∧ p < 1010 * 1010 :=
  absurd ho (by decide)
private theorem exists_1011 (ho : Odd 1011) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1011) ∣ p + 1 ∧ p < 1011 * 1011 :=
  ⟨8087, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1012 (ho : Odd 1012) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1012) ∣ p + 1 ∧ p < 1012 * 1012 :=
  absurd ho (by decide)
private theorem exists_1013 (ho : Odd 1013) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1013) ∣ p + 1 ∧ p < 1013 * 1013 :=
  ⟨4051, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1014 (ho : Odd 1014) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1014) ∣ p + 1 ∧ p < 1014 * 1014 :=
  absurd ho (by decide)
private theorem exists_1015 (ho : Odd 1015) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1015) ∣ p + 1 ∧ p < 1015 * 1015 :=
  ⟨2029, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1016 (ho : Odd 1016) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1016) ∣ p + 1 ∧ p < 1016 * 1016 :=
  absurd ho (by decide)
private theorem exists_1017 (ho : Odd 1017) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1017) ∣ p + 1 ∧ p < 1017 * 1017 :=
  ⟨6101, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1018 (ho : Odd 1018) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1018) ∣ p + 1 ∧ p < 1018 * 1018 :=
  absurd ho (by decide)
private theorem exists_1019 (ho : Odd 1019) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1019) ∣ p + 1 ∧ p < 1019 * 1019 :=
  ⟨6113, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1020 (ho : Odd 1020) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1020) ∣ p + 1 ∧ p < 1020 * 1020 :=
  absurd ho (by decide)
private theorem exists_1021 (ho : Odd 1021) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1021) ∣ p + 1 ∧ p < 1021 * 1021 :=
  ⟨8167, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1022 (ho : Odd 1022) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1022) ∣ p + 1 ∧ p < 1022 * 1022 :=
  absurd ho (by decide)
private theorem exists_1023 (ho : Odd 1023) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1023) ∣ p + 1 ∧ p < 1023 * 1023 :=
  ⟨4091, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1024 (ho : Odd 1024) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1024) ∣ p + 1 ∧ p < 1024 * 1024 :=
  absurd ho (by decide)
private theorem exists_1025 (ho : Odd 1025) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1025) ∣ p + 1 ∧ p < 1025 * 1025 :=
  ⟨4099, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1026 (ho : Odd 1026) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1026) ∣ p + 1 ∧ p < 1026 * 1026 :=
  absurd ho (by decide)
private theorem exists_1027 (ho : Odd 1027) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1027) ∣ p + 1 ∧ p < 1027 * 1027 :=
  ⟨2053, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1028 (ho : Odd 1028) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1028) ∣ p + 1 ∧ p < 1028 * 1028 :=
  absurd ho (by decide)
private theorem exists_1029 (ho : Odd 1029) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1029) ∣ p + 1 ∧ p < 1029 * 1029 :=
  ⟨6173, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1030 (ho : Odd 1030) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1030) ∣ p + 1 ∧ p < 1030 * 1030 :=
  absurd ho (by decide)
private theorem exists_1031 (ho : Odd 1031) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1031) ∣ p + 1 ∧ p < 1031 * 1031 :=
  ⟨28867, by norm_num, ⟨14, by norm_num⟩, by norm_num⟩
private theorem exists_1032 (ho : Odd 1032) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1032) ∣ p + 1 ∧ p < 1032 * 1032 :=
  absurd ho (by decide)
private theorem exists_1033 (ho : Odd 1033) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1033) ∣ p + 1 ∧ p < 1033 * 1033 :=
  ⟨6197, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1034 (ho : Odd 1034) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1034) ∣ p + 1 ∧ p < 1034 * 1034 :=
  absurd ho (by decide)
private theorem exists_1035 (ho : Odd 1035) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1035) ∣ p + 1 ∧ p < 1035 * 1035 :=
  ⟨2069, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1036 (ho : Odd 1036) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1036) ∣ p + 1 ∧ p < 1036 * 1036 :=
  absurd ho (by decide)
private theorem exists_1037 (ho : Odd 1037) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1037) ∣ p + 1 ∧ p < 1037 * 1037 :=
  ⟨6221, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1038 (ho : Odd 1038) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1038) ∣ p + 1 ∧ p < 1038 * 1038 :=
  absurd ho (by decide)
private theorem exists_1039 (ho : Odd 1039) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1039) ∣ p + 1 ∧ p < 1039 * 1039 :=
  ⟨8311, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1040 (ho : Odd 1040) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1040) ∣ p + 1 ∧ p < 1040 * 1040 :=
  absurd ho (by decide)
private theorem exists_1041 (ho : Odd 1041) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1041) ∣ p + 1 ∧ p < 1041 * 1041 :=
  ⟨2081, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1042 (ho : Odd 1042) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1042) ∣ p + 1 ∧ p < 1042 * 1042 :=
  absurd ho (by decide)
private theorem exists_1043 (ho : Odd 1043) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1043) ∣ p + 1 ∧ p < 1043 * 1043 :=
  ⟨6257, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1044 (ho : Odd 1044) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1044) ∣ p + 1 ∧ p < 1044 * 1044 :=
  absurd ho (by decide)
private theorem exists_1045 (ho : Odd 1045) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1045) ∣ p + 1 ∧ p < 1045 * 1045 :=
  ⟨2089, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1046 (ho : Odd 1046) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1046) ∣ p + 1 ∧ p < 1046 * 1046 :=
  absurd ho (by decide)
private theorem exists_1047 (ho : Odd 1047) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1047) ∣ p + 1 ∧ p < 1047 * 1047 :=
  ⟨14657, by norm_num, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_1048 (ho : Odd 1048) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1048) ∣ p + 1 ∧ p < 1048 * 1048 :=
  absurd ho (by decide)
private theorem exists_1049 (ho : Odd 1049) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1049) ∣ p + 1 ∧ p < 1049 * 1049 :=
  ⟨31469, by norm_num, ⟨15, by norm_num⟩, by norm_num⟩
private theorem exists_1050 (ho : Odd 1050) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1050) ∣ p + 1 ∧ p < 1050 * 1050 :=
  absurd ho (by decide)
private theorem exists_1051 (ho : Odd 1051) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1051) ∣ p + 1 ∧ p < 1051 * 1051 :=
  ⟨12611, by norm_num, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_1052 (ho : Odd 1052) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1052) ∣ p + 1 ∧ p < 1052 * 1052 :=
  absurd ho (by decide)
private theorem exists_1053 (ho : Odd 1053) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1053) ∣ p + 1 ∧ p < 1053 * 1053 :=
  ⟨4211, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1054 (ho : Odd 1054) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1054) ∣ p + 1 ∧ p < 1054 * 1054 :=
  absurd ho (by decide)
private theorem exists_1055 (ho : Odd 1055) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1055) ∣ p + 1 ∧ p < 1055 * 1055 :=
  ⟨4219, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1056 (ho : Odd 1056) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1056) ∣ p + 1 ∧ p < 1056 * 1056 :=
  absurd ho (by decide)
private theorem exists_1057 (ho : Odd 1057) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1057) ∣ p + 1 ∧ p < 1057 * 1057 :=
  ⟨2113, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1058 (ho : Odd 1058) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1058) ∣ p + 1 ∧ p < 1058 * 1058 :=
  absurd ho (by decide)
private theorem exists_1059 (ho : Odd 1059) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1059) ∣ p + 1 ∧ p < 1059 * 1059 :=
  ⟨6353, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1060 (ho : Odd 1060) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1060) ∣ p + 1 ∧ p < 1060 * 1060 :=
  absurd ho (by decide)
private theorem exists_1061 (ho : Odd 1061) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1061) ∣ p + 1 ∧ p < 1061 * 1061 :=
  ⟨4243, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1062 (ho : Odd 1062) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1062) ∣ p + 1 ∧ p < 1062 * 1062 :=
  absurd ho (by decide)
private theorem exists_1063 (ho : Odd 1063) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1063) ∣ p + 1 ∧ p < 1063 * 1063 :=
  ⟨46771, by norm_num, ⟨22, by norm_num⟩, by norm_num⟩
private theorem exists_1064 (ho : Odd 1064) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1064) ∣ p + 1 ∧ p < 1064 * 1064 :=
  absurd ho (by decide)
private theorem exists_1065 (ho : Odd 1065) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1065) ∣ p + 1 ∧ p < 1065 * 1065 :=
  ⟨2129, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1066 (ho : Odd 1066) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1066) ∣ p + 1 ∧ p < 1066 * 1066 :=
  absurd ho (by decide)
private theorem exists_1067 (ho : Odd 1067) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1067) ∣ p + 1 ∧ p < 1067 * 1067 :=
  ⟨23473, by norm_num, ⟨11, by norm_num⟩, by norm_num⟩
private theorem exists_1068 (ho : Odd 1068) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1068) ∣ p + 1 ∧ p < 1068 * 1068 :=
  absurd ho (by decide)
private theorem exists_1069 (ho : Odd 1069) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1069) ∣ p + 1 ∧ p < 1069 * 1069 :=
  ⟨2137, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1070 (ho : Odd 1070) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1070) ∣ p + 1 ∧ p < 1070 * 1070 :=
  absurd ho (by decide)
private theorem exists_1071 (ho : Odd 1071) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1071) ∣ p + 1 ∧ p < 1071 * 1071 :=
  ⟨2141, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1072 (ho : Odd 1072) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1072) ∣ p + 1 ∧ p < 1072 * 1072 :=
  absurd ho (by decide)
private theorem exists_1073 (ho : Odd 1073) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1073) ∣ p + 1 ∧ p < 1073 * 1073 :=
  ⟨10729, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1074 (ho : Odd 1074) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1074) ∣ p + 1 ∧ p < 1074 * 1074 :=
  absurd ho (by decide)
private theorem exists_1075 (ho : Odd 1075) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1075) ∣ p + 1 ∧ p < 1075 * 1075 :=
  ⟨6449, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1076 (ho : Odd 1076) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1076) ∣ p + 1 ∧ p < 1076 * 1076 :=
  absurd ho (by decide)
private theorem exists_1077 (ho : Odd 1077) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1077) ∣ p + 1 ∧ p < 1077 * 1077 :=
  ⟨2153, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1078 (ho : Odd 1078) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1078) ∣ p + 1 ∧ p < 1078 * 1078 :=
  absurd ho (by decide)
private theorem exists_1079 (ho : Odd 1079) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1079) ∣ p + 1 ∧ p < 1079 * 1079 :=
  ⟨6473, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1080 (ho : Odd 1080) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1080) ∣ p + 1 ∧ p < 1080 * 1080 :=
  absurd ho (by decide)
private theorem exists_1081 (ho : Odd 1081) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1081) ∣ p + 1 ∧ p < 1081 * 1081 :=
  ⟨2161, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1082 (ho : Odd 1082) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1082) ∣ p + 1 ∧ p < 1082 * 1082 :=
  absurd ho (by decide)
private theorem exists_1083 (ho : Odd 1083) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1083) ∣ p + 1 ∧ p < 1083 * 1083 :=
  ⟨8663, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1084 (ho : Odd 1084) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1084) ∣ p + 1 ∧ p < 1084 * 1084 :=
  absurd ho (by decide)
private theorem exists_1085 (ho : Odd 1085) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1085) ∣ p + 1 ∧ p < 1085 * 1085 :=
  ⟨4339, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1086 (ho : Odd 1086) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1086) ∣ p + 1 ∧ p < 1086 * 1086 :=
  absurd ho (by decide)
private theorem exists_1087 (ho : Odd 1087) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1087) ∣ p + 1 ∧ p < 1087 * 1087 :=
  ⟨6521, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1088 (ho : Odd 1088) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1088) ∣ p + 1 ∧ p < 1088 * 1088 :=
  absurd ho (by decide)
private theorem exists_1089 (ho : Odd 1089) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1089) ∣ p + 1 ∧ p < 1089 * 1089 :=
  ⟨10889, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1090 (ho : Odd 1090) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1090) ∣ p + 1 ∧ p < 1090 * 1090 :=
  absurd ho (by decide)
private theorem exists_1091 (ho : Odd 1091) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1091) ∣ p + 1 ∧ p < 1091 * 1091 :=
  ⟨4363, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1092 (ho : Odd 1092) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1092) ∣ p + 1 ∧ p < 1092 * 1092 :=
  absurd ho (by decide)
private theorem exists_1093 (ho : Odd 1093) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1093) ∣ p + 1 ∧ p < 1093 * 1093 :=
  ⟨21859, by norm_num, ⟨10, by norm_num⟩, by norm_num⟩
private theorem exists_1094 (ho : Odd 1094) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1094) ∣ p + 1 ∧ p < 1094 * 1094 :=
  absurd ho (by decide)
private theorem exists_1095 (ho : Odd 1095) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1095) ∣ p + 1 ∧ p < 1095 * 1095 :=
  ⟨6569, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1096 (ho : Odd 1096) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1096) ∣ p + 1 ∧ p < 1096 * 1096 :=
  absurd ho (by decide)
private theorem exists_1097 (ho : Odd 1097) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1097) ∣ p + 1 ∧ p < 1097 * 1097 :=
  ⟨6581, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1098 (ho : Odd 1098) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1098) ∣ p + 1 ∧ p < 1098 * 1098 :=
  absurd ho (by decide)
private theorem exists_1099 (ho : Odd 1099) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1099) ∣ p + 1 ∧ p < 1099 * 1099 :=
  ⟨13187, by norm_num, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_1100 (ho : Odd 1100) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1100) ∣ p + 1 ∧ p < 1100 * 1100 :=
  absurd ho (by decide)
private theorem exists_1101 (ho : Odd 1101) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1101) ∣ p + 1 ∧ p < 1101 * 1101 :=
  ⟨8807, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1102 (ho : Odd 1102) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1102) ∣ p + 1 ∧ p < 1102 * 1102 :=
  absurd ho (by decide)
private theorem exists_1103 (ho : Odd 1103) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1103) ∣ p + 1 ∧ p < 1103 * 1103 :=
  ⟨19853, by norm_num, ⟨9, by norm_num⟩, by norm_num⟩
private theorem exists_1104 (ho : Odd 1104) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1104) ∣ p + 1 ∧ p < 1104 * 1104 :=
  absurd ho (by decide)
private theorem exists_1105 (ho : Odd 1105) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1105) ∣ p + 1 ∧ p < 1105 * 1105 :=
  ⟨8839, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1106 (ho : Odd 1106) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1106) ∣ p + 1 ∧ p < 1106 * 1106 :=
  absurd ho (by decide)
private theorem exists_1107 (ho : Odd 1107) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1107) ∣ p + 1 ∧ p < 1107 * 1107 :=
  ⟨2213, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1108 (ho : Odd 1108) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1108) ∣ p + 1 ∧ p < 1108 * 1108 :=
  absurd ho (by decide)
private theorem exists_1109 (ho : Odd 1109) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1109) ∣ p + 1 ∧ p < 1109 * 1109 :=
  ⟨6653, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1110 (ho : Odd 1110) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1110) ∣ p + 1 ∧ p < 1110 * 1110 :=
  absurd ho (by decide)
private theorem exists_1111 (ho : Odd 1111) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1111) ∣ p + 1 ∧ p < 1111 * 1111 :=
  ⟨2221, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1112 (ho : Odd 1112) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1112) ∣ p + 1 ∧ p < 1112 * 1112 :=
  absurd ho (by decide)
private theorem exists_1113 (ho : Odd 1113) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1113) ∣ p + 1 ∧ p < 1113 * 1113 :=
  ⟨4451, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1114 (ho : Odd 1114) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1114) ∣ p + 1 ∧ p < 1114 * 1114 :=
  absurd ho (by decide)
private theorem exists_1115 (ho : Odd 1115) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1115) ∣ p + 1 ∧ p < 1115 * 1115 :=
  ⟨6689, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1116 (ho : Odd 1116) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1116) ∣ p + 1 ∧ p < 1116 * 1116 :=
  absurd ho (by decide)
private theorem exists_1117 (ho : Odd 1117) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1117) ∣ p + 1 ∧ p < 1117 * 1117 :=
  ⟨6701, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1118 (ho : Odd 1118) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1118) ∣ p + 1 ∧ p < 1118 * 1118 :=
  absurd ho (by decide)
private theorem exists_1119 (ho : Odd 1119) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1119) ∣ p + 1 ∧ p < 1119 * 1119 :=
  ⟨2237, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1120 (ho : Odd 1120) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1120) ∣ p + 1 ∧ p < 1120 * 1120 :=
  absurd ho (by decide)
private theorem exists_1121 (ho : Odd 1121) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1121) ∣ p + 1 ∧ p < 1121 * 1121 :=
  ⟨4483, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1122 (ho : Odd 1122) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1122) ∣ p + 1 ∧ p < 1122 * 1122 :=
  absurd ho (by decide)
private theorem exists_1123 (ho : Odd 1123) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1123) ∣ p + 1 ∧ p < 1123 * 1123 :=
  ⟨6737, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1124 (ho : Odd 1124) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1124) ∣ p + 1 ∧ p < 1124 * 1124 :=
  absurd ho (by decide)
private theorem exists_1125 (ho : Odd 1125) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1125) ∣ p + 1 ∧ p < 1125 * 1125 :=
  ⟨8999, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1126 (ho : Odd 1126) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1126) ∣ p + 1 ∧ p < 1126 * 1126 :=
  absurd ho (by decide)
private theorem exists_1127 (ho : Odd 1127) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1127) ∣ p + 1 ∧ p < 1127 * 1127 :=
  ⟨4507, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1128 (ho : Odd 1128) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1128) ∣ p + 1 ∧ p < 1128 * 1128 :=
  absurd ho (by decide)
private theorem exists_1129 (ho : Odd 1129) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1129) ∣ p + 1 ∧ p < 1129 * 1129 :=
  ⟨42901, by norm_num, ⟨19, by norm_num⟩, by norm_num⟩
private theorem exists_1130 (ho : Odd 1130) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1130) ∣ p + 1 ∧ p < 1130 * 1130 :=
  absurd ho (by decide)
private theorem exists_1131 (ho : Odd 1131) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1131) ∣ p + 1 ∧ p < 1131 * 1131 :=
  ⟨4523, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1132 (ho : Odd 1132) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1132) ∣ p + 1 ∧ p < 1132 * 1132 :=
  absurd ho (by decide)
private theorem exists_1133 (ho : Odd 1133) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1133) ∣ p + 1 ∧ p < 1133 * 1133 :=
  ⟨11329, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1134 (ho : Odd 1134) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1134) ∣ p + 1 ∧ p < 1134 * 1134 :=
  absurd ho (by decide)
private theorem exists_1135 (ho : Odd 1135) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1135) ∣ p + 1 ∧ p < 1135 * 1135 :=
  ⟨2269, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1136 (ho : Odd 1136) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1136) ∣ p + 1 ∧ p < 1136 * 1136 :=
  absurd ho (by decide)
private theorem exists_1137 (ho : Odd 1137) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1137) ∣ p + 1 ∧ p < 1137 * 1137 :=
  ⟨2273, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1138 (ho : Odd 1138) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1138) ∣ p + 1 ∧ p < 1138 * 1138 :=
  absurd ho (by decide)
private theorem exists_1139 (ho : Odd 1139) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1139) ∣ p + 1 ∧ p < 1139 * 1139 :=
  ⟨6833, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1140 (ho : Odd 1140) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1140) ∣ p + 1 ∧ p < 1140 * 1140 :=
  absurd ho (by decide)
private theorem exists_1141 (ho : Odd 1141) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1141) ∣ p + 1 ∧ p < 1141 * 1141 :=
  ⟨2281, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1142 (ho : Odd 1142) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1142) ∣ p + 1 ∧ p < 1142 * 1142 :=
  absurd ho (by decide)
private theorem exists_1143 (ho : Odd 1143) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1143) ∣ p + 1 ∧ p < 1143 * 1143 :=
  ⟨6857, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1144 (ho : Odd 1144) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1144) ∣ p + 1 ∧ p < 1144 * 1144 :=
  absurd ho (by decide)
private theorem exists_1145 (ho : Odd 1145) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1145) ∣ p + 1 ∧ p < 1145 * 1145 :=
  ⟨6869, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1146 (ho : Odd 1146) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1146) ∣ p + 1 ∧ p < 1146 * 1146 :=
  absurd ho (by decide)
private theorem exists_1147 (ho : Odd 1147) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1147) ∣ p + 1 ∧ p < 1147 * 1147 :=
  ⟨2293, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1148 (ho : Odd 1148) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1148) ∣ p + 1 ∧ p < 1148 * 1148 :=
  absurd ho (by decide)
private theorem exists_1149 (ho : Odd 1149) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1149) ∣ p + 1 ∧ p < 1149 * 1149 :=
  ⟨2297, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1150 (ho : Odd 1150) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1150) ∣ p + 1 ∧ p < 1150 * 1150 :=
  absurd ho (by decide)
private theorem exists_1151 (ho : Odd 1151) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1151) ∣ p + 1 ∧ p < 1151 * 1151 :=
  ⟨4603, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_block_1002_1021 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1021) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1002 ho
  · exact exists_1003 ho
  · exact exists_1004 ho
  · exact exists_1005 ho
  · exact exists_1006 ho
  · exact exists_1007 ho
  · exact exists_1008 ho
  · exact exists_1009 ho
  · exact exists_1010 ho
  · exact exists_1011 ho
  · exact exists_1012 ho
  · exact exists_1013 ho
  · exact exists_1014 ho
  · exact exists_1015 ho
  · exact exists_1016 ho
  · exact exists_1017 ho
  · exact exists_1018 ho
  · exact exists_1019 ho
  · exact exists_1020 ho
  · exact exists_1021 ho
private theorem exists_block_1022_1041 (n : ℕ) (hlo : 1022 ≤ n) (hhi : n ≤ 1041) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1022 ho
  · exact exists_1023 ho
  · exact exists_1024 ho
  · exact exists_1025 ho
  · exact exists_1026 ho
  · exact exists_1027 ho
  · exact exists_1028 ho
  · exact exists_1029 ho
  · exact exists_1030 ho
  · exact exists_1031 ho
  · exact exists_1032 ho
  · exact exists_1033 ho
  · exact exists_1034 ho
  · exact exists_1035 ho
  · exact exists_1036 ho
  · exact exists_1037 ho
  · exact exists_1038 ho
  · exact exists_1039 ho
  · exact exists_1040 ho
  · exact exists_1041 ho
private theorem exists_block_1042_1061 (n : ℕ) (hlo : 1042 ≤ n) (hhi : n ≤ 1061) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1042 ho
  · exact exists_1043 ho
  · exact exists_1044 ho
  · exact exists_1045 ho
  · exact exists_1046 ho
  · exact exists_1047 ho
  · exact exists_1048 ho
  · exact exists_1049 ho
  · exact exists_1050 ho
  · exact exists_1051 ho
  · exact exists_1052 ho
  · exact exists_1053 ho
  · exact exists_1054 ho
  · exact exists_1055 ho
  · exact exists_1056 ho
  · exact exists_1057 ho
  · exact exists_1058 ho
  · exact exists_1059 ho
  · exact exists_1060 ho
  · exact exists_1061 ho
private theorem exists_block_1062_1081 (n : ℕ) (hlo : 1062 ≤ n) (hhi : n ≤ 1081) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1062 ho
  · exact exists_1063 ho
  · exact exists_1064 ho
  · exact exists_1065 ho
  · exact exists_1066 ho
  · exact exists_1067 ho
  · exact exists_1068 ho
  · exact exists_1069 ho
  · exact exists_1070 ho
  · exact exists_1071 ho
  · exact exists_1072 ho
  · exact exists_1073 ho
  · exact exists_1074 ho
  · exact exists_1075 ho
  · exact exists_1076 ho
  · exact exists_1077 ho
  · exact exists_1078 ho
  · exact exists_1079 ho
  · exact exists_1080 ho
  · exact exists_1081 ho
private theorem exists_block_1082_1101 (n : ℕ) (hlo : 1082 ≤ n) (hhi : n ≤ 1101) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1082 ho
  · exact exists_1083 ho
  · exact exists_1084 ho
  · exact exists_1085 ho
  · exact exists_1086 ho
  · exact exists_1087 ho
  · exact exists_1088 ho
  · exact exists_1089 ho
  · exact exists_1090 ho
  · exact exists_1091 ho
  · exact exists_1092 ho
  · exact exists_1093 ho
  · exact exists_1094 ho
  · exact exists_1095 ho
  · exact exists_1096 ho
  · exact exists_1097 ho
  · exact exists_1098 ho
  · exact exists_1099 ho
  · exact exists_1100 ho
  · exact exists_1101 ho
private theorem exists_block_1102_1121 (n : ℕ) (hlo : 1102 ≤ n) (hhi : n ≤ 1121) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1102 ho
  · exact exists_1103 ho
  · exact exists_1104 ho
  · exact exists_1105 ho
  · exact exists_1106 ho
  · exact exists_1107 ho
  · exact exists_1108 ho
  · exact exists_1109 ho
  · exact exists_1110 ho
  · exact exists_1111 ho
  · exact exists_1112 ho
  · exact exists_1113 ho
  · exact exists_1114 ho
  · exact exists_1115 ho
  · exact exists_1116 ho
  · exact exists_1117 ho
  · exact exists_1118 ho
  · exact exists_1119 ho
  · exact exists_1120 ho
  · exact exists_1121 ho
private theorem exists_block_1122_1141 (n : ℕ) (hlo : 1122 ≤ n) (hhi : n ≤ 1141) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1122 ho
  · exact exists_1123 ho
  · exact exists_1124 ho
  · exact exists_1125 ho
  · exact exists_1126 ho
  · exact exists_1127 ho
  · exact exists_1128 ho
  · exact exists_1129 ho
  · exact exists_1130 ho
  · exact exists_1131 ho
  · exact exists_1132 ho
  · exact exists_1133 ho
  · exact exists_1134 ho
  · exact exists_1135 ho
  · exact exists_1136 ho
  · exact exists_1137 ho
  · exact exists_1138 ho
  · exact exists_1139 ho
  · exact exists_1140 ho
  · exact exists_1141 ho
private theorem exists_block_1142_1151 (n : ℕ) (hlo : 1142 ≤ n) (hhi : n ≤ 1151) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1142 ho
  · exact exists_1143 ho
  · exact exists_1144 ho
  · exact exists_1145 ho
  · exact exists_1146 ho
  · exact exists_1147 ho
  · exact exists_1148 ho
  · exact exists_1149 ho
  · exact exists_1150 ho
  · exact exists_1151 ho

private theorem exists_of_range (n : ℕ) (hn : 1001 < n) (hN : n ≤ 1151) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 1022 with h1022 | h1022
  · exact exists_block_1002_1021 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1022) ho
  rcases Nat.lt_or_ge n 1042 with h1042 | h1042
  · exact exists_block_1022_1041 n h1022 (Nat.lt_succ_iff.mp h1042) ho
  rcases Nat.lt_or_ge n 1062 with h1062 | h1062
  · exact exists_block_1042_1061 n h1042 (Nat.lt_succ_iff.mp h1062) ho
  rcases Nat.lt_or_ge n 1082 with h1082 | h1082
  · exact exists_block_1062_1081 n h1062 (Nat.lt_succ_iff.mp h1082) ho
  rcases Nat.lt_or_ge n 1102 with h1102 | h1102
  · exact exists_block_1082_1101 n h1082 (Nat.lt_succ_iff.mp h1102) ho
  rcases Nat.lt_or_ge n 1122 with h1122 | h1122
  · exact exists_block_1102_1121 n h1102 (Nat.lt_succ_iff.mp h1122) ho
  rcases Nat.lt_or_ge n 1142 with h1142 | h1142
  · exact exists_block_1122_1141 n h1122 (Nat.lt_succ_iff.mp h1142) ho
  exact exists_block_1142_1151 n h1142 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → n ≤ 1151 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop :=
  ∀ n : ℕ, 1151 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2.H1 := by
  intro h1 h2 n hl ho
  rcases Nat.lt_or_ge 1151 n with h | h
  · exact h2 n h ho
  · exact h1 n hl h ho

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1
