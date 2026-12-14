import OMAReductions.R_oeis_a245203_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1150 has k ≤ n with 4(n - k) + 3 and 4(n + k) + 3 prime.
  The leftover is every n > 1150.
-/

namespace OMA.R_oeis_a245203_R1_H2_R1

private theorem exists_1001 : ∃ k : ℕ, k ≤ 1001 ∧ (4 * (1001 - k) + 3).Prime ∧ (4 * (1001 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ k : ℕ, k ≤ 1002 ∧ (4 * (1002 - k) + 3).Prime ∧ (4 * (1002 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ k : ℕ, k ≤ 1003 ∧ (4 * (1003 - k) + 3).Prime ∧ (4 * (1003 + k) + 3).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ k : ℕ, k ≤ 1004 ∧ (4 * (1004 - k) + 3).Prime ∧ (4 * (1004 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ k : ℕ, k ≤ 1005 ∧ (4 * (1005 - k) + 3).Prime ∧ (4 * (1005 + k) + 3).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ k : ℕ, k ≤ 1006 ∧ (4 * (1006 - k) + 3).Prime ∧ (4 * (1006 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ k : ℕ, k ≤ 1007 ∧ (4 * (1007 - k) + 3).Prime ∧ (4 * (1007 + k) + 3).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ k : ℕ, k ≤ 1008 ∧ (4 * (1008 - k) + 3).Prime ∧ (4 * (1008 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ k : ℕ, k ≤ 1009 ∧ (4 * (1009 - k) + 3).Prime ∧ (4 * (1009 + k) + 3).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ k : ℕ, k ≤ 1010 ∧ (4 * (1010 - k) + 3).Prime ∧ (4 * (1010 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ k : ℕ, k ≤ 1011 ∧ (4 * (1011 - k) + 3).Prime ∧ (4 * (1011 + k) + 3).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ k : ℕ, k ≤ 1012 ∧ (4 * (1012 - k) + 3).Prime ∧ (4 * (1012 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ k : ℕ, k ≤ 1013 ∧ (4 * (1013 - k) + 3).Prime ∧ (4 * (1013 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ k : ℕ, k ≤ 1014 ∧ (4 * (1014 - k) + 3).Prime ∧ (4 * (1014 + k) + 3).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ k : ℕ, k ≤ 1015 ∧ (4 * (1015 - k) + 3).Prime ∧ (4 * (1015 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ k : ℕ, k ≤ 1016 ∧ (4 * (1016 - k) + 3).Prime ∧ (4 * (1016 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ k : ℕ, k ≤ 1017 ∧ (4 * (1017 - k) + 3).Prime ∧ (4 * (1017 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ k : ℕ, k ≤ 1018 ∧ (4 * (1018 - k) + 3).Prime ∧ (4 * (1018 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ k : ℕ, k ≤ 1019 ∧ (4 * (1019 - k) + 3).Prime ∧ (4 * (1019 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ k : ℕ, k ≤ 1020 ∧ (4 * (1020 - k) + 3).Prime ∧ (4 * (1020 + k) + 3).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ k : ℕ, k ≤ 1021 ∧ (4 * (1021 - k) + 3).Prime ∧ (4 * (1021 + k) + 3).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ k : ℕ, k ≤ 1022 ∧ (4 * (1022 - k) + 3).Prime ∧ (4 * (1022 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ k : ℕ, k ≤ 1023 ∧ (4 * (1023 - k) + 3).Prime ∧ (4 * (1023 + k) + 3).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ k : ℕ, k ≤ 1024 ∧ (4 * (1024 - k) + 3).Prime ∧ (4 * (1024 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ k : ℕ, k ≤ 1025 ∧ (4 * (1025 - k) + 3).Prime ∧ (4 * (1025 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ k : ℕ, k ≤ 1026 ∧ (4 * (1026 - k) + 3).Prime ∧ (4 * (1026 + k) + 3).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ k : ℕ, k ≤ 1027 ∧ (4 * (1027 - k) + 3).Prime ∧ (4 * (1027 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ k : ℕ, k ≤ 1028 ∧ (4 * (1028 - k) + 3).Prime ∧ (4 * (1028 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ k : ℕ, k ≤ 1029 ∧ (4 * (1029 - k) + 3).Prime ∧ (4 * (1029 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ k : ℕ, k ≤ 1030 ∧ (4 * (1030 - k) + 3).Prime ∧ (4 * (1030 + k) + 3).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ k : ℕ, k ≤ 1031 ∧ (4 * (1031 - k) + 3).Prime ∧ (4 * (1031 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ k : ℕ, k ≤ 1032 ∧ (4 * (1032 - k) + 3).Prime ∧ (4 * (1032 + k) + 3).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ k : ℕ, k ≤ 1033 ∧ (4 * (1033 - k) + 3).Prime ∧ (4 * (1033 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ k : ℕ, k ≤ 1034 ∧ (4 * (1034 - k) + 3).Prime ∧ (4 * (1034 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ k : ℕ, k ≤ 1035 ∧ (4 * (1035 - k) + 3).Prime ∧ (4 * (1035 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ k : ℕ, k ≤ 1036 ∧ (4 * (1036 - k) + 3).Prime ∧ (4 * (1036 + k) + 3).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ k : ℕ, k ≤ 1037 ∧ (4 * (1037 - k) + 3).Prime ∧ (4 * (1037 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ k : ℕ, k ≤ 1038 ∧ (4 * (1038 - k) + 3).Prime ∧ (4 * (1038 + k) + 3).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ k : ℕ, k ≤ 1039 ∧ (4 * (1039 - k) + 3).Prime ∧ (4 * (1039 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ k : ℕ, k ≤ 1040 ∧ (4 * (1040 - k) + 3).Prime ∧ (4 * (1040 + k) + 3).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ k : ℕ, k ≤ 1041 ∧ (4 * (1041 - k) + 3).Prime ∧ (4 * (1041 + k) + 3).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ k : ℕ, k ≤ 1042 ∧ (4 * (1042 - k) + 3).Prime ∧ (4 * (1042 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ k : ℕ, k ≤ 1043 ∧ (4 * (1043 - k) + 3).Prime ∧ (4 * (1043 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ k : ℕ, k ≤ 1044 ∧ (4 * (1044 - k) + 3).Prime ∧ (4 * (1044 + k) + 3).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ k : ℕ, k ≤ 1045 ∧ (4 * (1045 - k) + 3).Prime ∧ (4 * (1045 + k) + 3).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ k : ℕ, k ≤ 1046 ∧ (4 * (1046 - k) + 3).Prime ∧ (4 * (1046 + k) + 3).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ k : ℕ, k ≤ 1047 ∧ (4 * (1047 - k) + 3).Prime ∧ (4 * (1047 + k) + 3).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ k : ℕ, k ≤ 1048 ∧ (4 * (1048 - k) + 3).Prime ∧ (4 * (1048 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ k : ℕ, k ≤ 1049 ∧ (4 * (1049 - k) + 3).Prime ∧ (4 * (1049 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ k : ℕ, k ≤ 1050 ∧ (4 * (1050 - k) + 3).Prime ∧ (4 * (1050 + k) + 3).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ k : ℕ, k ≤ 1051 ∧ (4 * (1051 - k) + 3).Prime ∧ (4 * (1051 + k) + 3).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ k : ℕ, k ≤ 1052 ∧ (4 * (1052 - k) + 3).Prime ∧ (4 * (1052 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ k : ℕ, k ≤ 1053 ∧ (4 * (1053 - k) + 3).Prime ∧ (4 * (1053 + k) + 3).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ k : ℕ, k ≤ 1054 ∧ (4 * (1054 - k) + 3).Prime ∧ (4 * (1054 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ k : ℕ, k ≤ 1055 ∧ (4 * (1055 - k) + 3).Prime ∧ (4 * (1055 + k) + 3).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ k : ℕ, k ≤ 1056 ∧ (4 * (1056 - k) + 3).Prime ∧ (4 * (1056 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ k : ℕ, k ≤ 1057 ∧ (4 * (1057 - k) + 3).Prime ∧ (4 * (1057 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ k : ℕ, k ≤ 1058 ∧ (4 * (1058 - k) + 3).Prime ∧ (4 * (1058 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ k : ℕ, k ≤ 1059 ∧ (4 * (1059 - k) + 3).Prime ∧ (4 * (1059 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ k : ℕ, k ≤ 1060 ∧ (4 * (1060 - k) + 3).Prime ∧ (4 * (1060 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ k : ℕ, k ≤ 1061 ∧ (4 * (1061 - k) + 3).Prime ∧ (4 * (1061 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ k : ℕ, k ≤ 1062 ∧ (4 * (1062 - k) + 3).Prime ∧ (4 * (1062 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ k : ℕ, k ≤ 1063 ∧ (4 * (1063 - k) + 3).Prime ∧ (4 * (1063 + k) + 3).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ k : ℕ, k ≤ 1064 ∧ (4 * (1064 - k) + 3).Prime ∧ (4 * (1064 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ k : ℕ, k ≤ 1065 ∧ (4 * (1065 - k) + 3).Prime ∧ (4 * (1065 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ k : ℕ, k ≤ 1066 ∧ (4 * (1066 - k) + 3).Prime ∧ (4 * (1066 + k) + 3).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ k : ℕ, k ≤ 1067 ∧ (4 * (1067 - k) + 3).Prime ∧ (4 * (1067 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ k : ℕ, k ≤ 1068 ∧ (4 * (1068 - k) + 3).Prime ∧ (4 * (1068 + k) + 3).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ k : ℕ, k ≤ 1069 ∧ (4 * (1069 - k) + 3).Prime ∧ (4 * (1069 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ k : ℕ, k ≤ 1070 ∧ (4 * (1070 - k) + 3).Prime ∧ (4 * (1070 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ k : ℕ, k ≤ 1071 ∧ (4 * (1071 - k) + 3).Prime ∧ (4 * (1071 + k) + 3).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ k : ℕ, k ≤ 1072 ∧ (4 * (1072 - k) + 3).Prime ∧ (4 * (1072 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ k : ℕ, k ≤ 1073 ∧ (4 * (1073 - k) + 3).Prime ∧ (4 * (1073 + k) + 3).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ k : ℕ, k ≤ 1074 ∧ (4 * (1074 - k) + 3).Prime ∧ (4 * (1074 + k) + 3).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ k : ℕ, k ≤ 1075 ∧ (4 * (1075 - k) + 3).Prime ∧ (4 * (1075 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ k : ℕ, k ≤ 1076 ∧ (4 * (1076 - k) + 3).Prime ∧ (4 * (1076 + k) + 3).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ k : ℕ, k ≤ 1077 ∧ (4 * (1077 - k) + 3).Prime ∧ (4 * (1077 + k) + 3).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ k : ℕ, k ≤ 1078 ∧ (4 * (1078 - k) + 3).Prime ∧ (4 * (1078 + k) + 3).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ k : ℕ, k ≤ 1079 ∧ (4 * (1079 - k) + 3).Prime ∧ (4 * (1079 + k) + 3).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ k : ℕ, k ≤ 1080 ∧ (4 * (1080 - k) + 3).Prime ∧ (4 * (1080 + k) + 3).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ k : ℕ, k ≤ 1081 ∧ (4 * (1081 - k) + 3).Prime ∧ (4 * (1081 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ k : ℕ, k ≤ 1082 ∧ (4 * (1082 - k) + 3).Prime ∧ (4 * (1082 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ k : ℕ, k ≤ 1083 ∧ (4 * (1083 - k) + 3).Prime ∧ (4 * (1083 + k) + 3).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ k : ℕ, k ≤ 1084 ∧ (4 * (1084 - k) + 3).Prime ∧ (4 * (1084 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ k : ℕ, k ≤ 1085 ∧ (4 * (1085 - k) + 3).Prime ∧ (4 * (1085 + k) + 3).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ k : ℕ, k ≤ 1086 ∧ (4 * (1086 - k) + 3).Prime ∧ (4 * (1086 + k) + 3).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ k : ℕ, k ≤ 1087 ∧ (4 * (1087 - k) + 3).Prime ∧ (4 * (1087 + k) + 3).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ k : ℕ, k ≤ 1088 ∧ (4 * (1088 - k) + 3).Prime ∧ (4 * (1088 + k) + 3).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ k : ℕ, k ≤ 1089 ∧ (4 * (1089 - k) + 3).Prime ∧ (4 * (1089 + k) + 3).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ k : ℕ, k ≤ 1090 ∧ (4 * (1090 - k) + 3).Prime ∧ (4 * (1090 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ k : ℕ, k ≤ 1091 ∧ (4 * (1091 - k) + 3).Prime ∧ (4 * (1091 + k) + 3).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ k : ℕ, k ≤ 1092 ∧ (4 * (1092 - k) + 3).Prime ∧ (4 * (1092 + k) + 3).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ k : ℕ, k ≤ 1093 ∧ (4 * (1093 - k) + 3).Prime ∧ (4 * (1093 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ k : ℕ, k ≤ 1094 ∧ (4 * (1094 - k) + 3).Prime ∧ (4 * (1094 + k) + 3).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ k : ℕ, k ≤ 1095 ∧ (4 * (1095 - k) + 3).Prime ∧ (4 * (1095 + k) + 3).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ k : ℕ, k ≤ 1096 ∧ (4 * (1096 - k) + 3).Prime ∧ (4 * (1096 + k) + 3).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ k : ℕ, k ≤ 1097 ∧ (4 * (1097 - k) + 3).Prime ∧ (4 * (1097 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ k : ℕ, k ≤ 1098 ∧ (4 * (1098 - k) + 3).Prime ∧ (4 * (1098 + k) + 3).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ k : ℕ, k ≤ 1099 ∧ (4 * (1099 - k) + 3).Prime ∧ (4 * (1099 + k) + 3).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ k : ℕ, k ≤ 1100 ∧ (4 * (1100 - k) + 3).Prime ∧ (4 * (1100 + k) + 3).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ k : ℕ, k ≤ 1101 ∧ (4 * (1101 - k) + 3).Prime ∧ (4 * (1101 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ k : ℕ, k ≤ 1102 ∧ (4 * (1102 - k) + 3).Prime ∧ (4 * (1102 + k) + 3).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ k : ℕ, k ≤ 1103 ∧ (4 * (1103 - k) + 3).Prime ∧ (4 * (1103 + k) + 3).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ k : ℕ, k ≤ 1104 ∧ (4 * (1104 - k) + 3).Prime ∧ (4 * (1104 + k) + 3).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ k : ℕ, k ≤ 1105 ∧ (4 * (1105 - k) + 3).Prime ∧ (4 * (1105 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ k : ℕ, k ≤ 1106 ∧ (4 * (1106 - k) + 3).Prime ∧ (4 * (1106 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ k : ℕ, k ≤ 1107 ∧ (4 * (1107 - k) + 3).Prime ∧ (4 * (1107 + k) + 3).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ k : ℕ, k ≤ 1108 ∧ (4 * (1108 - k) + 3).Prime ∧ (4 * (1108 + k) + 3).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ k : ℕ, k ≤ 1109 ∧ (4 * (1109 - k) + 3).Prime ∧ (4 * (1109 + k) + 3).Prime :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ k : ℕ, k ≤ 1110 ∧ (4 * (1110 - k) + 3).Prime ∧ (4 * (1110 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ k : ℕ, k ≤ 1111 ∧ (4 * (1111 - k) + 3).Prime ∧ (4 * (1111 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ k : ℕ, k ≤ 1112 ∧ (4 * (1112 - k) + 3).Prime ∧ (4 * (1112 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ k : ℕ, k ≤ 1113 ∧ (4 * (1113 - k) + 3).Prime ∧ (4 * (1113 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ k : ℕ, k ≤ 1114 ∧ (4 * (1114 - k) + 3).Prime ∧ (4 * (1114 + k) + 3).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ k : ℕ, k ≤ 1115 ∧ (4 * (1115 - k) + 3).Prime ∧ (4 * (1115 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ k : ℕ, k ≤ 1116 ∧ (4 * (1116 - k) + 3).Prime ∧ (4 * (1116 + k) + 3).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ k : ℕ, k ≤ 1117 ∧ (4 * (1117 - k) + 3).Prime ∧ (4 * (1117 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ k : ℕ, k ≤ 1118 ∧ (4 * (1118 - k) + 3).Prime ∧ (4 * (1118 + k) + 3).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ k : ℕ, k ≤ 1119 ∧ (4 * (1119 - k) + 3).Prime ∧ (4 * (1119 + k) + 3).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ k : ℕ, k ≤ 1120 ∧ (4 * (1120 - k) + 3).Prime ∧ (4 * (1120 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ k : ℕ, k ≤ 1121 ∧ (4 * (1121 - k) + 3).Prime ∧ (4 * (1121 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ k : ℕ, k ≤ 1122 ∧ (4 * (1122 - k) + 3).Prime ∧ (4 * (1122 + k) + 3).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ k : ℕ, k ≤ 1123 ∧ (4 * (1123 - k) + 3).Prime ∧ (4 * (1123 + k) + 3).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ k : ℕ, k ≤ 1124 ∧ (4 * (1124 - k) + 3).Prime ∧ (4 * (1124 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ k : ℕ, k ≤ 1125 ∧ (4 * (1125 - k) + 3).Prime ∧ (4 * (1125 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ k : ℕ, k ≤ 1126 ∧ (4 * (1126 - k) + 3).Prime ∧ (4 * (1126 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ k : ℕ, k ≤ 1127 ∧ (4 * (1127 - k) + 3).Prime ∧ (4 * (1127 + k) + 3).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ k : ℕ, k ≤ 1128 ∧ (4 * (1128 - k) + 3).Prime ∧ (4 * (1128 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ k : ℕ, k ≤ 1129 ∧ (4 * (1129 - k) + 3).Prime ∧ (4 * (1129 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ k : ℕ, k ≤ 1130 ∧ (4 * (1130 - k) + 3).Prime ∧ (4 * (1130 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ k : ℕ, k ≤ 1131 ∧ (4 * (1131 - k) + 3).Prime ∧ (4 * (1131 + k) + 3).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ k : ℕ, k ≤ 1132 ∧ (4 * (1132 - k) + 3).Prime ∧ (4 * (1132 + k) + 3).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ k : ℕ, k ≤ 1133 ∧ (4 * (1133 - k) + 3).Prime ∧ (4 * (1133 + k) + 3).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ k : ℕ, k ≤ 1134 ∧ (4 * (1134 - k) + 3).Prime ∧ (4 * (1134 + k) + 3).Prime :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ k : ℕ, k ≤ 1135 ∧ (4 * (1135 - k) + 3).Prime ∧ (4 * (1135 + k) + 3).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ k : ℕ, k ≤ 1136 ∧ (4 * (1136 - k) + 3).Prime ∧ (4 * (1136 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ k : ℕ, k ≤ 1137 ∧ (4 * (1137 - k) + 3).Prime ∧ (4 * (1137 + k) + 3).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ k : ℕ, k ≤ 1138 ∧ (4 * (1138 - k) + 3).Prime ∧ (4 * (1138 + k) + 3).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ k : ℕ, k ≤ 1139 ∧ (4 * (1139 - k) + 3).Prime ∧ (4 * (1139 + k) + 3).Prime :=
  ⟨120, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ k : ℕ, k ≤ 1140 ∧ (4 * (1140 - k) + 3).Prime ∧ (4 * (1140 + k) + 3).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ k : ℕ, k ≤ 1141 ∧ (4 * (1141 - k) + 3).Prime ∧ (4 * (1141 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ k : ℕ, k ≤ 1142 ∧ (4 * (1142 - k) + 3).Prime ∧ (4 * (1142 + k) + 3).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ k : ℕ, k ≤ 1143 ∧ (4 * (1143 - k) + 3).Prime ∧ (4 * (1143 + k) + 3).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ k : ℕ, k ≤ 1144 ∧ (4 * (1144 - k) + 3).Prime ∧ (4 * (1144 + k) + 3).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ k : ℕ, k ≤ 1145 ∧ (4 * (1145 - k) + 3).Prime ∧ (4 * (1145 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ k : ℕ, k ≤ 1146 ∧ (4 * (1146 - k) + 3).Prime ∧ (4 * (1146 + k) + 3).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ k : ℕ, k ≤ 1147 ∧ (4 * (1147 - k) + 3).Prime ∧ (4 * (1147 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ k : ℕ, k ≤ 1148 ∧ (4 * (1148 - k) + 3).Prime ∧ (4 * (1148 + k) + 3).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ k : ℕ, k ≤ 1149 ∧ (4 * (1149 - k) + 3).Prime ∧ (4 * (1149 + k) + 3).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ k : ℕ, k ≤ 1150 ∧ (4 * (1150 - k) + 3).Prime ∧ (4 * (1150 + k) + 3).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
    ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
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
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a245203_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a245203_R1_H2_R1
