import OMAReductions.R_mse_5099977_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1150 has 1 ≤ k ≤ n with n + k and nk + 1 prime.
  The leftover is every n > 1150.
-/

namespace OMA.R_mse_5099977_R1_H2_R1

private theorem exists_1001 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1001 ∧ (1001 + k).Prime ∧ (1001 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1002 ∧ (1002 + k).Prime ∧ (1002 * k + 1).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1003 ∧ (1003 + k).Prime ∧ (1003 * k + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1004 ∧ (1004 + k).Prime ∧ (1004 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1005 ∧ (1005 + k).Prime ∧ (1005 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1006 ∧ (1006 + k).Prime ∧ (1006 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1007 ∧ (1007 + k).Prime ∧ (1007 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1008 ∧ (1008 + k).Prime ∧ (1008 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1009 ∧ (1009 + k).Prime ∧ (1009 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1010 ∧ (1010 + k).Prime ∧ (1010 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1011 ∧ (1011 + k).Prime ∧ (1011 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1012 ∧ (1012 + k).Prime ∧ (1012 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1013 ∧ (1013 + k).Prime ∧ (1013 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1014 ∧ (1014 + k).Prime ∧ (1014 * k + 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1015 ∧ (1015 + k).Prime ∧ (1015 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1016 ∧ (1016 + k).Prime ∧ (1016 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1017 ∧ (1017 + k).Prime ∧ (1017 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1018 ∧ (1018 + k).Prime ∧ (1018 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1019 ∧ (1019 + k).Prime ∧ (1019 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1020 ∧ (1020 + k).Prime ∧ (1020 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1021 ∧ (1021 + k).Prime ∧ (1021 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1022 ∧ (1022 + k).Prime ∧ (1022 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1023 ∧ (1023 + k).Prime ∧ (1023 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1024 ∧ (1024 + k).Prime ∧ (1024 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1025 ∧ (1025 + k).Prime ∧ (1025 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1026 ∧ (1026 + k).Prime ∧ (1026 * k + 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1027 ∧ (1027 + k).Prime ∧ (1027 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1028 ∧ (1028 + k).Prime ∧ (1028 * k + 1).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1029 ∧ (1029 + k).Prime ∧ (1029 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1030 ∧ (1030 + k).Prime ∧ (1030 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1031 ∧ (1031 + k).Prime ∧ (1031 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1032 ∧ (1032 + k).Prime ∧ (1032 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1033 ∧ (1033 + k).Prime ∧ (1033 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1034 ∧ (1034 + k).Prime ∧ (1034 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1035 ∧ (1035 + k).Prime ∧ (1035 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1036 ∧ (1036 + k).Prime ∧ (1036 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1037 ∧ (1037 + k).Prime ∧ (1037 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1038 ∧ (1038 + k).Prime ∧ (1038 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1039 ∧ (1039 + k).Prime ∧ (1039 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1040 ∧ (1040 + k).Prime ∧ (1040 * k + 1).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1041 ∧ (1041 + k).Prime ∧ (1041 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1042 ∧ (1042 + k).Prime ∧ (1042 * k + 1).Prime :=
  ⟨49, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1043 ∧ (1043 + k).Prime ∧ (1043 * k + 1).Prime :=
  ⟨44, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1044 ∧ (1044 + k).Prime ∧ (1044 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1045 ∧ (1045 + k).Prime ∧ (1045 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1046 ∧ (1046 + k).Prime ∧ (1046 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1047 ∧ (1047 + k).Prime ∧ (1047 * k + 1).Prime :=
  ⟨46, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1048 ∧ (1048 + k).Prime ∧ (1048 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1049 ∧ (1049 + k).Prime ∧ (1049 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1050 ∧ (1050 + k).Prime ∧ (1050 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1051 ∧ (1051 + k).Prime ∧ (1051 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1052 ∧ (1052 + k).Prime ∧ (1052 * k + 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1053 ∧ (1053 + k).Prime ∧ (1053 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1054 ∧ (1054 + k).Prime ∧ (1054 * k + 1).Prime :=
  ⟨49, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1055 ∧ (1055 + k).Prime ∧ (1055 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1056 ∧ (1056 + k).Prime ∧ (1056 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1057 ∧ (1057 + k).Prime ∧ (1057 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1058 ∧ (1058 + k).Prime ∧ (1058 * k + 1).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1059 ∧ (1059 + k).Prime ∧ (1059 * k + 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1060 ∧ (1060 + k).Prime ∧ (1060 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1061 ∧ (1061 + k).Prime ∧ (1061 * k + 1).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1062 ∧ (1062 + k).Prime ∧ (1062 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1063 ∧ (1063 + k).Prime ∧ (1063 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1064 ∧ (1064 + k).Prime ∧ (1064 * k + 1).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1065 ∧ (1065 + k).Prime ∧ (1065 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1066 ∧ (1066 + k).Prime ∧ (1066 * k + 1).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1067 ∧ (1067 + k).Prime ∧ (1067 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1068 ∧ (1068 + k).Prime ∧ (1068 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1069 ∧ (1069 + k).Prime ∧ (1069 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1070 ∧ (1070 + k).Prime ∧ (1070 * k + 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1071 ∧ (1071 + k).Prime ∧ (1071 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1072 ∧ (1072 + k).Prime ∧ (1072 * k + 1).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1073 ∧ (1073 + k).Prime ∧ (1073 * k + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1074 ∧ (1074 + k).Prime ∧ (1074 * k + 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1075 ∧ (1075 + k).Prime ∧ (1075 * k + 1).Prime :=
  ⟨34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1076 ∧ (1076 + k).Prime ∧ (1076 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1077 ∧ (1077 + k).Prime ∧ (1077 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1078 ∧ (1078 + k).Prime ∧ (1078 * k + 1).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1079 ∧ (1079 + k).Prime ∧ (1079 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1080 ∧ (1080 + k).Prime ∧ (1080 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1081 ∧ (1081 + k).Prime ∧ (1081 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1082 ∧ (1082 + k).Prime ∧ (1082 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1083 ∧ (1083 + k).Prime ∧ (1083 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1084 ∧ (1084 + k).Prime ∧ (1084 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1085 ∧ (1085 + k).Prime ∧ (1085 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1086 ∧ (1086 + k).Prime ∧ (1086 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1087 ∧ (1087 + k).Prime ∧ (1087 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1088 ∧ (1088 + k).Prime ∧ (1088 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1089 ∧ (1089 + k).Prime ∧ (1089 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1090 ∧ (1090 + k).Prime ∧ (1090 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1091 ∧ (1091 + k).Prime ∧ (1091 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1092 ∧ (1092 + k).Prime ∧ (1092 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1093 ∧ (1093 + k).Prime ∧ (1093 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1094 ∧ (1094 + k).Prime ∧ (1094 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1095 ∧ (1095 + k).Prime ∧ (1095 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1096 ∧ (1096 + k).Prime ∧ (1096 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1097 ∧ (1097 + k).Prime ∧ (1097 * k + 1).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1098 ∧ (1098 + k).Prime ∧ (1098 * k + 1).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1099 ∧ (1099 + k).Prime ∧ (1099 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1100 ∧ (1100 + k).Prime ∧ (1100 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1101 ∧ (1101 + k).Prime ∧ (1101 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1102 ∧ (1102 + k).Prime ∧ (1102 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1103 ∧ (1103 + k).Prime ∧ (1103 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1104 ∧ (1104 + k).Prime ∧ (1104 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1105 ∧ (1105 + k).Prime ∧ (1105 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1106 ∧ (1106 + k).Prime ∧ (1106 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1107 ∧ (1107 + k).Prime ∧ (1107 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1108 ∧ (1108 + k).Prime ∧ (1108 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1109 ∧ (1109 + k).Prime ∧ (1109 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1110 ∧ (1110 + k).Prime ∧ (1110 * k + 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1111 ∧ (1111 + k).Prime ∧ (1111 * k + 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1112 ∧ (1112 + k).Prime ∧ (1112 * k + 1).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1113 ∧ (1113 + k).Prime ∧ (1113 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1114 ∧ (1114 + k).Prime ∧ (1114 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1115 ∧ (1115 + k).Prime ∧ (1115 * k + 1).Prime :=
  ⟨86, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1116 ∧ (1116 + k).Prime ∧ (1116 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1117 ∧ (1117 + k).Prime ∧ (1117 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1118 ∧ (1118 + k).Prime ∧ (1118 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1119 ∧ (1119 + k).Prime ∧ (1119 * k + 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1120 ∧ (1120 + k).Prime ∧ (1120 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1121 ∧ (1121 + k).Prime ∧ (1121 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1122 ∧ (1122 + k).Prime ∧ (1122 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1123 ∧ (1123 + k).Prime ∧ (1123 * k + 1).Prime :=
  ⟨94, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1124 ∧ (1124 + k).Prime ∧ (1124 * k + 1).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1125 ∧ (1125 + k).Prime ∧ (1125 * k + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1126 ∧ (1126 + k).Prime ∧ (1126 * k + 1).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1127 ∧ (1127 + k).Prime ∧ (1127 * k + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1128 ∧ (1128 + k).Prime ∧ (1128 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1129 ∧ (1129 + k).Prime ∧ (1129 * k + 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1130 ∧ (1130 + k).Prime ∧ (1130 * k + 1).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1131 ∧ (1131 + k).Prime ∧ (1131 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1132 ∧ (1132 + k).Prime ∧ (1132 * k + 1).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1133 ∧ (1133 + k).Prime ∧ (1133 * k + 1).Prime :=
  ⟨80, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1134 ∧ (1134 + k).Prime ∧ (1134 * k + 1).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1135 ∧ (1135 + k).Prime ∧ (1135 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1136 ∧ (1136 + k).Prime ∧ (1136 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1137 ∧ (1137 + k).Prime ∧ (1137 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1138 ∧ (1138 + k).Prime ∧ (1138 * k + 1).Prime :=
  ⟨49, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1139 ∧ (1139 + k).Prime ∧ (1139 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1140 ∧ (1140 + k).Prime ∧ (1140 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1141 ∧ (1141 + k).Prime ∧ (1141 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1142 ∧ (1142 + k).Prime ∧ (1142 * k + 1).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1143 ∧ (1143 + k).Prime ∧ (1143 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1144 ∧ (1144 + k).Prime ∧ (1144 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1145 ∧ (1145 + k).Prime ∧ (1145 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1146 ∧ (1146 + k).Prime ∧ (1146 * k + 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1147 ∧ (1147 + k).Prime ∧ (1147 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1148 ∧ (1148 + k).Prime ∧ (1148 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1149 ∧ (1149 + k).Prime ∧ (1149 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1150 ∧ (1150 + k).Prime ∧ (1150 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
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
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_mse_5099977_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_mse_5099977_R1_H2_R1
