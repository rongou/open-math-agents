import OMAReductions.R_oeis_a185145_R1_H2_R1
import Mathlib

/-
  Every n with 1000 < n ≤ 1150 has s with s ± 1 and ns ± 1 all prime.
  The leftover is every n > 1150.
-/

namespace OMA.R_oeis_a185145_R1_H2_R1_H2_R1

private theorem exists_1001 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1001 * s - 1).Prime ∧ (1001 * s + 1).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1002 * s - 1).Prime ∧ (1002 * s + 1).Prime :=
  ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1003 * s - 1).Prime ∧ (1003 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1004 * s - 1).Prime ∧ (1004 * s + 1).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1005 * s - 1).Prime ∧ (1005 * s + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1006 * s - 1).Prime ∧ (1006 * s + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1007 * s - 1).Prime ∧ (1007 * s + 1).Prime :=
  ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1008 * s - 1).Prime ∧ (1008 * s + 1).Prime :=
  ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1009 * s - 1).Prime ∧ (1009 * s + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1010 * s - 1).Prime ∧ (1010 * s + 1).Prime :=
  ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1011 * s - 1).Prime ∧ (1011 * s + 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1012 * s - 1).Prime ∧ (1012 * s + 1).Prime :=
  ⟨1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1013 * s - 1).Prime ∧ (1013 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1014 * s - 1).Prime ∧ (1014 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1015 * s - 1).Prime ∧ (1015 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1016 * s - 1).Prime ∧ (1016 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1017 * s - 1).Prime ∧ (1017 * s + 1).Prime :=
  ⟨1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1018 * s - 1).Prime ∧ (1018 * s + 1).Prime :=
  ⟨18540, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1019 * s - 1).Prime ∧ (1019 * s + 1).Prime :=
  ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1020 * s - 1).Prime ∧ (1020 * s + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1021 * s - 1).Prime ∧ (1021 * s + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1022 * s - 1).Prime ∧ (1022 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1023 * s - 1).Prime ∧ (1023 * s + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1024 * s - 1).Prime ∧ (1024 * s + 1).Prime :=
  ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1025 * s - 1).Prime ∧ (1025 * s + 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1026 * s - 1).Prime ∧ (1026 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1027 * s - 1).Prime ∧ (1027 * s + 1).Prime :=
  ⟨2310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1028 * s - 1).Prime ∧ (1028 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1029 * s - 1).Prime ∧ (1029 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1030 * s - 1).Prime ∧ (1030 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1031 * s - 1).Prime ∧ (1031 * s + 1).Prime :=
  ⟨828, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1032 * s - 1).Prime ∧ (1032 * s + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1033 * s - 1).Prime ∧ (1033 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1034 * s - 1).Prime ∧ (1034 * s + 1).Prime :=
  ⟨2112, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1035 * s - 1).Prime ∧ (1035 * s + 1).Prime :=
  ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1036 * s - 1).Prime ∧ (1036 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1037 * s - 1).Prime ∧ (1037 * s + 1).Prime :=
  ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1038 * s - 1).Prime ∧ (1038 * s + 1).Prime :=
  ⟨7350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1039 * s - 1).Prime ∧ (1039 * s + 1).Prime :=
  ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1040 * s - 1).Prime ∧ (1040 * s + 1).Prime :=
  ⟨1488, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1041 * s - 1).Prime ∧ (1041 * s + 1).Prime :=
  ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1042 * s - 1).Prime ∧ (1042 * s + 1).Prime :=
  ⟨1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1043 * s - 1).Prime ∧ (1043 * s + 1).Prime :=
  ⟨1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1044 * s - 1).Prime ∧ (1044 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1045 * s - 1).Prime ∧ (1045 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1046 * s - 1).Prime ∧ (1046 * s + 1).Prime :=
  ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1047 * s - 1).Prime ∧ (1047 * s + 1).Prime :=
  ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1048 * s - 1).Prime ∧ (1048 * s + 1).Prime :=
  ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1049 * s - 1).Prime ∧ (1049 * s + 1).Prime :=
  ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1050 * s - 1).Prime ∧ (1050 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1051 * s - 1).Prime ∧ (1051 * s + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1052 * s - 1).Prime ∧ (1052 * s + 1).Prime :=
  ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1053 * s - 1).Prime ∧ (1053 * s + 1).Prime :=
  ⟨1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1054 * s - 1).Prime ∧ (1054 * s + 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1055 * s - 1).Prime ∧ (1055 * s + 1).Prime :=
  ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1056 * s - 1).Prime ∧ (1056 * s + 1).Prime :=
  ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1057 * s - 1).Prime ∧ (1057 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1058 * s - 1).Prime ∧ (1058 * s + 1).Prime :=
  ⟨1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1059 * s - 1).Prime ∧ (1059 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1060 * s - 1).Prime ∧ (1060 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1061 * s - 1).Prime ∧ (1061 * s + 1).Prime :=
  ⟨822, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1062 * s - 1).Prime ∧ (1062 * s + 1).Prime :=
  ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1063 * s - 1).Prime ∧ (1063 * s + 1).Prime :=
  ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1064 * s - 1).Prime ∧ (1064 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1065 * s - 1).Prime ∧ (1065 * s + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1066 * s - 1).Prime ∧ (1066 * s + 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1067 * s - 1).Prime ∧ (1067 * s + 1).Prime :=
  ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1068 * s - 1).Prime ∧ (1068 * s + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1069 * s - 1).Prime ∧ (1069 * s + 1).Prime :=
  ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1070 * s - 1).Prime ∧ (1070 * s + 1).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1071 * s - 1).Prime ∧ (1071 * s + 1).Prime :=
  ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1072 * s - 1).Prime ∧ (1072 * s + 1).Prime :=
  ⟨2790, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1073 * s - 1).Prime ∧ (1073 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1074 * s - 1).Prime ∧ (1074 * s + 1).Prime :=
  ⟨1302, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1075 * s - 1).Prime ∧ (1075 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1076 * s - 1).Prime ∧ (1076 * s + 1).Prime :=
  ⟨462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1077 * s - 1).Prime ∧ (1077 * s + 1).Prime :=
  ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1078 * s - 1).Prime ∧ (1078 * s + 1).Prime :=
  ⟨1230, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1079 * s - 1).Prime ∧ (1079 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1080 * s - 1).Prime ∧ (1080 * s + 1).Prime :=
  ⟨282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1081 * s - 1).Prime ∧ (1081 * s + 1).Prime :=
  ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1082 * s - 1).Prime ∧ (1082 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1083 * s - 1).Prime ∧ (1083 * s + 1).Prime :=
  ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1084 * s - 1).Prime ∧ (1084 * s + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1085 * s - 1).Prime ∧ (1085 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1086 * s - 1).Prime ∧ (1086 * s + 1).Prime :=
  ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1087 * s - 1).Prime ∧ (1087 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1088 * s - 1).Prime ∧ (1088 * s + 1).Prime :=
  ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1089 * s - 1).Prime ∧ (1089 * s + 1).Prime :=
  ⟨228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1090 * s - 1).Prime ∧ (1090 * s + 1).Prime :=
  ⟨1608, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1091 * s - 1).Prime ∧ (1091 * s + 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1092 * s - 1).Prime ∧ (1092 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1093 * s - 1).Prime ∧ (1093 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1094 * s - 1).Prime ∧ (1094 * s + 1).Prime :=
  ⟨282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1095 * s - 1).Prime ∧ (1095 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1096 * s - 1).Prime ∧ (1096 * s + 1).Prime :=
  ⟨312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1097 * s - 1).Prime ∧ (1097 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1098 * s - 1).Prime ∧ (1098 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1099 * s - 1).Prime ∧ (1099 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1100 * s - 1).Prime ∧ (1100 * s + 1).Prime :=
  ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1101 * s - 1).Prime ∧ (1101 * s + 1).Prime :=
  ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1102 * s - 1).Prime ∧ (1102 * s + 1).Prime :=
  ⟨3000, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1103 * s - 1).Prime ∧ (1103 * s + 1).Prime :=
  ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1104 * s - 1).Prime ∧ (1104 * s + 1).Prime :=
  ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1105 * s - 1).Prime ∧ (1105 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1106 * s - 1).Prime ∧ (1106 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1107 * s - 1).Prime ∧ (1107 * s + 1).Prime :=
  ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1108 * s - 1).Prime ∧ (1108 * s + 1).Prime :=
  ⟨2730, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1109 * s - 1).Prime ∧ (1109 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1110 * s - 1).Prime ∧ (1110 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1111 * s - 1).Prime ∧ (1111 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1112 * s - 1).Prime ∧ (1112 * s + 1).Prime :=
  ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1113 * s - 1).Prime ∧ (1113 * s + 1).Prime :=
  ⟨2550, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1114 * s - 1).Prime ∧ (1114 * s + 1).Prime :=
  ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1115 * s - 1).Prime ∧ (1115 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1116 * s - 1).Prime ∧ (1116 * s + 1).Prime :=
  ⟨1998, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1117 * s - 1).Prime ∧ (1117 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1118 * s - 1).Prime ∧ (1118 * s + 1).Prime :=
  ⟨2130, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1119 * s - 1).Prime ∧ (1119 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1120 * s - 1).Prime ∧ (1120 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1121 * s - 1).Prime ∧ (1121 * s + 1).Prime :=
  ⟨228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1122 * s - 1).Prime ∧ (1122 * s + 1).Prime :=
  ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1123 * s - 1).Prime ∧ (1123 * s + 1).Prime :=
  ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1124 * s - 1).Prime ∧ (1124 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1125 * s - 1).Prime ∧ (1125 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1126 * s - 1).Prime ∧ (1126 * s + 1).Prime :=
  ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1127 * s - 1).Prime ∧ (1127 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1128 * s - 1).Prime ∧ (1128 * s + 1).Prime :=
  ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1129 * s - 1).Prime ∧ (1129 * s + 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1130 * s - 1).Prime ∧ (1130 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1131 * s - 1).Prime ∧ (1131 * s + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1132 * s - 1).Prime ∧ (1132 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1133 * s - 1).Prime ∧ (1133 * s + 1).Prime :=
  ⟨1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1134 * s - 1).Prime ∧ (1134 * s + 1).Prime :=
  ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1135 * s - 1).Prime ∧ (1135 * s + 1).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1136 * s - 1).Prime ∧ (1136 * s + 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1137 * s - 1).Prime ∧ (1137 * s + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1138 * s - 1).Prime ∧ (1138 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1139 * s - 1).Prime ∧ (1139 * s + 1).Prime :=
  ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1140 * s - 1).Prime ∧ (1140 * s + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1141 * s - 1).Prime ∧ (1141 * s + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1142 * s - 1).Prime ∧ (1142 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1143 * s - 1).Prime ∧ (1143 * s + 1).Prime :=
  ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1144 * s - 1).Prime ∧ (1144 * s + 1).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1145 * s - 1).Prime ∧ (1145 * s + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1146 * s - 1).Prime ∧ (1146 * s + 1).Prime :=
  ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1147 * s - 1).Prime ∧ (1147 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1148 * s - 1).Prime ∧ (1148 * s + 1).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1149 * s - 1).Prime ∧ (1149 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1150 * s - 1).Prime ∧ (1150 * s + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1001_1020 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1020) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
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
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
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
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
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
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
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
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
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
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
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
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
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
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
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
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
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
  ∀ n : ℕ, 1000 < n → n ≤ 1150 → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1150 < n → 1 ≤ n → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a185145_R1_H2_R1.H2 := by
  intro h1 h2 n hl h1n
  rcases Nat.lt_or_ge 1150 n with h | h
  · exact h2 n h h1n
  · exact h1 n hl h

end OMA.R_oeis_a185145_R1_H2_R1_H2_R1
