import OMAReductions.R_oeis_a306400_R1
import Mathlib

/-
  Every prime p ≡ 5 mod 6 with 1000 < p ≤ 1150 has a prime q with p + q^2 - 1 and p + q^2 + 1 prime.
  The leftover is every such p > 1150.
-/

namespace OMA.R_oeis_a306400_R1_H2_R1

private theorem exists_1001 (hp : Nat.Prime 1001) (hm : 1001 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1001 + q ^ 2 - 1) ∧ Nat.Prime (1001 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1002 (hp : Nat.Prime 1002) (hm : 1002 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1002 + q ^ 2 - 1) ∧ Nat.Prime (1002 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1003 (hp : Nat.Prime 1003) (hm : 1003 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1003 + q ^ 2 - 1) ∧ Nat.Prime (1003 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1004 (hp : Nat.Prime 1004) (hm : 1004 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1004 + q ^ 2 - 1) ∧ Nat.Prime (1004 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1005 (hp : Nat.Prime 1005) (hm : 1005 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1005 + q ^ 2 - 1) ∧ Nat.Prime (1005 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1006 (hp : Nat.Prime 1006) (hm : 1006 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1006 + q ^ 2 - 1) ∧ Nat.Prime (1006 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1007 (hp : Nat.Prime 1007) (hm : 1007 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1007 + q ^ 2 - 1) ∧ Nat.Prime (1007 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1008 (hp : Nat.Prime 1008) (hm : 1008 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1008 + q ^ 2 - 1) ∧ Nat.Prime (1008 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1009 (hp : Nat.Prime 1009) (hm : 1009 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1009 + q ^ 2 - 1) ∧ Nat.Prime (1009 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1010 (hp : Nat.Prime 1010) (hm : 1010 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1010 + q ^ 2 - 1) ∧ Nat.Prime (1010 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1011 (hp : Nat.Prime 1011) (hm : 1011 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1011 + q ^ 2 - 1) ∧ Nat.Prime (1011 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1012 (hp : Nat.Prime 1012) (hm : 1012 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1012 + q ^ 2 - 1) ∧ Nat.Prime (1012 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1013 (hp : Nat.Prime 1013) (hm : 1013 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1013 + q ^ 2 - 1) ∧ Nat.Prime (1013 + q ^ 2 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hp : Nat.Prime 1014) (hm : 1014 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1014 + q ^ 2 - 1) ∧ Nat.Prime (1014 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1015 (hp : Nat.Prime 1015) (hm : 1015 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1015 + q ^ 2 - 1) ∧ Nat.Prime (1015 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1016 (hp : Nat.Prime 1016) (hm : 1016 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1016 + q ^ 2 - 1) ∧ Nat.Prime (1016 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1017 (hp : Nat.Prime 1017) (hm : 1017 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1017 + q ^ 2 - 1) ∧ Nat.Prime (1017 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1018 (hp : Nat.Prime 1018) (hm : 1018 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1018 + q ^ 2 - 1) ∧ Nat.Prime (1018 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1019 (hp : Nat.Prime 1019) (hm : 1019 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1019 + q ^ 2 - 1) ∧ Nat.Prime (1019 + q ^ 2 + 1) :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hp : Nat.Prime 1020) (hm : 1020 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1020 + q ^ 2 - 1) ∧ Nat.Prime (1020 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1021 (hp : Nat.Prime 1021) (hm : 1021 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1021 + q ^ 2 - 1) ∧ Nat.Prime (1021 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1022 (hp : Nat.Prime 1022) (hm : 1022 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1022 + q ^ 2 - 1) ∧ Nat.Prime (1022 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1023 (hp : Nat.Prime 1023) (hm : 1023 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1023 + q ^ 2 - 1) ∧ Nat.Prime (1023 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1024 (hp : Nat.Prime 1024) (hm : 1024 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1024 + q ^ 2 - 1) ∧ Nat.Prime (1024 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1025 (hp : Nat.Prime 1025) (hm : 1025 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1025 + q ^ 2 - 1) ∧ Nat.Prime (1025 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1026 (hp : Nat.Prime 1026) (hm : 1026 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1026 + q ^ 2 - 1) ∧ Nat.Prime (1026 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1027 (hp : Nat.Prime 1027) (hm : 1027 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1027 + q ^ 2 - 1) ∧ Nat.Prime (1027 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1028 (hp : Nat.Prime 1028) (hm : 1028 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1028 + q ^ 2 - 1) ∧ Nat.Prime (1028 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1029 (hp : Nat.Prime 1029) (hm : 1029 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1029 + q ^ 2 - 1) ∧ Nat.Prime (1029 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1030 (hp : Nat.Prime 1030) (hm : 1030 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1030 + q ^ 2 - 1) ∧ Nat.Prime (1030 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1031 (hp : Nat.Prime 1031) (hm : 1031 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1031 + q ^ 2 - 1) ∧ Nat.Prime (1031 + q ^ 2 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hp : Nat.Prime 1032) (hm : 1032 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1032 + q ^ 2 - 1) ∧ Nat.Prime (1032 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1033 (hp : Nat.Prime 1033) (hm : 1033 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1033 + q ^ 2 - 1) ∧ Nat.Prime (1033 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1034 (hp : Nat.Prime 1034) (hm : 1034 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1034 + q ^ 2 - 1) ∧ Nat.Prime (1034 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1035 (hp : Nat.Prime 1035) (hm : 1035 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1035 + q ^ 2 - 1) ∧ Nat.Prime (1035 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1036 (hp : Nat.Prime 1036) (hm : 1036 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1036 + q ^ 2 - 1) ∧ Nat.Prime (1036 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1037 (hp : Nat.Prime 1037) (hm : 1037 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1037 + q ^ 2 - 1) ∧ Nat.Prime (1037 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1038 (hp : Nat.Prime 1038) (hm : 1038 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1038 + q ^ 2 - 1) ∧ Nat.Prime (1038 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1039 (hp : Nat.Prime 1039) (hm : 1039 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1039 + q ^ 2 - 1) ∧ Nat.Prime (1039 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1040 (hp : Nat.Prime 1040) (hm : 1040 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1040 + q ^ 2 - 1) ∧ Nat.Prime (1040 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1041 (hp : Nat.Prime 1041) (hm : 1041 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1041 + q ^ 2 - 1) ∧ Nat.Prime (1041 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1042 (hp : Nat.Prime 1042) (hm : 1042 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1042 + q ^ 2 - 1) ∧ Nat.Prime (1042 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1043 (hp : Nat.Prime 1043) (hm : 1043 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1043 + q ^ 2 - 1) ∧ Nat.Prime (1043 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1044 (hp : Nat.Prime 1044) (hm : 1044 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1044 + q ^ 2 - 1) ∧ Nat.Prime (1044 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1045 (hp : Nat.Prime 1045) (hm : 1045 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1045 + q ^ 2 - 1) ∧ Nat.Prime (1045 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1046 (hp : Nat.Prime 1046) (hm : 1046 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1046 + q ^ 2 - 1) ∧ Nat.Prime (1046 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1047 (hp : Nat.Prime 1047) (hm : 1047 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1047 + q ^ 2 - 1) ∧ Nat.Prime (1047 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1048 (hp : Nat.Prime 1048) (hm : 1048 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1048 + q ^ 2 - 1) ∧ Nat.Prime (1048 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1049 (hp : Nat.Prime 1049) (hm : 1049 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1049 + q ^ 2 - 1) ∧ Nat.Prime (1049 + q ^ 2 + 1) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hp : Nat.Prime 1050) (hm : 1050 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1050 + q ^ 2 - 1) ∧ Nat.Prime (1050 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1051 (hp : Nat.Prime 1051) (hm : 1051 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1051 + q ^ 2 - 1) ∧ Nat.Prime (1051 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1052 (hp : Nat.Prime 1052) (hm : 1052 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1052 + q ^ 2 - 1) ∧ Nat.Prime (1052 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1053 (hp : Nat.Prime 1053) (hm : 1053 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1053 + q ^ 2 - 1) ∧ Nat.Prime (1053 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1054 (hp : Nat.Prime 1054) (hm : 1054 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1054 + q ^ 2 - 1) ∧ Nat.Prime (1054 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1055 (hp : Nat.Prime 1055) (hm : 1055 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1055 + q ^ 2 - 1) ∧ Nat.Prime (1055 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1056 (hp : Nat.Prime 1056) (hm : 1056 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1056 + q ^ 2 - 1) ∧ Nat.Prime (1056 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1057 (hp : Nat.Prime 1057) (hm : 1057 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1057 + q ^ 2 - 1) ∧ Nat.Prime (1057 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1058 (hp : Nat.Prime 1058) (hm : 1058 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1058 + q ^ 2 - 1) ∧ Nat.Prime (1058 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1059 (hp : Nat.Prime 1059) (hm : 1059 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1059 + q ^ 2 - 1) ∧ Nat.Prime (1059 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1060 (hp : Nat.Prime 1060) (hm : 1060 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1060 + q ^ 2 - 1) ∧ Nat.Prime (1060 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1061 (hp : Nat.Prime 1061) (hm : 1061 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1061 + q ^ 2 - 1) ∧ Nat.Prime (1061 + q ^ 2 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hp : Nat.Prime 1062) (hm : 1062 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1062 + q ^ 2 - 1) ∧ Nat.Prime (1062 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1063 (hp : Nat.Prime 1063) (hm : 1063 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1063 + q ^ 2 - 1) ∧ Nat.Prime (1063 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1064 (hp : Nat.Prime 1064) (hm : 1064 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1064 + q ^ 2 - 1) ∧ Nat.Prime (1064 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1065 (hp : Nat.Prime 1065) (hm : 1065 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1065 + q ^ 2 - 1) ∧ Nat.Prime (1065 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1066 (hp : Nat.Prime 1066) (hm : 1066 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1066 + q ^ 2 - 1) ∧ Nat.Prime (1066 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1067 (hp : Nat.Prime 1067) (hm : 1067 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1067 + q ^ 2 - 1) ∧ Nat.Prime (1067 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1068 (hp : Nat.Prime 1068) (hm : 1068 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1068 + q ^ 2 - 1) ∧ Nat.Prime (1068 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1069 (hp : Nat.Prime 1069) (hm : 1069 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1069 + q ^ 2 - 1) ∧ Nat.Prime (1069 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1070 (hp : Nat.Prime 1070) (hm : 1070 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1070 + q ^ 2 - 1) ∧ Nat.Prime (1070 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1071 (hp : Nat.Prime 1071) (hm : 1071 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1071 + q ^ 2 - 1) ∧ Nat.Prime (1071 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1072 (hp : Nat.Prime 1072) (hm : 1072 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1072 + q ^ 2 - 1) ∧ Nat.Prime (1072 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1073 (hp : Nat.Prime 1073) (hm : 1073 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1073 + q ^ 2 - 1) ∧ Nat.Prime (1073 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1074 (hp : Nat.Prime 1074) (hm : 1074 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1074 + q ^ 2 - 1) ∧ Nat.Prime (1074 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1075 (hp : Nat.Prime 1075) (hm : 1075 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1075 + q ^ 2 - 1) ∧ Nat.Prime (1075 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1076 (hp : Nat.Prime 1076) (hm : 1076 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1076 + q ^ 2 - 1) ∧ Nat.Prime (1076 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1077 (hp : Nat.Prime 1077) (hm : 1077 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1077 + q ^ 2 - 1) ∧ Nat.Prime (1077 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1078 (hp : Nat.Prime 1078) (hm : 1078 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1078 + q ^ 2 - 1) ∧ Nat.Prime (1078 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1079 (hp : Nat.Prime 1079) (hm : 1079 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1079 + q ^ 2 - 1) ∧ Nat.Prime (1079 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1080 (hp : Nat.Prime 1080) (hm : 1080 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1080 + q ^ 2 - 1) ∧ Nat.Prime (1080 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1081 (hp : Nat.Prime 1081) (hm : 1081 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1081 + q ^ 2 - 1) ∧ Nat.Prime (1081 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1082 (hp : Nat.Prime 1082) (hm : 1082 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1082 + q ^ 2 - 1) ∧ Nat.Prime (1082 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1083 (hp : Nat.Prime 1083) (hm : 1083 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1083 + q ^ 2 - 1) ∧ Nat.Prime (1083 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1084 (hp : Nat.Prime 1084) (hm : 1084 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1084 + q ^ 2 - 1) ∧ Nat.Prime (1084 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1085 (hp : Nat.Prime 1085) (hm : 1085 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1085 + q ^ 2 - 1) ∧ Nat.Prime (1085 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1086 (hp : Nat.Prime 1086) (hm : 1086 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1086 + q ^ 2 - 1) ∧ Nat.Prime (1086 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1087 (hp : Nat.Prime 1087) (hm : 1087 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1087 + q ^ 2 - 1) ∧ Nat.Prime (1087 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1088 (hp : Nat.Prime 1088) (hm : 1088 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1088 + q ^ 2 - 1) ∧ Nat.Prime (1088 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1089 (hp : Nat.Prime 1089) (hm : 1089 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1089 + q ^ 2 - 1) ∧ Nat.Prime (1089 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1090 (hp : Nat.Prime 1090) (hm : 1090 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1090 + q ^ 2 - 1) ∧ Nat.Prime (1090 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1091 (hp : Nat.Prime 1091) (hm : 1091 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1091 + q ^ 2 - 1) ∧ Nat.Prime (1091 + q ^ 2 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hp : Nat.Prime 1092) (hm : 1092 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1092 + q ^ 2 - 1) ∧ Nat.Prime (1092 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1093 (hp : Nat.Prime 1093) (hm : 1093 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1093 + q ^ 2 - 1) ∧ Nat.Prime (1093 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1094 (hp : Nat.Prime 1094) (hm : 1094 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1094 + q ^ 2 - 1) ∧ Nat.Prime (1094 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1095 (hp : Nat.Prime 1095) (hm : 1095 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1095 + q ^ 2 - 1) ∧ Nat.Prime (1095 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1096 (hp : Nat.Prime 1096) (hm : 1096 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1096 + q ^ 2 - 1) ∧ Nat.Prime (1096 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1097 (hp : Nat.Prime 1097) (hm : 1097 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1097 + q ^ 2 - 1) ∧ Nat.Prime (1097 + q ^ 2 + 1) :=
  ⟨199, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (hp : Nat.Prime 1098) (hm : 1098 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1098 + q ^ 2 - 1) ∧ Nat.Prime (1098 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1099 (hp : Nat.Prime 1099) (hm : 1099 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1099 + q ^ 2 - 1) ∧ Nat.Prime (1099 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1100 (hp : Nat.Prime 1100) (hm : 1100 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1100 + q ^ 2 - 1) ∧ Nat.Prime (1100 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1101 (hp : Nat.Prime 1101) (hm : 1101 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1101 + q ^ 2 - 1) ∧ Nat.Prime (1101 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1102 (hp : Nat.Prime 1102) (hm : 1102 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1102 + q ^ 2 - 1) ∧ Nat.Prime (1102 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1103 (hp : Nat.Prime 1103) (hm : 1103 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1103 + q ^ 2 - 1) ∧ Nat.Prime (1103 + q ^ 2 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hp : Nat.Prime 1104) (hm : 1104 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1104 + q ^ 2 - 1) ∧ Nat.Prime (1104 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1105 (hp : Nat.Prime 1105) (hm : 1105 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1105 + q ^ 2 - 1) ∧ Nat.Prime (1105 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1106 (hp : Nat.Prime 1106) (hm : 1106 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1106 + q ^ 2 - 1) ∧ Nat.Prime (1106 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1107 (hp : Nat.Prime 1107) (hm : 1107 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1107 + q ^ 2 - 1) ∧ Nat.Prime (1107 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1108 (hp : Nat.Prime 1108) (hm : 1108 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1108 + q ^ 2 - 1) ∧ Nat.Prime (1108 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1109 (hp : Nat.Prime 1109) (hm : 1109 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1109 + q ^ 2 - 1) ∧ Nat.Prime (1109 + q ^ 2 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hp : Nat.Prime 1110) (hm : 1110 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1110 + q ^ 2 - 1) ∧ Nat.Prime (1110 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1111 (hp : Nat.Prime 1111) (hm : 1111 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1111 + q ^ 2 - 1) ∧ Nat.Prime (1111 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1112 (hp : Nat.Prime 1112) (hm : 1112 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1112 + q ^ 2 - 1) ∧ Nat.Prime (1112 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1113 (hp : Nat.Prime 1113) (hm : 1113 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1113 + q ^ 2 - 1) ∧ Nat.Prime (1113 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1114 (hp : Nat.Prime 1114) (hm : 1114 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1114 + q ^ 2 - 1) ∧ Nat.Prime (1114 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1115 (hp : Nat.Prime 1115) (hm : 1115 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1115 + q ^ 2 - 1) ∧ Nat.Prime (1115 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1116 (hp : Nat.Prime 1116) (hm : 1116 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1116 + q ^ 2 - 1) ∧ Nat.Prime (1116 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1117 (hp : Nat.Prime 1117) (hm : 1117 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1117 + q ^ 2 - 1) ∧ Nat.Prime (1117 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1118 (hp : Nat.Prime 1118) (hm : 1118 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1118 + q ^ 2 - 1) ∧ Nat.Prime (1118 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1119 (hp : Nat.Prime 1119) (hm : 1119 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1119 + q ^ 2 - 1) ∧ Nat.Prime (1119 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1120 (hp : Nat.Prime 1120) (hm : 1120 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1120 + q ^ 2 - 1) ∧ Nat.Prime (1120 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1121 (hp : Nat.Prime 1121) (hm : 1121 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1121 + q ^ 2 - 1) ∧ Nat.Prime (1121 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1122 (hp : Nat.Prime 1122) (hm : 1122 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1122 + q ^ 2 - 1) ∧ Nat.Prime (1122 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1123 (hp : Nat.Prime 1123) (hm : 1123 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1123 + q ^ 2 - 1) ∧ Nat.Prime (1123 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1124 (hp : Nat.Prime 1124) (hm : 1124 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1124 + q ^ 2 - 1) ∧ Nat.Prime (1124 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1125 (hp : Nat.Prime 1125) (hm : 1125 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1125 + q ^ 2 - 1) ∧ Nat.Prime (1125 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1126 (hp : Nat.Prime 1126) (hm : 1126 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1126 + q ^ 2 - 1) ∧ Nat.Prime (1126 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1127 (hp : Nat.Prime 1127) (hm : 1127 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1127 + q ^ 2 - 1) ∧ Nat.Prime (1127 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1128 (hp : Nat.Prime 1128) (hm : 1128 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1128 + q ^ 2 - 1) ∧ Nat.Prime (1128 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1129 (hp : Nat.Prime 1129) (hm : 1129 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1129 + q ^ 2 - 1) ∧ Nat.Prime (1129 + q ^ 2 + 1) :=
  absurd hm (by norm_num)
private theorem exists_1130 (hp : Nat.Prime 1130) (hm : 1130 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1130 + q ^ 2 - 1) ∧ Nat.Prime (1130 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1131 (hp : Nat.Prime 1131) (hm : 1131 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1131 + q ^ 2 - 1) ∧ Nat.Prime (1131 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1132 (hp : Nat.Prime 1132) (hm : 1132 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1132 + q ^ 2 - 1) ∧ Nat.Prime (1132 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1133 (hp : Nat.Prime 1133) (hm : 1133 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1133 + q ^ 2 - 1) ∧ Nat.Prime (1133 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1134 (hp : Nat.Prime 1134) (hm : 1134 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1134 + q ^ 2 - 1) ∧ Nat.Prime (1134 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1135 (hp : Nat.Prime 1135) (hm : 1135 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1135 + q ^ 2 - 1) ∧ Nat.Prime (1135 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1136 (hp : Nat.Prime 1136) (hm : 1136 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1136 + q ^ 2 - 1) ∧ Nat.Prime (1136 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1137 (hp : Nat.Prime 1137) (hm : 1137 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1137 + q ^ 2 - 1) ∧ Nat.Prime (1137 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1138 (hp : Nat.Prime 1138) (hm : 1138 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1138 + q ^ 2 - 1) ∧ Nat.Prime (1138 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1139 (hp : Nat.Prime 1139) (hm : 1139 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1139 + q ^ 2 - 1) ∧ Nat.Prime (1139 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1140 (hp : Nat.Prime 1140) (hm : 1140 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1140 + q ^ 2 - 1) ∧ Nat.Prime (1140 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1141 (hp : Nat.Prime 1141) (hm : 1141 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1141 + q ^ 2 - 1) ∧ Nat.Prime (1141 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1142 (hp : Nat.Prime 1142) (hm : 1142 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1142 + q ^ 2 - 1) ∧ Nat.Prime (1142 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1143 (hp : Nat.Prime 1143) (hm : 1143 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1143 + q ^ 2 - 1) ∧ Nat.Prime (1143 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1144 (hp : Nat.Prime 1144) (hm : 1144 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1144 + q ^ 2 - 1) ∧ Nat.Prime (1144 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1145 (hp : Nat.Prime 1145) (hm : 1145 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1145 + q ^ 2 - 1) ∧ Nat.Prime (1145 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1146 (hp : Nat.Prime 1146) (hm : 1146 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1146 + q ^ 2 - 1) ∧ Nat.Prime (1146 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1147 (hp : Nat.Prime 1147) (hm : 1147 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1147 + q ^ 2 - 1) ∧ Nat.Prime (1147 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1148 (hp : Nat.Prime 1148) (hm : 1148 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1148 + q ^ 2 - 1) ∧ Nat.Prime (1148 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1149 (hp : Nat.Prime 1149) (hm : 1149 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1149 + q ^ 2 - 1) ∧ Nat.Prime (1149 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_1150 (hp : Nat.Prime 1150) (hm : 1150 % 6 = 5) : ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (1150 + q ^ 2 - 1) ∧ Nat.Prime (1150 + q ^ 2 + 1) :=
  absurd hp (by norm_num)
private theorem exists_block_1001_1020 (p : ℕ) (hlo : 1001 ≤ p) (hhi : p ≤ 1020) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1001 hp hm
  · exact exists_1002 hp hm
  · exact exists_1003 hp hm
  · exact exists_1004 hp hm
  · exact exists_1005 hp hm
  · exact exists_1006 hp hm
  · exact exists_1007 hp hm
  · exact exists_1008 hp hm
  · exact exists_1009 hp hm
  · exact exists_1010 hp hm
  · exact exists_1011 hp hm
  · exact exists_1012 hp hm
  · exact exists_1013 hp hm
  · exact exists_1014 hp hm
  · exact exists_1015 hp hm
  · exact exists_1016 hp hm
  · exact exists_1017 hp hm
  · exact exists_1018 hp hm
  · exact exists_1019 hp hm
  · exact exists_1020 hp hm
private theorem exists_block_1021_1040 (p : ℕ) (hlo : 1021 ≤ p) (hhi : p ≤ 1040) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1021 hp hm
  · exact exists_1022 hp hm
  · exact exists_1023 hp hm
  · exact exists_1024 hp hm
  · exact exists_1025 hp hm
  · exact exists_1026 hp hm
  · exact exists_1027 hp hm
  · exact exists_1028 hp hm
  · exact exists_1029 hp hm
  · exact exists_1030 hp hm
  · exact exists_1031 hp hm
  · exact exists_1032 hp hm
  · exact exists_1033 hp hm
  · exact exists_1034 hp hm
  · exact exists_1035 hp hm
  · exact exists_1036 hp hm
  · exact exists_1037 hp hm
  · exact exists_1038 hp hm
  · exact exists_1039 hp hm
  · exact exists_1040 hp hm
private theorem exists_block_1041_1060 (p : ℕ) (hlo : 1041 ≤ p) (hhi : p ≤ 1060) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1041 hp hm
  · exact exists_1042 hp hm
  · exact exists_1043 hp hm
  · exact exists_1044 hp hm
  · exact exists_1045 hp hm
  · exact exists_1046 hp hm
  · exact exists_1047 hp hm
  · exact exists_1048 hp hm
  · exact exists_1049 hp hm
  · exact exists_1050 hp hm
  · exact exists_1051 hp hm
  · exact exists_1052 hp hm
  · exact exists_1053 hp hm
  · exact exists_1054 hp hm
  · exact exists_1055 hp hm
  · exact exists_1056 hp hm
  · exact exists_1057 hp hm
  · exact exists_1058 hp hm
  · exact exists_1059 hp hm
  · exact exists_1060 hp hm
private theorem exists_block_1061_1080 (p : ℕ) (hlo : 1061 ≤ p) (hhi : p ≤ 1080) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1061 hp hm
  · exact exists_1062 hp hm
  · exact exists_1063 hp hm
  · exact exists_1064 hp hm
  · exact exists_1065 hp hm
  · exact exists_1066 hp hm
  · exact exists_1067 hp hm
  · exact exists_1068 hp hm
  · exact exists_1069 hp hm
  · exact exists_1070 hp hm
  · exact exists_1071 hp hm
  · exact exists_1072 hp hm
  · exact exists_1073 hp hm
  · exact exists_1074 hp hm
  · exact exists_1075 hp hm
  · exact exists_1076 hp hm
  · exact exists_1077 hp hm
  · exact exists_1078 hp hm
  · exact exists_1079 hp hm
  · exact exists_1080 hp hm
private theorem exists_block_1081_1100 (p : ℕ) (hlo : 1081 ≤ p) (hhi : p ≤ 1100) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1081 hp hm
  · exact exists_1082 hp hm
  · exact exists_1083 hp hm
  · exact exists_1084 hp hm
  · exact exists_1085 hp hm
  · exact exists_1086 hp hm
  · exact exists_1087 hp hm
  · exact exists_1088 hp hm
  · exact exists_1089 hp hm
  · exact exists_1090 hp hm
  · exact exists_1091 hp hm
  · exact exists_1092 hp hm
  · exact exists_1093 hp hm
  · exact exists_1094 hp hm
  · exact exists_1095 hp hm
  · exact exists_1096 hp hm
  · exact exists_1097 hp hm
  · exact exists_1098 hp hm
  · exact exists_1099 hp hm
  · exact exists_1100 hp hm
private theorem exists_block_1101_1120 (p : ℕ) (hlo : 1101 ≤ p) (hhi : p ≤ 1120) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1101 hp hm
  · exact exists_1102 hp hm
  · exact exists_1103 hp hm
  · exact exists_1104 hp hm
  · exact exists_1105 hp hm
  · exact exists_1106 hp hm
  · exact exists_1107 hp hm
  · exact exists_1108 hp hm
  · exact exists_1109 hp hm
  · exact exists_1110 hp hm
  · exact exists_1111 hp hm
  · exact exists_1112 hp hm
  · exact exists_1113 hp hm
  · exact exists_1114 hp hm
  · exact exists_1115 hp hm
  · exact exists_1116 hp hm
  · exact exists_1117 hp hm
  · exact exists_1118 hp hm
  · exact exists_1119 hp hm
  · exact exists_1120 hp hm
private theorem exists_block_1121_1140 (p : ℕ) (hlo : 1121 ≤ p) (hhi : p ≤ 1140) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1121 hp hm
  · exact exists_1122 hp hm
  · exact exists_1123 hp hm
  · exact exists_1124 hp hm
  · exact exists_1125 hp hm
  · exact exists_1126 hp hm
  · exact exists_1127 hp hm
  · exact exists_1128 hp hm
  · exact exists_1129 hp hm
  · exact exists_1130 hp hm
  · exact exists_1131 hp hm
  · exact exists_1132 hp hm
  · exact exists_1133 hp hm
  · exact exists_1134 hp hm
  · exact exists_1135 hp hm
  · exact exists_1136 hp hm
  · exact exists_1137 hp hm
  · exact exists_1138 hp hm
  · exact exists_1139 hp hm
  · exact exists_1140 hp hm
private theorem exists_block_1141_1150 (p : ℕ) (hlo : 1141 ≤ p) (hhi : p ≤ 1150) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  interval_cases p
  · exact exists_1141 hp hm
  · exact exists_1142 hp hm
  · exact exists_1143 hp hm
  · exact exists_1144 hp hm
  · exact exists_1145 hp hm
  · exact exists_1146 hp hm
  · exact exists_1147 hp hm
  · exact exists_1148 hp hm
  · exact exists_1149 hp hm
  · exact exists_1150 hp hm

private theorem exists_of_range (p : ℕ) (hn : 1000 < p) (hN : p ≤ 1150) (hp : Nat.Prime p) (hm : p % 6 = 5) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1) := by
  rcases Nat.lt_or_ge p 1021 with h1021 | h1021
  · exact exists_block_1001_1020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1021) hp hm
  rcases Nat.lt_or_ge p 1041 with h1041 | h1041
  · exact exists_block_1021_1040 p h1021 (Nat.lt_succ_iff.mp h1041) hp hm
  rcases Nat.lt_or_ge p 1061 with h1061 | h1061
  · exact exists_block_1041_1060 p h1041 (Nat.lt_succ_iff.mp h1061) hp hm
  rcases Nat.lt_or_ge p 1081 with h1081 | h1081
  · exact exists_block_1061_1080 p h1061 (Nat.lt_succ_iff.mp h1081) hp hm
  rcases Nat.lt_or_ge p 1101 with h1101 | h1101
  · exact exists_block_1081_1100 p h1081 (Nat.lt_succ_iff.mp h1101) hp hm
  rcases Nat.lt_or_ge p 1121 with h1121 | h1121
  · exact exists_block_1101_1120 p h1101 (Nat.lt_succ_iff.mp h1121) hp hm
  rcases Nat.lt_or_ge p 1141 with h1141 | h1141
  · exact exists_block_1121_1140 p h1121 (Nat.lt_succ_iff.mp h1141) hp hm
  exact exists_block_1141_1150 p h1141 hN hp hm

def H1 : Prop :=
  ∀ p : ℕ, 1000 < p → p ≤ 1150 → Nat.Prime p → p % 6 = 5 → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)

def H2 : Prop :=
  ∀ p : ℕ, 1150 < p → Nat.Prime p → p % 6 = 5 → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q ^ 2 - 1) ∧ Nat.Prime (p + q ^ 2 + 1)

theorem H1_holds : H1 := by
  intro p hn hN hp hm
  exact exists_of_range p hn hN hp hm

theorem main : H1 → H2 → OMA.R_oeis_a306400_R1.H2 := by
  intro h1 h2 p hl hp hm
  rcases Nat.lt_or_ge 1150 p with h | h
  · exact h2 p h hp hm
  · exact h1 p hl h hp hm

end OMA.R_oeis_a306400_R1_H2_R1
