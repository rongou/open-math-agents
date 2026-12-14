import OMAReductions.R_oeis_a082467_R1_H2_R1
import Mathlib

/-
  Every prime n with 1003 < n ≤ 1153 and 2n - 3 composite has 0 < 6t < n with n ± 6t prime.
  The leftover is every such n > 1153.
-/

namespace OMA.R_oeis_a082467_R1_H2_R1_H2_R1

private theorem exists_1004 (hp : Nat.Prime 1004) (hq : ¬ Nat.Prime (2 * 1004 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1004 ∧ Nat.Prime (1004 - 6 * t) ∧ Nat.Prime (1004 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1005 (hp : Nat.Prime 1005) (hq : ¬ Nat.Prime (2 * 1005 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1005 ∧ Nat.Prime (1005 - 6 * t) ∧ Nat.Prime (1005 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1006 (hp : Nat.Prime 1006) (hq : ¬ Nat.Prime (2 * 1006 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1006 ∧ Nat.Prime (1006 - 6 * t) ∧ Nat.Prime (1006 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1007 (hp : Nat.Prime 1007) (hq : ¬ Nat.Prime (2 * 1007 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1007 ∧ Nat.Prime (1007 - 6 * t) ∧ Nat.Prime (1007 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1008 (hp : Nat.Prime 1008) (hq : ¬ Nat.Prime (2 * 1008 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1008 ∧ Nat.Prime (1008 - 6 * t) ∧ Nat.Prime (1008 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1009 (hp : Nat.Prime 1009) (hq : ¬ Nat.Prime (2 * 1009 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1009 ∧ Nat.Prime (1009 - 6 * t) ∧ Nat.Prime (1009 + 6 * t) :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hp : Nat.Prime 1010) (hq : ¬ Nat.Prime (2 * 1010 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1010 ∧ Nat.Prime (1010 - 6 * t) ∧ Nat.Prime (1010 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1011 (hp : Nat.Prime 1011) (hq : ¬ Nat.Prime (2 * 1011 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1011 ∧ Nat.Prime (1011 - 6 * t) ∧ Nat.Prime (1011 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1012 (hp : Nat.Prime 1012) (hq : ¬ Nat.Prime (2 * 1012 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1012 ∧ Nat.Prime (1012 - 6 * t) ∧ Nat.Prime (1012 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1013 (hp : Nat.Prime 1013) (hq : ¬ Nat.Prime (2 * 1013 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1013 ∧ Nat.Prime (1013 - 6 * t) ∧ Nat.Prime (1013 + 6 * t) :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hp : Nat.Prime 1014) (hq : ¬ Nat.Prime (2 * 1014 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1014 ∧ Nat.Prime (1014 - 6 * t) ∧ Nat.Prime (1014 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1015 (hp : Nat.Prime 1015) (hq : ¬ Nat.Prime (2 * 1015 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1015 ∧ Nat.Prime (1015 - 6 * t) ∧ Nat.Prime (1015 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1016 (hp : Nat.Prime 1016) (hq : ¬ Nat.Prime (2 * 1016 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1016 ∧ Nat.Prime (1016 - 6 * t) ∧ Nat.Prime (1016 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1017 (hp : Nat.Prime 1017) (hq : ¬ Nat.Prime (2 * 1017 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1017 ∧ Nat.Prime (1017 - 6 * t) ∧ Nat.Prime (1017 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1018 (hp : Nat.Prime 1018) (hq : ¬ Nat.Prime (2 * 1018 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1018 ∧ Nat.Prime (1018 - 6 * t) ∧ Nat.Prime (1018 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1019 (hp : Nat.Prime 1019) (hq : ¬ Nat.Prime (2 * 1019 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1019 ∧ Nat.Prime (1019 - 6 * t) ∧ Nat.Prime (1019 + 6 * t) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hp : Nat.Prime 1020) (hq : ¬ Nat.Prime (2 * 1020 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1020 ∧ Nat.Prime (1020 - 6 * t) ∧ Nat.Prime (1020 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1021 (hp : Nat.Prime 1021) (hq : ¬ Nat.Prime (2 * 1021 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1021 ∧ Nat.Prime (1021 - 6 * t) ∧ Nat.Prime (1021 + 6 * t) :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hp : Nat.Prime 1022) (hq : ¬ Nat.Prime (2 * 1022 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1022 ∧ Nat.Prime (1022 - 6 * t) ∧ Nat.Prime (1022 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1023 (hp : Nat.Prime 1023) (hq : ¬ Nat.Prime (2 * 1023 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1023 ∧ Nat.Prime (1023 - 6 * t) ∧ Nat.Prime (1023 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1024 (hp : Nat.Prime 1024) (hq : ¬ Nat.Prime (2 * 1024 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1024 ∧ Nat.Prime (1024 - 6 * t) ∧ Nat.Prime (1024 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1025 (hp : Nat.Prime 1025) (hq : ¬ Nat.Prime (2 * 1025 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1025 ∧ Nat.Prime (1025 - 6 * t) ∧ Nat.Prime (1025 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1026 (hp : Nat.Prime 1026) (hq : ¬ Nat.Prime (2 * 1026 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1026 ∧ Nat.Prime (1026 - 6 * t) ∧ Nat.Prime (1026 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1027 (hp : Nat.Prime 1027) (hq : ¬ Nat.Prime (2 * 1027 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1027 ∧ Nat.Prime (1027 - 6 * t) ∧ Nat.Prime (1027 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1028 (hp : Nat.Prime 1028) (hq : ¬ Nat.Prime (2 * 1028 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1028 ∧ Nat.Prime (1028 - 6 * t) ∧ Nat.Prime (1028 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1029 (hp : Nat.Prime 1029) (hq : ¬ Nat.Prime (2 * 1029 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1029 ∧ Nat.Prime (1029 - 6 * t) ∧ Nat.Prime (1029 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1030 (hp : Nat.Prime 1030) (hq : ¬ Nat.Prime (2 * 1030 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1030 ∧ Nat.Prime (1030 - 6 * t) ∧ Nat.Prime (1030 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1031 (hp : Nat.Prime 1031) (hq : ¬ Nat.Prime (2 * 1031 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1031 ∧ Nat.Prime (1031 - 6 * t) ∧ Nat.Prime (1031 + 6 * t) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hp : Nat.Prime 1032) (hq : ¬ Nat.Prime (2 * 1032 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1032 ∧ Nat.Prime (1032 - 6 * t) ∧ Nat.Prime (1032 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1033 (hp : Nat.Prime 1033) (hq : ¬ Nat.Prime (2 * 1033 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1033 ∧ Nat.Prime (1033 - 6 * t) ∧ Nat.Prime (1033 + 6 * t) :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hp : Nat.Prime 1034) (hq : ¬ Nat.Prime (2 * 1034 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1034 ∧ Nat.Prime (1034 - 6 * t) ∧ Nat.Prime (1034 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1035 (hp : Nat.Prime 1035) (hq : ¬ Nat.Prime (2 * 1035 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1035 ∧ Nat.Prime (1035 - 6 * t) ∧ Nat.Prime (1035 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1036 (hp : Nat.Prime 1036) (hq : ¬ Nat.Prime (2 * 1036 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1036 ∧ Nat.Prime (1036 - 6 * t) ∧ Nat.Prime (1036 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1037 (hp : Nat.Prime 1037) (hq : ¬ Nat.Prime (2 * 1037 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1037 ∧ Nat.Prime (1037 - 6 * t) ∧ Nat.Prime (1037 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1038 (hp : Nat.Prime 1038) (hq : ¬ Nat.Prime (2 * 1038 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1038 ∧ Nat.Prime (1038 - 6 * t) ∧ Nat.Prime (1038 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1039 (hp : Nat.Prime 1039) (hq : ¬ Nat.Prime (2 * 1039 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1039 ∧ Nat.Prime (1039 - 6 * t) ∧ Nat.Prime (1039 + 6 * t) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hp : Nat.Prime 1040) (hq : ¬ Nat.Prime (2 * 1040 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1040 ∧ Nat.Prime (1040 - 6 * t) ∧ Nat.Prime (1040 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1041 (hp : Nat.Prime 1041) (hq : ¬ Nat.Prime (2 * 1041 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1041 ∧ Nat.Prime (1041 - 6 * t) ∧ Nat.Prime (1041 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1042 (hp : Nat.Prime 1042) (hq : ¬ Nat.Prime (2 * 1042 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1042 ∧ Nat.Prime (1042 - 6 * t) ∧ Nat.Prime (1042 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1043 (hp : Nat.Prime 1043) (hq : ¬ Nat.Prime (2 * 1043 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1043 ∧ Nat.Prime (1043 - 6 * t) ∧ Nat.Prime (1043 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1044 (hp : Nat.Prime 1044) (hq : ¬ Nat.Prime (2 * 1044 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1044 ∧ Nat.Prime (1044 - 6 * t) ∧ Nat.Prime (1044 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1045 (hp : Nat.Prime 1045) (hq : ¬ Nat.Prime (2 * 1045 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1045 ∧ Nat.Prime (1045 - 6 * t) ∧ Nat.Prime (1045 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1046 (hp : Nat.Prime 1046) (hq : ¬ Nat.Prime (2 * 1046 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1046 ∧ Nat.Prime (1046 - 6 * t) ∧ Nat.Prime (1046 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1047 (hp : Nat.Prime 1047) (hq : ¬ Nat.Prime (2 * 1047 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1047 ∧ Nat.Prime (1047 - 6 * t) ∧ Nat.Prime (1047 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1048 (hp : Nat.Prime 1048) (hq : ¬ Nat.Prime (2 * 1048 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1048 ∧ Nat.Prime (1048 - 6 * t) ∧ Nat.Prime (1048 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1049 (hp : Nat.Prime 1049) (hq : ¬ Nat.Prime (2 * 1049 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1049 ∧ Nat.Prime (1049 - 6 * t) ∧ Nat.Prime (1049 + 6 * t) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hp : Nat.Prime 1050) (hq : ¬ Nat.Prime (2 * 1050 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1050 ∧ Nat.Prime (1050 - 6 * t) ∧ Nat.Prime (1050 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1051 (hp : Nat.Prime 1051) (hq : ¬ Nat.Prime (2 * 1051 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1051 ∧ Nat.Prime (1051 - 6 * t) ∧ Nat.Prime (1051 + 6 * t) :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hp : Nat.Prime 1052) (hq : ¬ Nat.Prime (2 * 1052 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1052 ∧ Nat.Prime (1052 - 6 * t) ∧ Nat.Prime (1052 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1053 (hp : Nat.Prime 1053) (hq : ¬ Nat.Prime (2 * 1053 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1053 ∧ Nat.Prime (1053 - 6 * t) ∧ Nat.Prime (1053 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1054 (hp : Nat.Prime 1054) (hq : ¬ Nat.Prime (2 * 1054 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1054 ∧ Nat.Prime (1054 - 6 * t) ∧ Nat.Prime (1054 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1055 (hp : Nat.Prime 1055) (hq : ¬ Nat.Prime (2 * 1055 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1055 ∧ Nat.Prime (1055 - 6 * t) ∧ Nat.Prime (1055 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1056 (hp : Nat.Prime 1056) (hq : ¬ Nat.Prime (2 * 1056 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1056 ∧ Nat.Prime (1056 - 6 * t) ∧ Nat.Prime (1056 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1057 (hp : Nat.Prime 1057) (hq : ¬ Nat.Prime (2 * 1057 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1057 ∧ Nat.Prime (1057 - 6 * t) ∧ Nat.Prime (1057 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1058 (hp : Nat.Prime 1058) (hq : ¬ Nat.Prime (2 * 1058 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1058 ∧ Nat.Prime (1058 - 6 * t) ∧ Nat.Prime (1058 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1059 (hp : Nat.Prime 1059) (hq : ¬ Nat.Prime (2 * 1059 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1059 ∧ Nat.Prime (1059 - 6 * t) ∧ Nat.Prime (1059 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1060 (hp : Nat.Prime 1060) (hq : ¬ Nat.Prime (2 * 1060 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1060 ∧ Nat.Prime (1060 - 6 * t) ∧ Nat.Prime (1060 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1061 (hp : Nat.Prime 1061) (hq : ¬ Nat.Prime (2 * 1061 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1061 ∧ Nat.Prime (1061 - 6 * t) ∧ Nat.Prime (1061 + 6 * t) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hp : Nat.Prime 1062) (hq : ¬ Nat.Prime (2 * 1062 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1062 ∧ Nat.Prime (1062 - 6 * t) ∧ Nat.Prime (1062 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1063 (hp : Nat.Prime 1063) (hq : ¬ Nat.Prime (2 * 1063 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1063 ∧ Nat.Prime (1063 - 6 * t) ∧ Nat.Prime (1063 + 6 * t) :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hp : Nat.Prime 1064) (hq : ¬ Nat.Prime (2 * 1064 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1064 ∧ Nat.Prime (1064 - 6 * t) ∧ Nat.Prime (1064 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1065 (hp : Nat.Prime 1065) (hq : ¬ Nat.Prime (2 * 1065 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1065 ∧ Nat.Prime (1065 - 6 * t) ∧ Nat.Prime (1065 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1066 (hp : Nat.Prime 1066) (hq : ¬ Nat.Prime (2 * 1066 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1066 ∧ Nat.Prime (1066 - 6 * t) ∧ Nat.Prime (1066 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1067 (hp : Nat.Prime 1067) (hq : ¬ Nat.Prime (2 * 1067 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1067 ∧ Nat.Prime (1067 - 6 * t) ∧ Nat.Prime (1067 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1068 (hp : Nat.Prime 1068) (hq : ¬ Nat.Prime (2 * 1068 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1068 ∧ Nat.Prime (1068 - 6 * t) ∧ Nat.Prime (1068 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1069 (hp : Nat.Prime 1069) (hq : ¬ Nat.Prime (2 * 1069 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1069 ∧ Nat.Prime (1069 - 6 * t) ∧ Nat.Prime (1069 + 6 * t) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (hp : Nat.Prime 1070) (hq : ¬ Nat.Prime (2 * 1070 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1070 ∧ Nat.Prime (1070 - 6 * t) ∧ Nat.Prime (1070 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1071 (hp : Nat.Prime 1071) (hq : ¬ Nat.Prime (2 * 1071 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1071 ∧ Nat.Prime (1071 - 6 * t) ∧ Nat.Prime (1071 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1072 (hp : Nat.Prime 1072) (hq : ¬ Nat.Prime (2 * 1072 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1072 ∧ Nat.Prime (1072 - 6 * t) ∧ Nat.Prime (1072 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1073 (hp : Nat.Prime 1073) (hq : ¬ Nat.Prime (2 * 1073 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1073 ∧ Nat.Prime (1073 - 6 * t) ∧ Nat.Prime (1073 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1074 (hp : Nat.Prime 1074) (hq : ¬ Nat.Prime (2 * 1074 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1074 ∧ Nat.Prime (1074 - 6 * t) ∧ Nat.Prime (1074 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1075 (hp : Nat.Prime 1075) (hq : ¬ Nat.Prime (2 * 1075 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1075 ∧ Nat.Prime (1075 - 6 * t) ∧ Nat.Prime (1075 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1076 (hp : Nat.Prime 1076) (hq : ¬ Nat.Prime (2 * 1076 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1076 ∧ Nat.Prime (1076 - 6 * t) ∧ Nat.Prime (1076 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1077 (hp : Nat.Prime 1077) (hq : ¬ Nat.Prime (2 * 1077 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1077 ∧ Nat.Prime (1077 - 6 * t) ∧ Nat.Prime (1077 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1078 (hp : Nat.Prime 1078) (hq : ¬ Nat.Prime (2 * 1078 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1078 ∧ Nat.Prime (1078 - 6 * t) ∧ Nat.Prime (1078 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1079 (hp : Nat.Prime 1079) (hq : ¬ Nat.Prime (2 * 1079 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1079 ∧ Nat.Prime (1079 - 6 * t) ∧ Nat.Prime (1079 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1080 (hp : Nat.Prime 1080) (hq : ¬ Nat.Prime (2 * 1080 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1080 ∧ Nat.Prime (1080 - 6 * t) ∧ Nat.Prime (1080 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1081 (hp : Nat.Prime 1081) (hq : ¬ Nat.Prime (2 * 1081 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1081 ∧ Nat.Prime (1081 - 6 * t) ∧ Nat.Prime (1081 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1082 (hp : Nat.Prime 1082) (hq : ¬ Nat.Prime (2 * 1082 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1082 ∧ Nat.Prime (1082 - 6 * t) ∧ Nat.Prime (1082 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1083 (hp : Nat.Prime 1083) (hq : ¬ Nat.Prime (2 * 1083 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1083 ∧ Nat.Prime (1083 - 6 * t) ∧ Nat.Prime (1083 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1084 (hp : Nat.Prime 1084) (hq : ¬ Nat.Prime (2 * 1084 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1084 ∧ Nat.Prime (1084 - 6 * t) ∧ Nat.Prime (1084 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1085 (hp : Nat.Prime 1085) (hq : ¬ Nat.Prime (2 * 1085 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1085 ∧ Nat.Prime (1085 - 6 * t) ∧ Nat.Prime (1085 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1086 (hp : Nat.Prime 1086) (hq : ¬ Nat.Prime (2 * 1086 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1086 ∧ Nat.Prime (1086 - 6 * t) ∧ Nat.Prime (1086 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1087 (hp : Nat.Prime 1087) (hq : ¬ Nat.Prime (2 * 1087 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1087 ∧ Nat.Prime (1087 - 6 * t) ∧ Nat.Prime (1087 + 6 * t) :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (hp : Nat.Prime 1088) (hq : ¬ Nat.Prime (2 * 1088 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1088 ∧ Nat.Prime (1088 - 6 * t) ∧ Nat.Prime (1088 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1089 (hp : Nat.Prime 1089) (hq : ¬ Nat.Prime (2 * 1089 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1089 ∧ Nat.Prime (1089 - 6 * t) ∧ Nat.Prime (1089 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1090 (hp : Nat.Prime 1090) (hq : ¬ Nat.Prime (2 * 1090 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1090 ∧ Nat.Prime (1090 - 6 * t) ∧ Nat.Prime (1090 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1091 (hp : Nat.Prime 1091) (hq : ¬ Nat.Prime (2 * 1091 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1091 ∧ Nat.Prime (1091 - 6 * t) ∧ Nat.Prime (1091 + 6 * t) :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (hp : Nat.Prime 1092) (hq : ¬ Nat.Prime (2 * 1092 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1092 ∧ Nat.Prime (1092 - 6 * t) ∧ Nat.Prime (1092 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1093 (hp : Nat.Prime 1093) (hq : ¬ Nat.Prime (2 * 1093 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1093 ∧ Nat.Prime (1093 - 6 * t) ∧ Nat.Prime (1093 + 6 * t) :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hp : Nat.Prime 1094) (hq : ¬ Nat.Prime (2 * 1094 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1094 ∧ Nat.Prime (1094 - 6 * t) ∧ Nat.Prime (1094 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1095 (hp : Nat.Prime 1095) (hq : ¬ Nat.Prime (2 * 1095 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1095 ∧ Nat.Prime (1095 - 6 * t) ∧ Nat.Prime (1095 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1096 (hp : Nat.Prime 1096) (hq : ¬ Nat.Prime (2 * 1096 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1096 ∧ Nat.Prime (1096 - 6 * t) ∧ Nat.Prime (1096 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1097 (hp : Nat.Prime 1097) (hq : ¬ Nat.Prime (2 * 1097 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1097 ∧ Nat.Prime (1097 - 6 * t) ∧ Nat.Prime (1097 + 6 * t) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (hp : Nat.Prime 1098) (hq : ¬ Nat.Prime (2 * 1098 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1098 ∧ Nat.Prime (1098 - 6 * t) ∧ Nat.Prime (1098 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1099 (hp : Nat.Prime 1099) (hq : ¬ Nat.Prime (2 * 1099 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1099 ∧ Nat.Prime (1099 - 6 * t) ∧ Nat.Prime (1099 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1100 (hp : Nat.Prime 1100) (hq : ¬ Nat.Prime (2 * 1100 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1100 ∧ Nat.Prime (1100 - 6 * t) ∧ Nat.Prime (1100 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1101 (hp : Nat.Prime 1101) (hq : ¬ Nat.Prime (2 * 1101 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1101 ∧ Nat.Prime (1101 - 6 * t) ∧ Nat.Prime (1101 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1102 (hp : Nat.Prime 1102) (hq : ¬ Nat.Prime (2 * 1102 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1102 ∧ Nat.Prime (1102 - 6 * t) ∧ Nat.Prime (1102 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1103 (hp : Nat.Prime 1103) (hq : ¬ Nat.Prime (2 * 1103 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1103 ∧ Nat.Prime (1103 - 6 * t) ∧ Nat.Prime (1103 + 6 * t) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 (hp : Nat.Prime 1104) (hq : ¬ Nat.Prime (2 * 1104 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1104 ∧ Nat.Prime (1104 - 6 * t) ∧ Nat.Prime (1104 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1105 (hp : Nat.Prime 1105) (hq : ¬ Nat.Prime (2 * 1105 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1105 ∧ Nat.Prime (1105 - 6 * t) ∧ Nat.Prime (1105 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1106 (hp : Nat.Prime 1106) (hq : ¬ Nat.Prime (2 * 1106 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1106 ∧ Nat.Prime (1106 - 6 * t) ∧ Nat.Prime (1106 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1107 (hp : Nat.Prime 1107) (hq : ¬ Nat.Prime (2 * 1107 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1107 ∧ Nat.Prime (1107 - 6 * t) ∧ Nat.Prime (1107 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1108 (hp : Nat.Prime 1108) (hq : ¬ Nat.Prime (2 * 1108 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1108 ∧ Nat.Prime (1108 - 6 * t) ∧ Nat.Prime (1108 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1109 (hp : Nat.Prime 1109) (hq : ¬ Nat.Prime (2 * 1109 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1109 ∧ Nat.Prime (1109 - 6 * t) ∧ Nat.Prime (1109 + 6 * t) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 (hp : Nat.Prime 1110) (hq : ¬ Nat.Prime (2 * 1110 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1110 ∧ Nat.Prime (1110 - 6 * t) ∧ Nat.Prime (1110 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1111 (hp : Nat.Prime 1111) (hq : ¬ Nat.Prime (2 * 1111 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1111 ∧ Nat.Prime (1111 - 6 * t) ∧ Nat.Prime (1111 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1112 (hp : Nat.Prime 1112) (hq : ¬ Nat.Prime (2 * 1112 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1112 ∧ Nat.Prime (1112 - 6 * t) ∧ Nat.Prime (1112 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1113 (hp : Nat.Prime 1113) (hq : ¬ Nat.Prime (2 * 1113 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1113 ∧ Nat.Prime (1113 - 6 * t) ∧ Nat.Prime (1113 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1114 (hp : Nat.Prime 1114) (hq : ¬ Nat.Prime (2 * 1114 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1114 ∧ Nat.Prime (1114 - 6 * t) ∧ Nat.Prime (1114 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1115 (hp : Nat.Prime 1115) (hq : ¬ Nat.Prime (2 * 1115 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1115 ∧ Nat.Prime (1115 - 6 * t) ∧ Nat.Prime (1115 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1116 (hp : Nat.Prime 1116) (hq : ¬ Nat.Prime (2 * 1116 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1116 ∧ Nat.Prime (1116 - 6 * t) ∧ Nat.Prime (1116 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1117 (hp : Nat.Prime 1117) (hq : ¬ Nat.Prime (2 * 1117 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1117 ∧ Nat.Prime (1117 - 6 * t) ∧ Nat.Prime (1117 + 6 * t) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 (hp : Nat.Prime 1118) (hq : ¬ Nat.Prime (2 * 1118 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1118 ∧ Nat.Prime (1118 - 6 * t) ∧ Nat.Prime (1118 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1119 (hp : Nat.Prime 1119) (hq : ¬ Nat.Prime (2 * 1119 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1119 ∧ Nat.Prime (1119 - 6 * t) ∧ Nat.Prime (1119 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1120 (hp : Nat.Prime 1120) (hq : ¬ Nat.Prime (2 * 1120 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1120 ∧ Nat.Prime (1120 - 6 * t) ∧ Nat.Prime (1120 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1121 (hp : Nat.Prime 1121) (hq : ¬ Nat.Prime (2 * 1121 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1121 ∧ Nat.Prime (1121 - 6 * t) ∧ Nat.Prime (1121 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1122 (hp : Nat.Prime 1122) (hq : ¬ Nat.Prime (2 * 1122 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1122 ∧ Nat.Prime (1122 - 6 * t) ∧ Nat.Prime (1122 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1123 (hp : Nat.Prime 1123) (hq : ¬ Nat.Prime (2 * 1123 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1123 ∧ Nat.Prime (1123 - 6 * t) ∧ Nat.Prime (1123 + 6 * t) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 (hp : Nat.Prime 1124) (hq : ¬ Nat.Prime (2 * 1124 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1124 ∧ Nat.Prime (1124 - 6 * t) ∧ Nat.Prime (1124 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1125 (hp : Nat.Prime 1125) (hq : ¬ Nat.Prime (2 * 1125 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1125 ∧ Nat.Prime (1125 - 6 * t) ∧ Nat.Prime (1125 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1126 (hp : Nat.Prime 1126) (hq : ¬ Nat.Prime (2 * 1126 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1126 ∧ Nat.Prime (1126 - 6 * t) ∧ Nat.Prime (1126 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1127 (hp : Nat.Prime 1127) (hq : ¬ Nat.Prime (2 * 1127 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1127 ∧ Nat.Prime (1127 - 6 * t) ∧ Nat.Prime (1127 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1128 (hp : Nat.Prime 1128) (hq : ¬ Nat.Prime (2 * 1128 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1128 ∧ Nat.Prime (1128 - 6 * t) ∧ Nat.Prime (1128 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1129 (hp : Nat.Prime 1129) (hq : ¬ Nat.Prime (2 * 1129 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1129 ∧ Nat.Prime (1129 - 6 * t) ∧ Nat.Prime (1129 + 6 * t) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 (hp : Nat.Prime 1130) (hq : ¬ Nat.Prime (2 * 1130 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1130 ∧ Nat.Prime (1130 - 6 * t) ∧ Nat.Prime (1130 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1131 (hp : Nat.Prime 1131) (hq : ¬ Nat.Prime (2 * 1131 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1131 ∧ Nat.Prime (1131 - 6 * t) ∧ Nat.Prime (1131 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1132 (hp : Nat.Prime 1132) (hq : ¬ Nat.Prime (2 * 1132 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1132 ∧ Nat.Prime (1132 - 6 * t) ∧ Nat.Prime (1132 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1133 (hp : Nat.Prime 1133) (hq : ¬ Nat.Prime (2 * 1133 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1133 ∧ Nat.Prime (1133 - 6 * t) ∧ Nat.Prime (1133 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1134 (hp : Nat.Prime 1134) (hq : ¬ Nat.Prime (2 * 1134 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1134 ∧ Nat.Prime (1134 - 6 * t) ∧ Nat.Prime (1134 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1135 (hp : Nat.Prime 1135) (hq : ¬ Nat.Prime (2 * 1135 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1135 ∧ Nat.Prime (1135 - 6 * t) ∧ Nat.Prime (1135 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1136 (hp : Nat.Prime 1136) (hq : ¬ Nat.Prime (2 * 1136 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1136 ∧ Nat.Prime (1136 - 6 * t) ∧ Nat.Prime (1136 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1137 (hp : Nat.Prime 1137) (hq : ¬ Nat.Prime (2 * 1137 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1137 ∧ Nat.Prime (1137 - 6 * t) ∧ Nat.Prime (1137 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1138 (hp : Nat.Prime 1138) (hq : ¬ Nat.Prime (2 * 1138 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1138 ∧ Nat.Prime (1138 - 6 * t) ∧ Nat.Prime (1138 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1139 (hp : Nat.Prime 1139) (hq : ¬ Nat.Prime (2 * 1139 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1139 ∧ Nat.Prime (1139 - 6 * t) ∧ Nat.Prime (1139 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1140 (hp : Nat.Prime 1140) (hq : ¬ Nat.Prime (2 * 1140 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1140 ∧ Nat.Prime (1140 - 6 * t) ∧ Nat.Prime (1140 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1141 (hp : Nat.Prime 1141) (hq : ¬ Nat.Prime (2 * 1141 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1141 ∧ Nat.Prime (1141 - 6 * t) ∧ Nat.Prime (1141 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1142 (hp : Nat.Prime 1142) (hq : ¬ Nat.Prime (2 * 1142 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1142 ∧ Nat.Prime (1142 - 6 * t) ∧ Nat.Prime (1142 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1143 (hp : Nat.Prime 1143) (hq : ¬ Nat.Prime (2 * 1143 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1143 ∧ Nat.Prime (1143 - 6 * t) ∧ Nat.Prime (1143 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1144 (hp : Nat.Prime 1144) (hq : ¬ Nat.Prime (2 * 1144 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1144 ∧ Nat.Prime (1144 - 6 * t) ∧ Nat.Prime (1144 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1145 (hp : Nat.Prime 1145) (hq : ¬ Nat.Prime (2 * 1145 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1145 ∧ Nat.Prime (1145 - 6 * t) ∧ Nat.Prime (1145 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1146 (hp : Nat.Prime 1146) (hq : ¬ Nat.Prime (2 * 1146 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1146 ∧ Nat.Prime (1146 - 6 * t) ∧ Nat.Prime (1146 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1147 (hp : Nat.Prime 1147) (hq : ¬ Nat.Prime (2 * 1147 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1147 ∧ Nat.Prime (1147 - 6 * t) ∧ Nat.Prime (1147 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1148 (hp : Nat.Prime 1148) (hq : ¬ Nat.Prime (2 * 1148 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1148 ∧ Nat.Prime (1148 - 6 * t) ∧ Nat.Prime (1148 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1149 (hp : Nat.Prime 1149) (hq : ¬ Nat.Prime (2 * 1149 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1149 ∧ Nat.Prime (1149 - 6 * t) ∧ Nat.Prime (1149 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1150 (hp : Nat.Prime 1150) (hq : ¬ Nat.Prime (2 * 1150 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1150 ∧ Nat.Prime (1150 - 6 * t) ∧ Nat.Prime (1150 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1151 (hp : Nat.Prime 1151) (hq : ¬ Nat.Prime (2 * 1151 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1151 ∧ Nat.Prime (1151 - 6 * t) ∧ Nat.Prime (1151 + 6 * t) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 (hp : Nat.Prime 1152) (hq : ¬ Nat.Prime (2 * 1152 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1152 ∧ Nat.Prime (1152 - 6 * t) ∧ Nat.Prime (1152 + 6 * t) :=
  absurd hp (by norm_num)
private theorem exists_1153 (hp : Nat.Prime 1153) (hq : ¬ Nat.Prime (2 * 1153 - 3)) : ∃ t : ℕ, 0 < t ∧ 6 * t < 1153 ∧ Nat.Prime (1153 - 6 * t) ∧ Nat.Prime (1153 + 6 * t) :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1004_1023 (n : ℕ) (hlo : 1004 ≤ n) (hhi : n ≤ 1023) (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact exists_1004 hp hq
  · exact exists_1005 hp hq
  · exact exists_1006 hp hq
  · exact exists_1007 hp hq
  · exact exists_1008 hp hq
  · exact exists_1009 hp hq
  · exact exists_1010 hp hq
  · exact exists_1011 hp hq
  · exact exists_1012 hp hq
  · exact exists_1013 hp hq
  · exact exists_1014 hp hq
  · exact exists_1015 hp hq
  · exact exists_1016 hp hq
  · exact exists_1017 hp hq
  · exact exists_1018 hp hq
  · exact exists_1019 hp hq
  · exact exists_1020 hp hq
  · exact exists_1021 hp hq
  · exact exists_1022 hp hq
  · exact exists_1023 hp hq
private theorem exists_block_1024_1043 (n : ℕ) (hlo : 1024 ≤ n) (hhi : n ≤ 1043) (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact exists_1024 hp hq
  · exact exists_1025 hp hq
  · exact exists_1026 hp hq
  · exact exists_1027 hp hq
  · exact exists_1028 hp hq
  · exact exists_1029 hp hq
  · exact exists_1030 hp hq
  · exact exists_1031 hp hq
  · exact exists_1032 hp hq
  · exact exists_1033 hp hq
  · exact exists_1034 hp hq
  · exact exists_1035 hp hq
  · exact exists_1036 hp hq
  · exact exists_1037 hp hq
  · exact exists_1038 hp hq
  · exact exists_1039 hp hq
  · exact exists_1040 hp hq
  · exact exists_1041 hp hq
  · exact exists_1042 hp hq
  · exact exists_1043 hp hq
private theorem exists_block_1044_1063 (n : ℕ) (hlo : 1044 ≤ n) (hhi : n ≤ 1063) (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact exists_1044 hp hq
  · exact exists_1045 hp hq
  · exact exists_1046 hp hq
  · exact exists_1047 hp hq
  · exact exists_1048 hp hq
  · exact exists_1049 hp hq
  · exact exists_1050 hp hq
  · exact exists_1051 hp hq
  · exact exists_1052 hp hq
  · exact exists_1053 hp hq
  · exact exists_1054 hp hq
  · exact exists_1055 hp hq
  · exact exists_1056 hp hq
  · exact exists_1057 hp hq
  · exact exists_1058 hp hq
  · exact exists_1059 hp hq
  · exact exists_1060 hp hq
  · exact exists_1061 hp hq
  · exact exists_1062 hp hq
  · exact exists_1063 hp hq
private theorem exists_block_1064_1083 (n : ℕ) (hlo : 1064 ≤ n) (hhi : n ≤ 1083) (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact exists_1064 hp hq
  · exact exists_1065 hp hq
  · exact exists_1066 hp hq
  · exact exists_1067 hp hq
  · exact exists_1068 hp hq
  · exact exists_1069 hp hq
  · exact exists_1070 hp hq
  · exact exists_1071 hp hq
  · exact exists_1072 hp hq
  · exact exists_1073 hp hq
  · exact exists_1074 hp hq
  · exact exists_1075 hp hq
  · exact exists_1076 hp hq
  · exact exists_1077 hp hq
  · exact exists_1078 hp hq
  · exact exists_1079 hp hq
  · exact exists_1080 hp hq
  · exact exists_1081 hp hq
  · exact exists_1082 hp hq
  · exact exists_1083 hp hq
private theorem exists_block_1084_1103 (n : ℕ) (hlo : 1084 ≤ n) (hhi : n ≤ 1103) (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact exists_1084 hp hq
  · exact exists_1085 hp hq
  · exact exists_1086 hp hq
  · exact exists_1087 hp hq
  · exact exists_1088 hp hq
  · exact exists_1089 hp hq
  · exact exists_1090 hp hq
  · exact exists_1091 hp hq
  · exact exists_1092 hp hq
  · exact exists_1093 hp hq
  · exact exists_1094 hp hq
  · exact exists_1095 hp hq
  · exact exists_1096 hp hq
  · exact exists_1097 hp hq
  · exact exists_1098 hp hq
  · exact exists_1099 hp hq
  · exact exists_1100 hp hq
  · exact exists_1101 hp hq
  · exact exists_1102 hp hq
  · exact exists_1103 hp hq
private theorem exists_block_1104_1123 (n : ℕ) (hlo : 1104 ≤ n) (hhi : n ≤ 1123) (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact exists_1104 hp hq
  · exact exists_1105 hp hq
  · exact exists_1106 hp hq
  · exact exists_1107 hp hq
  · exact exists_1108 hp hq
  · exact exists_1109 hp hq
  · exact exists_1110 hp hq
  · exact exists_1111 hp hq
  · exact exists_1112 hp hq
  · exact exists_1113 hp hq
  · exact exists_1114 hp hq
  · exact exists_1115 hp hq
  · exact exists_1116 hp hq
  · exact exists_1117 hp hq
  · exact exists_1118 hp hq
  · exact exists_1119 hp hq
  · exact exists_1120 hp hq
  · exact exists_1121 hp hq
  · exact exists_1122 hp hq
  · exact exists_1123 hp hq
private theorem exists_block_1124_1143 (n : ℕ) (hlo : 1124 ≤ n) (hhi : n ≤ 1143) (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact exists_1124 hp hq
  · exact exists_1125 hp hq
  · exact exists_1126 hp hq
  · exact exists_1127 hp hq
  · exact exists_1128 hp hq
  · exact exists_1129 hp hq
  · exact exists_1130 hp hq
  · exact exists_1131 hp hq
  · exact exists_1132 hp hq
  · exact exists_1133 hp hq
  · exact exists_1134 hp hq
  · exact exists_1135 hp hq
  · exact exists_1136 hp hq
  · exact exists_1137 hp hq
  · exact exists_1138 hp hq
  · exact exists_1139 hp hq
  · exact exists_1140 hp hq
  · exact exists_1141 hp hq
  · exact exists_1142 hp hq
  · exact exists_1143 hp hq
private theorem exists_block_1144_1153 (n : ℕ) (hlo : 1144 ≤ n) (hhi : n ≤ 1153) (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact exists_1144 hp hq
  · exact exists_1145 hp hq
  · exact exists_1146 hp hq
  · exact exists_1147 hp hq
  · exact exists_1148 hp hq
  · exact exists_1149 hp hq
  · exact exists_1150 hp hq
  · exact exists_1151 hp hq
  · exact exists_1152 hp hq
  · exact exists_1153 hp hq

private theorem exists_of_range (n : ℕ) (hn : 1003 < n) (hN : n ≤ 1153) (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  rcases Nat.lt_or_ge n 1024 with h1024 | h1024
  · exact exists_block_1004_1023 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1024) hp hq
  rcases Nat.lt_or_ge n 1044 with h1044 | h1044
  · exact exists_block_1024_1043 n h1024 (Nat.lt_succ_iff.mp h1044) hp hq
  rcases Nat.lt_or_ge n 1064 with h1064 | h1064
  · exact exists_block_1044_1063 n h1044 (Nat.lt_succ_iff.mp h1064) hp hq
  rcases Nat.lt_or_ge n 1084 with h1084 | h1084
  · exact exists_block_1064_1083 n h1064 (Nat.lt_succ_iff.mp h1084) hp hq
  rcases Nat.lt_or_ge n 1104 with h1104 | h1104
  · exact exists_block_1084_1103 n h1084 (Nat.lt_succ_iff.mp h1104) hp hq
  rcases Nat.lt_or_ge n 1124 with h1124 | h1124
  · exact exists_block_1104_1123 n h1104 (Nat.lt_succ_iff.mp h1124) hp hq
  rcases Nat.lt_or_ge n 1144 with h1144 | h1144
  · exact exists_block_1124_1143 n h1124 (Nat.lt_succ_iff.mp h1144) hp hq
  exact exists_block_1144_1153 n h1144 hN hp hq

def H1 : Prop :=
  ∀ n : ℕ, 1003 < n → n ≤ 1153 → Nat.Prime n → ¬ Nat.Prime (2 * n - 3) → ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t)

def H2 : Prop :=
  ∀ n : ℕ, 1153 < n → Nat.Prime n → ¬ Nat.Prime (2 * n - 3) → ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t)

theorem H1_holds : H1 := by
  intro n hn hN hp hq
  exact exists_of_range n hn hN hp hq

theorem main : H1 → H2 → OMA.R_oeis_a082467_R1_H2_R1.H2 := by
  intro h1 h2 n hl hp hq
  rcases Nat.lt_or_ge 1153 n with h | h
  · exact h2 n h hp hq
  · exact h1 n hl h hp hq

end OMA.R_oeis_a082467_R1_H2_R1_H2_R1
