import OMAReductions.R_oeis_a196660_R1_H2_R2
import Mathlib

/-
  Every even n with 1001 < n ≤ 1151 and n - 1 composite has a prime p < n^2 with n ∣ p + 1.
  The leftover is every such n > 1151.
-/

namespace OMA.R_oeis_a196660_R1_H2_R2_H2_R1

private theorem exists_1002 (he : Even 1002) (hd : (4 ∣ 1002 ∨ 1002 ≤ 2002)) (hc : ¬ Nat.Prime (1002 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1002 ∣ p + 1 ∧ p < 1002 * 1002 :=
  ⟨2003, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1003 (he : Even 1003) (hd : (4 ∣ 1003 ∨ 1003 ≤ 2002)) (hc : ¬ Nat.Prime (1003 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1003 ∣ p + 1 ∧ p < 1003 * 1003 :=
  absurd he (by decide)
private theorem exists_1004 (he : Even 1004) (hd : (4 ∣ 1004 ∨ 1004 ≤ 2002)) (hc : ¬ Nat.Prime (1004 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1004 ∣ p + 1 ∧ p < 1004 * 1004 :=
  ⟨3011, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1005 (he : Even 1005) (hd : (4 ∣ 1005 ∨ 1005 ≤ 2002)) (hc : ¬ Nat.Prime (1005 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1005 ∣ p + 1 ∧ p < 1005 * 1005 :=
  absurd he (by decide)
private theorem exists_1006 (he : Even 1006) (hd : (4 ∣ 1006 ∨ 1006 ≤ 2002)) (hc : ¬ Nat.Prime (1006 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1006 ∣ p + 1 ∧ p < 1006 * 1006 :=
  ⟨2011, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1007 (he : Even 1007) (hd : (4 ∣ 1007 ∨ 1007 ≤ 2002)) (hc : ¬ Nat.Prime (1007 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1007 ∣ p + 1 ∧ p < 1007 * 1007 :=
  absurd he (by decide)
private theorem exists_1008 (he : Even 1008) (hd : (4 ∣ 1008 ∨ 1008 ≤ 2002)) (hc : ¬ Nat.Prime (1008 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1008 ∣ p + 1 ∧ p < 1008 * 1008 :=
  ⟨3023, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1009 (he : Even 1009) (hd : (4 ∣ 1009 ∨ 1009 ≤ 2002)) (hc : ¬ Nat.Prime (1009 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1009 ∣ p + 1 ∧ p < 1009 * 1009 :=
  absurd he (by decide)
private theorem exists_1010 (he : Even 1010) (hd : (4 ∣ 1010 ∨ 1010 ≤ 2002)) (hc : ¬ Nat.Prime (1010 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1010 ∣ p + 1 ∧ p < 1010 * 1010 :=
  (hc (by norm_num)).elim
private theorem exists_1011 (he : Even 1011) (hd : (4 ∣ 1011 ∨ 1011 ≤ 2002)) (hc : ¬ Nat.Prime (1011 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1011 ∣ p + 1 ∧ p < 1011 * 1011 :=
  absurd he (by decide)
private theorem exists_1012 (he : Even 1012) (hd : (4 ∣ 1012 ∨ 1012 ≤ 2002)) (hc : ¬ Nat.Prime (1012 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1012 ∣ p + 1 ∧ p < 1012 * 1012 :=
  ⟨5059, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1013 (he : Even 1013) (hd : (4 ∣ 1013 ∨ 1013 ≤ 2002)) (hc : ¬ Nat.Prime (1013 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1013 ∣ p + 1 ∧ p < 1013 * 1013 :=
  absurd he (by decide)
private theorem exists_1014 (he : Even 1014) (hd : (4 ∣ 1014 ∨ 1014 ≤ 2002)) (hc : ¬ Nat.Prime (1014 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1014 ∣ p + 1 ∧ p < 1014 * 1014 :=
  (hc (by norm_num)).elim
private theorem exists_1015 (he : Even 1015) (hd : (4 ∣ 1015 ∨ 1015 ≤ 2002)) (hc : ¬ Nat.Prime (1015 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1015 ∣ p + 1 ∧ p < 1015 * 1015 :=
  absurd he (by decide)
private theorem exists_1016 (he : Even 1016) (hd : (4 ∣ 1016 ∨ 1016 ≤ 2002)) (hc : ¬ Nat.Prime (1016 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1016 ∣ p + 1 ∧ p < 1016 * 1016 :=
  ⟨10159, by norm_num, ⟨10, by norm_num⟩, by norm_num⟩
private theorem exists_1017 (he : Even 1017) (hd : (4 ∣ 1017 ∨ 1017 ≤ 2002)) (hc : ¬ Nat.Prime (1017 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1017 ∣ p + 1 ∧ p < 1017 * 1017 :=
  absurd he (by decide)
private theorem exists_1018 (he : Even 1018) (hd : (4 ∣ 1018 ∨ 1018 ≤ 2002)) (hc : ¬ Nat.Prime (1018 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1018 ∣ p + 1 ∧ p < 1018 * 1018 :=
  ⟨9161, by norm_num, ⟨9, by norm_num⟩, by norm_num⟩
private theorem exists_1019 (he : Even 1019) (hd : (4 ∣ 1019 ∨ 1019 ≤ 2002)) (hc : ¬ Nat.Prime (1019 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1019 ∣ p + 1 ∧ p < 1019 * 1019 :=
  absurd he (by decide)
private theorem exists_1020 (he : Even 1020) (hd : (4 ∣ 1020 ∨ 1020 ≤ 2002)) (hc : ¬ Nat.Prime (1020 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1020 ∣ p + 1 ∧ p < 1020 * 1020 :=
  (hc (by norm_num)).elim
private theorem exists_1021 (he : Even 1021) (hd : (4 ∣ 1021 ∨ 1021 ≤ 2002)) (hc : ¬ Nat.Prime (1021 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1021 ∣ p + 1 ∧ p < 1021 * 1021 :=
  absurd he (by decide)
private theorem exists_1022 (he : Even 1022) (hd : (4 ∣ 1022 ∨ 1022 ≤ 2002)) (hc : ¬ Nat.Prime (1022 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1022 ∣ p + 1 ∧ p < 1022 * 1022 :=
  (hc (by norm_num)).elim
private theorem exists_1023 (he : Even 1023) (hd : (4 ∣ 1023 ∨ 1023 ≤ 2002)) (hc : ¬ Nat.Prime (1023 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1023 ∣ p + 1 ∧ p < 1023 * 1023 :=
  absurd he (by decide)
private theorem exists_1024 (he : Even 1024) (hd : (4 ∣ 1024 ∨ 1024 ≤ 2002)) (hc : ¬ Nat.Prime (1024 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1024 ∣ p + 1 ∧ p < 1024 * 1024 :=
  ⟨5119, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1025 (he : Even 1025) (hd : (4 ∣ 1025 ∨ 1025 ≤ 2002)) (hc : ¬ Nat.Prime (1025 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1025 ∣ p + 1 ∧ p < 1025 * 1025 :=
  absurd he (by decide)
private theorem exists_1026 (he : Even 1026) (hd : (4 ∣ 1026 ∨ 1026 ≤ 2002)) (hc : ¬ Nat.Prime (1026 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1026 ∣ p + 1 ∧ p < 1026 * 1026 :=
  ⟨10259, by norm_num, ⟨10, by norm_num⟩, by norm_num⟩
private theorem exists_1027 (he : Even 1027) (hd : (4 ∣ 1027 ∨ 1027 ≤ 2002)) (hc : ¬ Nat.Prime (1027 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1027 ∣ p + 1 ∧ p < 1027 * 1027 :=
  absurd he (by decide)
private theorem exists_1028 (he : Even 1028) (hd : (4 ∣ 1028 ∨ 1028 ≤ 2002)) (hc : ¬ Nat.Prime (1028 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1028 ∣ p + 1 ∧ p < 1028 * 1028 :=
  ⟨3083, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1029 (he : Even 1029) (hd : (4 ∣ 1029 ∨ 1029 ≤ 2002)) (hc : ¬ Nat.Prime (1029 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1029 ∣ p + 1 ∧ p < 1029 * 1029 :=
  absurd he (by decide)
private theorem exists_1030 (he : Even 1030) (hd : (4 ∣ 1030 ∨ 1030 ≤ 2002)) (hc : ¬ Nat.Prime (1030 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1030 ∣ p + 1 ∧ p < 1030 * 1030 :=
  ⟨3089, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1031 (he : Even 1031) (hd : (4 ∣ 1031 ∨ 1031 ≤ 2002)) (hc : ¬ Nat.Prime (1031 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1031 ∣ p + 1 ∧ p < 1031 * 1031 :=
  absurd he (by decide)
private theorem exists_1032 (he : Even 1032) (hd : (4 ∣ 1032 ∨ 1032 ≤ 2002)) (hc : ¬ Nat.Prime (1032 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1032 ∣ p + 1 ∧ p < 1032 * 1032 :=
  (hc (by norm_num)).elim
private theorem exists_1033 (he : Even 1033) (hd : (4 ∣ 1033 ∨ 1033 ≤ 2002)) (hc : ¬ Nat.Prime (1033 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1033 ∣ p + 1 ∧ p < 1033 * 1033 :=
  absurd he (by decide)
private theorem exists_1034 (he : Even 1034) (hd : (4 ∣ 1034 ∨ 1034 ≤ 2002)) (hc : ¬ Nat.Prime (1034 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1034 ∣ p + 1 ∧ p < 1034 * 1034 :=
  (hc (by norm_num)).elim
private theorem exists_1035 (he : Even 1035) (hd : (4 ∣ 1035 ∨ 1035 ≤ 2002)) (hc : ¬ Nat.Prime (1035 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1035 ∣ p + 1 ∧ p < 1035 * 1035 :=
  absurd he (by decide)
private theorem exists_1036 (he : Even 1036) (hd : (4 ∣ 1036 ∨ 1036 ≤ 2002)) (hc : ¬ Nat.Prime (1036 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1036 ∣ p + 1 ∧ p < 1036 * 1036 :=
  ⟨5179, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1037 (he : Even 1037) (hd : (4 ∣ 1037 ∨ 1037 ≤ 2002)) (hc : ¬ Nat.Prime (1037 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1037 ∣ p + 1 ∧ p < 1037 * 1037 :=
  absurd he (by decide)
private theorem exists_1038 (he : Even 1038) (hd : (4 ∣ 1038 ∨ 1038 ≤ 2002)) (hc : ¬ Nat.Prime (1038 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1038 ∣ p + 1 ∧ p < 1038 * 1038 :=
  ⟨5189, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1039 (he : Even 1039) (hd : (4 ∣ 1039 ∨ 1039 ≤ 2002)) (hc : ¬ Nat.Prime (1039 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1039 ∣ p + 1 ∧ p < 1039 * 1039 :=
  absurd he (by decide)
private theorem exists_1040 (he : Even 1040) (hd : (4 ∣ 1040 ∨ 1040 ≤ 2002)) (hc : ¬ Nat.Prime (1040 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1040 ∣ p + 1 ∧ p < 1040 * 1040 :=
  (hc (by norm_num)).elim
private theorem exists_1041 (he : Even 1041) (hd : (4 ∣ 1041 ∨ 1041 ≤ 2002)) (hc : ¬ Nat.Prime (1041 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1041 ∣ p + 1 ∧ p < 1041 * 1041 :=
  absurd he (by decide)
private theorem exists_1042 (he : Even 1042) (hd : (4 ∣ 1042 ∨ 1042 ≤ 2002)) (hc : ¬ Nat.Prime (1042 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1042 ∣ p + 1 ∧ p < 1042 * 1042 :=
  ⟨2083, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1043 (he : Even 1043) (hd : (4 ∣ 1043 ∨ 1043 ≤ 2002)) (hc : ¬ Nat.Prime (1043 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1043 ∣ p + 1 ∧ p < 1043 * 1043 :=
  absurd he (by decide)
private theorem exists_1044 (he : Even 1044) (hd : (4 ∣ 1044 ∨ 1044 ≤ 2002)) (hc : ¬ Nat.Prime (1044 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1044 ∣ p + 1 ∧ p < 1044 * 1044 :=
  ⟨2087, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1045 (he : Even 1045) (hd : (4 ∣ 1045 ∨ 1045 ≤ 2002)) (hc : ¬ Nat.Prime (1045 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1045 ∣ p + 1 ∧ p < 1045 * 1045 :=
  absurd he (by decide)
private theorem exists_1046 (he : Even 1046) (hd : (4 ∣ 1046 ∨ 1046 ≤ 2002)) (hc : ¬ Nat.Prime (1046 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1046 ∣ p + 1 ∧ p < 1046 * 1046 :=
  ⟨3137, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1047 (he : Even 1047) (hd : (4 ∣ 1047 ∨ 1047 ≤ 2002)) (hc : ¬ Nat.Prime (1047 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1047 ∣ p + 1 ∧ p < 1047 * 1047 :=
  absurd he (by decide)
private theorem exists_1048 (he : Even 1048) (hd : (4 ∣ 1048 ∨ 1048 ≤ 2002)) (hc : ¬ Nat.Prime (1048 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1048 ∣ p + 1 ∧ p < 1048 * 1048 :=
  ⟨6287, by norm_num, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_1049 (he : Even 1049) (hd : (4 ∣ 1049 ∨ 1049 ≤ 2002)) (hc : ¬ Nat.Prime (1049 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1049 ∣ p + 1 ∧ p < 1049 * 1049 :=
  absurd he (by decide)
private theorem exists_1050 (he : Even 1050) (hd : (4 ∣ 1050 ∨ 1050 ≤ 2002)) (hc : ¬ Nat.Prime (1050 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1050 ∣ p + 1 ∧ p < 1050 * 1050 :=
  (hc (by norm_num)).elim
private theorem exists_1051 (he : Even 1051) (hd : (4 ∣ 1051 ∨ 1051 ≤ 2002)) (hc : ¬ Nat.Prime (1051 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1051 ∣ p + 1 ∧ p < 1051 * 1051 :=
  absurd he (by decide)
private theorem exists_1052 (he : Even 1052) (hd : (4 ∣ 1052 ∨ 1052 ≤ 2002)) (hc : ¬ Nat.Prime (1052 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1052 ∣ p + 1 ∧ p < 1052 * 1052 :=
  (hc (by norm_num)).elim
private theorem exists_1053 (he : Even 1053) (hd : (4 ∣ 1053 ∨ 1053 ≤ 2002)) (hc : ¬ Nat.Prime (1053 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1053 ∣ p + 1 ∧ p < 1053 * 1053 :=
  absurd he (by decide)
private theorem exists_1054 (he : Even 1054) (hd : (4 ∣ 1054 ∨ 1054 ≤ 2002)) (hc : ¬ Nat.Prime (1054 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1054 ∣ p + 1 ∧ p < 1054 * 1054 :=
  ⟨6323, by norm_num, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_1055 (he : Even 1055) (hd : (4 ∣ 1055 ∨ 1055 ≤ 2002)) (hc : ¬ Nat.Prime (1055 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1055 ∣ p + 1 ∧ p < 1055 * 1055 :=
  absurd he (by decide)
private theorem exists_1056 (he : Even 1056) (hd : (4 ∣ 1056 ∨ 1056 ≤ 2002)) (hc : ¬ Nat.Prime (1056 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1056 ∣ p + 1 ∧ p < 1056 * 1056 :=
  ⟨2111, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1057 (he : Even 1057) (hd : (4 ∣ 1057 ∨ 1057 ≤ 2002)) (hc : ¬ Nat.Prime (1057 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1057 ∣ p + 1 ∧ p < 1057 * 1057 :=
  absurd he (by decide)
private theorem exists_1058 (he : Even 1058) (hd : (4 ∣ 1058 ∨ 1058 ≤ 2002)) (hc : ¬ Nat.Prime (1058 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1058 ∣ p + 1 ∧ p < 1058 * 1058 :=
  ⟨4231, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1059 (he : Even 1059) (hd : (4 ∣ 1059 ∨ 1059 ≤ 2002)) (hc : ¬ Nat.Prime (1059 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1059 ∣ p + 1 ∧ p < 1059 * 1059 :=
  absurd he (by decide)
private theorem exists_1060 (he : Even 1060) (hd : (4 ∣ 1060 ∨ 1060 ≤ 2002)) (hc : ¬ Nat.Prime (1060 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1060 ∣ p + 1 ∧ p < 1060 * 1060 :=
  ⟨6359, by norm_num, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_1061 (he : Even 1061) (hd : (4 ∣ 1061 ∨ 1061 ≤ 2002)) (hc : ¬ Nat.Prime (1061 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1061 ∣ p + 1 ∧ p < 1061 * 1061 :=
  absurd he (by decide)
private theorem exists_1062 (he : Even 1062) (hd : (4 ∣ 1062 ∨ 1062 ≤ 2002)) (hc : ¬ Nat.Prime (1062 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1062 ∣ p + 1 ∧ p < 1062 * 1062 :=
  (hc (by norm_num)).elim
private theorem exists_1063 (he : Even 1063) (hd : (4 ∣ 1063 ∨ 1063 ≤ 2002)) (hc : ¬ Nat.Prime (1063 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1063 ∣ p + 1 ∧ p < 1063 * 1063 :=
  absurd he (by decide)
private theorem exists_1064 (he : Even 1064) (hd : (4 ∣ 1064 ∨ 1064 ≤ 2002)) (hc : ¬ Nat.Prime (1064 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1064 ∣ p + 1 ∧ p < 1064 * 1064 :=
  (hc (by norm_num)).elim
private theorem exists_1065 (he : Even 1065) (hd : (4 ∣ 1065 ∨ 1065 ≤ 2002)) (hc : ¬ Nat.Prime (1065 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1065 ∣ p + 1 ∧ p < 1065 * 1065 :=
  absurd he (by decide)
private theorem exists_1066 (he : Even 1066) (hd : (4 ∣ 1066 ∨ 1066 ≤ 2002)) (hc : ¬ Nat.Prime (1066 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1066 ∣ p + 1 ∧ p < 1066 * 1066 :=
  ⟨2131, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1067 (he : Even 1067) (hd : (4 ∣ 1067 ∨ 1067 ≤ 2002)) (hc : ¬ Nat.Prime (1067 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1067 ∣ p + 1 ∧ p < 1067 * 1067 :=
  absurd he (by decide)
private theorem exists_1068 (he : Even 1068) (hd : (4 ∣ 1068 ∨ 1068 ≤ 2002)) (hc : ¬ Nat.Prime (1068 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1068 ∣ p + 1 ∧ p < 1068 * 1068 :=
  ⟨3203, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1069 (he : Even 1069) (hd : (4 ∣ 1069 ∨ 1069 ≤ 2002)) (hc : ¬ Nat.Prime (1069 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1069 ∣ p + 1 ∧ p < 1069 * 1069 :=
  absurd he (by decide)
private theorem exists_1070 (he : Even 1070) (hd : (4 ∣ 1070 ∨ 1070 ≤ 2002)) (hc : ¬ Nat.Prime (1070 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1070 ∣ p + 1 ∧ p < 1070 * 1070 :=
  (hc (by norm_num)).elim
private theorem exists_1071 (he : Even 1071) (hd : (4 ∣ 1071 ∨ 1071 ≤ 2002)) (hc : ¬ Nat.Prime (1071 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1071 ∣ p + 1 ∧ p < 1071 * 1071 :=
  absurd he (by decide)
private theorem exists_1072 (he : Even 1072) (hd : (4 ∣ 1072 ∨ 1072 ≤ 2002)) (hc : ¬ Nat.Prime (1072 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1072 ∣ p + 1 ∧ p < 1072 * 1072 :=
  ⟨2143, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1073 (he : Even 1073) (hd : (4 ∣ 1073 ∨ 1073 ≤ 2002)) (hc : ¬ Nat.Prime (1073 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1073 ∣ p + 1 ∧ p < 1073 * 1073 :=
  absurd he (by decide)
private theorem exists_1074 (he : Even 1074) (hd : (4 ∣ 1074 ∨ 1074 ≤ 2002)) (hc : ¬ Nat.Prime (1074 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1074 ∣ p + 1 ∧ p < 1074 * 1074 :=
  ⟨3221, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1075 (he : Even 1075) (hd : (4 ∣ 1075 ∨ 1075 ≤ 2002)) (hc : ¬ Nat.Prime (1075 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1075 ∣ p + 1 ∧ p < 1075 * 1075 :=
  absurd he (by decide)
private theorem exists_1076 (he : Even 1076) (hd : (4 ∣ 1076 ∨ 1076 ≤ 2002)) (hc : ¬ Nat.Prime (1076 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1076 ∣ p + 1 ∧ p < 1076 * 1076 :=
  ⟨12911, by norm_num, ⟨12, by norm_num⟩, by norm_num⟩
private theorem exists_1077 (he : Even 1077) (hd : (4 ∣ 1077 ∨ 1077 ≤ 2002)) (hc : ¬ Nat.Prime (1077 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1077 ∣ p + 1 ∧ p < 1077 * 1077 :=
  absurd he (by decide)
private theorem exists_1078 (he : Even 1078) (hd : (4 ∣ 1078 ∨ 1078 ≤ 2002)) (hc : ¬ Nat.Prime (1078 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1078 ∣ p + 1 ∧ p < 1078 * 1078 :=
  ⟨8623, by norm_num, ⟨8, by norm_num⟩, by norm_num⟩
private theorem exists_1079 (he : Even 1079) (hd : (4 ∣ 1079 ∨ 1079 ≤ 2002)) (hc : ¬ Nat.Prime (1079 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1079 ∣ p + 1 ∧ p < 1079 * 1079 :=
  absurd he (by decide)
private theorem exists_1080 (he : Even 1080) (hd : (4 ∣ 1080 ∨ 1080 ≤ 2002)) (hc : ¬ Nat.Prime (1080 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1080 ∣ p + 1 ∧ p < 1080 * 1080 :=
  ⟨5399, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1081 (he : Even 1081) (hd : (4 ∣ 1081 ∨ 1081 ≤ 2002)) (hc : ¬ Nat.Prime (1081 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1081 ∣ p + 1 ∧ p < 1081 * 1081 :=
  absurd he (by decide)
private theorem exists_1082 (he : Even 1082) (hd : (4 ∣ 1082 ∨ 1082 ≤ 2002)) (hc : ¬ Nat.Prime (1082 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1082 ∣ p + 1 ∧ p < 1082 * 1082 :=
  ⟨4327, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1083 (he : Even 1083) (hd : (4 ∣ 1083 ∨ 1083 ≤ 2002)) (hc : ¬ Nat.Prime (1083 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1083 ∣ p + 1 ∧ p < 1083 * 1083 :=
  absurd he (by decide)
private theorem exists_1084 (he : Even 1084) (hd : (4 ∣ 1084 ∨ 1084 ≤ 2002)) (hc : ¬ Nat.Prime (1084 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1084 ∣ p + 1 ∧ p < 1084 * 1084 :=
  ⟨3251, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1085 (he : Even 1085) (hd : (4 ∣ 1085 ∨ 1085 ≤ 2002)) (hc : ¬ Nat.Prime (1085 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1085 ∣ p + 1 ∧ p < 1085 * 1085 :=
  absurd he (by decide)
private theorem exists_1086 (he : Even 1086) (hd : (4 ∣ 1086 ∨ 1086 ≤ 2002)) (hc : ¬ Nat.Prime (1086 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1086 ∣ p + 1 ∧ p < 1086 * 1086 :=
  ⟨3257, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1087 (he : Even 1087) (hd : (4 ∣ 1087 ∨ 1087 ≤ 2002)) (hc : ¬ Nat.Prime (1087 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1087 ∣ p + 1 ∧ p < 1087 * 1087 :=
  absurd he (by decide)
private theorem exists_1088 (he : Even 1088) (hd : (4 ∣ 1088 ∨ 1088 ≤ 2002)) (hc : ¬ Nat.Prime (1088 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1088 ∣ p + 1 ∧ p < 1088 * 1088 :=
  (hc (by norm_num)).elim
private theorem exists_1089 (he : Even 1089) (hd : (4 ∣ 1089 ∨ 1089 ≤ 2002)) (hc : ¬ Nat.Prime (1089 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1089 ∣ p + 1 ∧ p < 1089 * 1089 :=
  absurd he (by decide)
private theorem exists_1090 (he : Even 1090) (hd : (4 ∣ 1090 ∨ 1090 ≤ 2002)) (hc : ¬ Nat.Prime (1090 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1090 ∣ p + 1 ∧ p < 1090 * 1090 :=
  ⟨2179, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1091 (he : Even 1091) (hd : (4 ∣ 1091 ∨ 1091 ≤ 2002)) (hc : ¬ Nat.Prime (1091 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1091 ∣ p + 1 ∧ p < 1091 * 1091 :=
  absurd he (by decide)
private theorem exists_1092 (he : Even 1092) (hd : (4 ∣ 1092 ∨ 1092 ≤ 2002)) (hc : ¬ Nat.Prime (1092 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1092 ∣ p + 1 ∧ p < 1092 * 1092 :=
  (hc (by norm_num)).elim
private theorem exists_1093 (he : Even 1093) (hd : (4 ∣ 1093 ∨ 1093 ≤ 2002)) (hc : ¬ Nat.Prime (1093 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1093 ∣ p + 1 ∧ p < 1093 * 1093 :=
  absurd he (by decide)
private theorem exists_1094 (he : Even 1094) (hd : (4 ∣ 1094 ∨ 1094 ≤ 2002)) (hc : ¬ Nat.Prime (1094 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1094 ∣ p + 1 ∧ p < 1094 * 1094 :=
  (hc (by norm_num)).elim
private theorem exists_1095 (he : Even 1095) (hd : (4 ∣ 1095 ∨ 1095 ≤ 2002)) (hc : ¬ Nat.Prime (1095 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1095 ∣ p + 1 ∧ p < 1095 * 1095 :=
  absurd he (by decide)
private theorem exists_1096 (he : Even 1096) (hd : (4 ∣ 1096 ∨ 1096 ≤ 2002)) (hc : ¬ Nat.Prime (1096 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1096 ∣ p + 1 ∧ p < 1096 * 1096 :=
  ⟨5479, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1097 (he : Even 1097) (hd : (4 ∣ 1097 ∨ 1097 ≤ 2002)) (hc : ¬ Nat.Prime (1097 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1097 ∣ p + 1 ∧ p < 1097 * 1097 :=
  absurd he (by decide)
private theorem exists_1098 (he : Even 1098) (hd : (4 ∣ 1098 ∨ 1098 ≤ 2002)) (hc : ¬ Nat.Prime (1098 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1098 ∣ p + 1 ∧ p < 1098 * 1098 :=
  (hc (by norm_num)).elim
private theorem exists_1099 (he : Even 1099) (hd : (4 ∣ 1099 ∨ 1099 ≤ 2002)) (hc : ¬ Nat.Prime (1099 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1099 ∣ p + 1 ∧ p < 1099 * 1099 :=
  absurd he (by decide)
private theorem exists_1100 (he : Even 1100) (hd : (4 ∣ 1100 ∨ 1100 ≤ 2002)) (hc : ¬ Nat.Prime (1100 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1100 ∣ p + 1 ∧ p < 1100 * 1100 :=
  ⟨3299, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1101 (he : Even 1101) (hd : (4 ∣ 1101 ∨ 1101 ≤ 2002)) (hc : ¬ Nat.Prime (1101 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1101 ∣ p + 1 ∧ p < 1101 * 1101 :=
  absurd he (by decide)
private theorem exists_1102 (he : Even 1102) (hd : (4 ∣ 1102 ∨ 1102 ≤ 2002)) (hc : ¬ Nat.Prime (1102 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1102 ∣ p + 1 ∧ p < 1102 * 1102 :=
  ⟨2203, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1103 (he : Even 1103) (hd : (4 ∣ 1103 ∨ 1103 ≤ 2002)) (hc : ¬ Nat.Prime (1103 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1103 ∣ p + 1 ∧ p < 1103 * 1103 :=
  absurd he (by decide)
private theorem exists_1104 (he : Even 1104) (hd : (4 ∣ 1104 ∨ 1104 ≤ 2002)) (hc : ¬ Nat.Prime (1104 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1104 ∣ p + 1 ∧ p < 1104 * 1104 :=
  (hc (by norm_num)).elim
private theorem exists_1105 (he : Even 1105) (hd : (4 ∣ 1105 ∨ 1105 ≤ 2002)) (hc : ¬ Nat.Prime (1105 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1105 ∣ p + 1 ∧ p < 1105 * 1105 :=
  absurd he (by decide)
private theorem exists_1106 (he : Even 1106) (hd : (4 ∣ 1106 ∨ 1106 ≤ 2002)) (hc : ¬ Nat.Prime (1106 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1106 ∣ p + 1 ∧ p < 1106 * 1106 :=
  ⟨4423, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1107 (he : Even 1107) (hd : (4 ∣ 1107 ∨ 1107 ≤ 2002)) (hc : ¬ Nat.Prime (1107 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1107 ∣ p + 1 ∧ p < 1107 * 1107 :=
  absurd he (by decide)
private theorem exists_1108 (he : Even 1108) (hd : (4 ∣ 1108 ∨ 1108 ≤ 2002)) (hc : ¬ Nat.Prime (1108 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1108 ∣ p + 1 ∧ p < 1108 * 1108 :=
  ⟨3323, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1109 (he : Even 1109) (hd : (4 ∣ 1109 ∨ 1109 ≤ 2002)) (hc : ¬ Nat.Prime (1109 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1109 ∣ p + 1 ∧ p < 1109 * 1109 :=
  absurd he (by decide)
private theorem exists_1110 (he : Even 1110) (hd : (4 ∣ 1110 ∨ 1110 ≤ 2002)) (hc : ¬ Nat.Prime (1110 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1110 ∣ p + 1 ∧ p < 1110 * 1110 :=
  (hc (by norm_num)).elim
private theorem exists_1111 (he : Even 1111) (hd : (4 ∣ 1111 ∨ 1111 ≤ 2002)) (hc : ¬ Nat.Prime (1111 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1111 ∣ p + 1 ∧ p < 1111 * 1111 :=
  absurd he (by decide)
private theorem exists_1112 (he : Even 1112) (hd : (4 ∣ 1112 ∨ 1112 ≤ 2002)) (hc : ¬ Nat.Prime (1112 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1112 ∣ p + 1 ∧ p < 1112 * 1112 :=
  ⟨4447, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1113 (he : Even 1113) (hd : (4 ∣ 1113 ∨ 1113 ≤ 2002)) (hc : ¬ Nat.Prime (1113 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1113 ∣ p + 1 ∧ p < 1113 * 1113 :=
  absurd he (by decide)
private theorem exists_1114 (he : Even 1114) (hd : (4 ∣ 1114 ∨ 1114 ≤ 2002)) (hc : ¬ Nat.Prime (1114 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1114 ∣ p + 1 ∧ p < 1114 * 1114 :=
  ⟨5569, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1115 (he : Even 1115) (hd : (4 ∣ 1115 ∨ 1115 ≤ 2002)) (hc : ¬ Nat.Prime (1115 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1115 ∣ p + 1 ∧ p < 1115 * 1115 :=
  absurd he (by decide)
private theorem exists_1116 (he : Even 1116) (hd : (4 ∣ 1116 ∨ 1116 ≤ 2002)) (hc : ¬ Nat.Prime (1116 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1116 ∣ p + 1 ∧ p < 1116 * 1116 :=
  ⟨3347, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1117 (he : Even 1117) (hd : (4 ∣ 1117 ∨ 1117 ≤ 2002)) (hc : ¬ Nat.Prime (1117 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1117 ∣ p + 1 ∧ p < 1117 * 1117 :=
  absurd he (by decide)
private theorem exists_1118 (he : Even 1118) (hd : (4 ∣ 1118 ∨ 1118 ≤ 2002)) (hc : ¬ Nat.Prime (1118 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1118 ∣ p + 1 ∧ p < 1118 * 1118 :=
  (hc (by norm_num)).elim
private theorem exists_1119 (he : Even 1119) (hd : (4 ∣ 1119 ∨ 1119 ≤ 2002)) (hc : ¬ Nat.Prime (1119 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1119 ∣ p + 1 ∧ p < 1119 * 1119 :=
  absurd he (by decide)
private theorem exists_1120 (he : Even 1120) (hd : (4 ∣ 1120 ∨ 1120 ≤ 2002)) (hc : ¬ Nat.Prime (1120 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1120 ∣ p + 1 ∧ p < 1120 * 1120 :=
  ⟨2239, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1121 (he : Even 1121) (hd : (4 ∣ 1121 ∨ 1121 ≤ 2002)) (hc : ¬ Nat.Prime (1121 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1121 ∣ p + 1 ∧ p < 1121 * 1121 :=
  absurd he (by decide)
private theorem exists_1122 (he : Even 1122) (hd : (4 ∣ 1122 ∨ 1122 ≤ 2002)) (hc : ¬ Nat.Prime (1122 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1122 ∣ p + 1 ∧ p < 1122 * 1122 :=
  ⟨2243, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1123 (he : Even 1123) (hd : (4 ∣ 1123 ∨ 1123 ≤ 2002)) (hc : ¬ Nat.Prime (1123 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1123 ∣ p + 1 ∧ p < 1123 * 1123 :=
  absurd he (by decide)
private theorem exists_1124 (he : Even 1124) (hd : (4 ∣ 1124 ∨ 1124 ≤ 2002)) (hc : ¬ Nat.Prime (1124 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1124 ∣ p + 1 ∧ p < 1124 * 1124 :=
  (hc (by norm_num)).elim
private theorem exists_1125 (he : Even 1125) (hd : (4 ∣ 1125 ∨ 1125 ≤ 2002)) (hc : ¬ Nat.Prime (1125 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1125 ∣ p + 1 ∧ p < 1125 * 1125 :=
  absurd he (by decide)
private theorem exists_1126 (he : Even 1126) (hd : (4 ∣ 1126 ∨ 1126 ≤ 2002)) (hc : ¬ Nat.Prime (1126 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1126 ∣ p + 1 ∧ p < 1126 * 1126 :=
  ⟨2251, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1127 (he : Even 1127) (hd : (4 ∣ 1127 ∨ 1127 ≤ 2002)) (hc : ¬ Nat.Prime (1127 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1127 ∣ p + 1 ∧ p < 1127 * 1127 :=
  absurd he (by decide)
private theorem exists_1128 (he : Even 1128) (hd : (4 ∣ 1128 ∨ 1128 ≤ 2002)) (hc : ¬ Nat.Prime (1128 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1128 ∣ p + 1 ∧ p < 1128 * 1128 :=
  ⟨5639, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1129 (he : Even 1129) (hd : (4 ∣ 1129 ∨ 1129 ≤ 2002)) (hc : ¬ Nat.Prime (1129 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1129 ∣ p + 1 ∧ p < 1129 * 1129 :=
  absurd he (by decide)
private theorem exists_1130 (he : Even 1130) (hd : (4 ∣ 1130 ∨ 1130 ≤ 2002)) (hc : ¬ Nat.Prime (1130 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1130 ∣ p + 1 ∧ p < 1130 * 1130 :=
  (hc (by norm_num)).elim
private theorem exists_1131 (he : Even 1131) (hd : (4 ∣ 1131 ∨ 1131 ≤ 2002)) (hc : ¬ Nat.Prime (1131 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1131 ∣ p + 1 ∧ p < 1131 * 1131 :=
  absurd he (by decide)
private theorem exists_1132 (he : Even 1132) (hd : (4 ∣ 1132 ∨ 1132 ≤ 2002)) (hc : ¬ Nat.Prime (1132 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1132 ∣ p + 1 ∧ p < 1132 * 1132 :=
  ⟨5659, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_1133 (he : Even 1133) (hd : (4 ∣ 1133 ∨ 1133 ≤ 2002)) (hc : ¬ Nat.Prime (1133 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1133 ∣ p + 1 ∧ p < 1133 * 1133 :=
  absurd he (by decide)
private theorem exists_1134 (he : Even 1134) (hd : (4 ∣ 1134 ∨ 1134 ≤ 2002)) (hc : ¬ Nat.Prime (1134 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1134 ∣ p + 1 ∧ p < 1134 * 1134 :=
  ⟨2267, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1135 (he : Even 1135) (hd : (4 ∣ 1135 ∨ 1135 ≤ 2002)) (hc : ¬ Nat.Prime (1135 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1135 ∣ p + 1 ∧ p < 1135 * 1135 :=
  absurd he (by decide)
private theorem exists_1136 (he : Even 1136) (hd : (4 ∣ 1136 ∨ 1136 ≤ 2002)) (hc : ¬ Nat.Prime (1136 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1136 ∣ p + 1 ∧ p < 1136 * 1136 :=
  ⟨3407, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1137 (he : Even 1137) (hd : (4 ∣ 1137 ∨ 1137 ≤ 2002)) (hc : ¬ Nat.Prime (1137 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1137 ∣ p + 1 ∧ p < 1137 * 1137 :=
  absurd he (by decide)
private theorem exists_1138 (he : Even 1138) (hd : (4 ∣ 1138 ∨ 1138 ≤ 2002)) (hc : ¬ Nat.Prime (1138 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1138 ∣ p + 1 ∧ p < 1138 * 1138 :=
  ⟨3413, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1139 (he : Even 1139) (hd : (4 ∣ 1139 ∨ 1139 ≤ 2002)) (hc : ¬ Nat.Prime (1139 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1139 ∣ p + 1 ∧ p < 1139 * 1139 :=
  absurd he (by decide)
private theorem exists_1140 (he : Even 1140) (hd : (4 ∣ 1140 ∨ 1140 ≤ 2002)) (hc : ¬ Nat.Prime (1140 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1140 ∣ p + 1 ∧ p < 1140 * 1140 :=
  ⟨10259, by norm_num, ⟨9, by norm_num⟩, by norm_num⟩
private theorem exists_1141 (he : Even 1141) (hd : (4 ∣ 1141 ∨ 1141 ≤ 2002)) (hc : ¬ Nat.Prime (1141 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1141 ∣ p + 1 ∧ p < 1141 * 1141 :=
  absurd he (by decide)
private theorem exists_1142 (he : Even 1142) (hd : (4 ∣ 1142 ∨ 1142 ≤ 2002)) (hc : ¬ Nat.Prime (1142 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1142 ∣ p + 1 ∧ p < 1142 * 1142 :=
  ⟨4567, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1143 (he : Even 1143) (hd : (4 ∣ 1143 ∨ 1143 ≤ 2002)) (hc : ¬ Nat.Prime (1143 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1143 ∣ p + 1 ∧ p < 1143 * 1143 :=
  absurd he (by decide)
private theorem exists_1144 (he : Even 1144) (hd : (4 ∣ 1144 ∨ 1144 ≤ 2002)) (hc : ¬ Nat.Prime (1144 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1144 ∣ p + 1 ∧ p < 1144 * 1144 :=
  ⟨2287, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1145 (he : Even 1145) (hd : (4 ∣ 1145 ∨ 1145 ≤ 2002)) (hc : ¬ Nat.Prime (1145 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1145 ∣ p + 1 ∧ p < 1145 * 1145 :=
  absurd he (by decide)
private theorem exists_1146 (he : Even 1146) (hd : (4 ∣ 1146 ∨ 1146 ≤ 2002)) (hc : ¬ Nat.Prime (1146 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1146 ∣ p + 1 ∧ p < 1146 * 1146 :=
  ⟨4583, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1147 (he : Even 1147) (hd : (4 ∣ 1147 ∨ 1147 ≤ 2002)) (hc : ¬ Nat.Prime (1147 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1147 ∣ p + 1 ∧ p < 1147 * 1147 :=
  absurd he (by decide)
private theorem exists_1148 (he : Even 1148) (hd : (4 ∣ 1148 ∨ 1148 ≤ 2002)) (hc : ¬ Nat.Prime (1148 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1148 ∣ p + 1 ∧ p < 1148 * 1148 :=
  ⟨4591, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1149 (he : Even 1149) (hd : (4 ∣ 1149 ∨ 1149 ≤ 2002)) (hc : ¬ Nat.Prime (1149 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1149 ∣ p + 1 ∧ p < 1149 * 1149 :=
  absurd he (by decide)
private theorem exists_1150 (he : Even 1150) (hd : (4 ∣ 1150 ∨ 1150 ≤ 2002)) (hc : ¬ Nat.Prime (1150 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1150 ∣ p + 1 ∧ p < 1150 * 1150 :=
  ⟨3449, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1151 (he : Even 1151) (hd : (4 ∣ 1151 ∨ 1151 ≤ 2002)) (hc : ¬ Nat.Prime (1151 - 1)) : ∃ p : ℕ, Nat.Prime p ∧ 1151 ∣ p + 1 ∧ p < 1151 * 1151 :=
  absurd he (by decide)
private theorem exists_block_1002_1021 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1021) (he : Even n) (hd : (4 ∣ n ∨ n ≤ 2002)) (hc : ¬ Nat.Prime (n - 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1002 he hd hc
  · exact exists_1003 he hd hc
  · exact exists_1004 he hd hc
  · exact exists_1005 he hd hc
  · exact exists_1006 he hd hc
  · exact exists_1007 he hd hc
  · exact exists_1008 he hd hc
  · exact exists_1009 he hd hc
  · exact exists_1010 he hd hc
  · exact exists_1011 he hd hc
  · exact exists_1012 he hd hc
  · exact exists_1013 he hd hc
  · exact exists_1014 he hd hc
  · exact exists_1015 he hd hc
  · exact exists_1016 he hd hc
  · exact exists_1017 he hd hc
  · exact exists_1018 he hd hc
  · exact exists_1019 he hd hc
  · exact exists_1020 he hd hc
  · exact exists_1021 he hd hc
private theorem exists_block_1022_1041 (n : ℕ) (hlo : 1022 ≤ n) (hhi : n ≤ 1041) (he : Even n) (hd : (4 ∣ n ∨ n ≤ 2002)) (hc : ¬ Nat.Prime (n - 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1022 he hd hc
  · exact exists_1023 he hd hc
  · exact exists_1024 he hd hc
  · exact exists_1025 he hd hc
  · exact exists_1026 he hd hc
  · exact exists_1027 he hd hc
  · exact exists_1028 he hd hc
  · exact exists_1029 he hd hc
  · exact exists_1030 he hd hc
  · exact exists_1031 he hd hc
  · exact exists_1032 he hd hc
  · exact exists_1033 he hd hc
  · exact exists_1034 he hd hc
  · exact exists_1035 he hd hc
  · exact exists_1036 he hd hc
  · exact exists_1037 he hd hc
  · exact exists_1038 he hd hc
  · exact exists_1039 he hd hc
  · exact exists_1040 he hd hc
  · exact exists_1041 he hd hc
private theorem exists_block_1042_1061 (n : ℕ) (hlo : 1042 ≤ n) (hhi : n ≤ 1061) (he : Even n) (hd : (4 ∣ n ∨ n ≤ 2002)) (hc : ¬ Nat.Prime (n - 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1042 he hd hc
  · exact exists_1043 he hd hc
  · exact exists_1044 he hd hc
  · exact exists_1045 he hd hc
  · exact exists_1046 he hd hc
  · exact exists_1047 he hd hc
  · exact exists_1048 he hd hc
  · exact exists_1049 he hd hc
  · exact exists_1050 he hd hc
  · exact exists_1051 he hd hc
  · exact exists_1052 he hd hc
  · exact exists_1053 he hd hc
  · exact exists_1054 he hd hc
  · exact exists_1055 he hd hc
  · exact exists_1056 he hd hc
  · exact exists_1057 he hd hc
  · exact exists_1058 he hd hc
  · exact exists_1059 he hd hc
  · exact exists_1060 he hd hc
  · exact exists_1061 he hd hc
private theorem exists_block_1062_1081 (n : ℕ) (hlo : 1062 ≤ n) (hhi : n ≤ 1081) (he : Even n) (hd : (4 ∣ n ∨ n ≤ 2002)) (hc : ¬ Nat.Prime (n - 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1062 he hd hc
  · exact exists_1063 he hd hc
  · exact exists_1064 he hd hc
  · exact exists_1065 he hd hc
  · exact exists_1066 he hd hc
  · exact exists_1067 he hd hc
  · exact exists_1068 he hd hc
  · exact exists_1069 he hd hc
  · exact exists_1070 he hd hc
  · exact exists_1071 he hd hc
  · exact exists_1072 he hd hc
  · exact exists_1073 he hd hc
  · exact exists_1074 he hd hc
  · exact exists_1075 he hd hc
  · exact exists_1076 he hd hc
  · exact exists_1077 he hd hc
  · exact exists_1078 he hd hc
  · exact exists_1079 he hd hc
  · exact exists_1080 he hd hc
  · exact exists_1081 he hd hc
private theorem exists_block_1082_1101 (n : ℕ) (hlo : 1082 ≤ n) (hhi : n ≤ 1101) (he : Even n) (hd : (4 ∣ n ∨ n ≤ 2002)) (hc : ¬ Nat.Prime (n - 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1082 he hd hc
  · exact exists_1083 he hd hc
  · exact exists_1084 he hd hc
  · exact exists_1085 he hd hc
  · exact exists_1086 he hd hc
  · exact exists_1087 he hd hc
  · exact exists_1088 he hd hc
  · exact exists_1089 he hd hc
  · exact exists_1090 he hd hc
  · exact exists_1091 he hd hc
  · exact exists_1092 he hd hc
  · exact exists_1093 he hd hc
  · exact exists_1094 he hd hc
  · exact exists_1095 he hd hc
  · exact exists_1096 he hd hc
  · exact exists_1097 he hd hc
  · exact exists_1098 he hd hc
  · exact exists_1099 he hd hc
  · exact exists_1100 he hd hc
  · exact exists_1101 he hd hc
private theorem exists_block_1102_1121 (n : ℕ) (hlo : 1102 ≤ n) (hhi : n ≤ 1121) (he : Even n) (hd : (4 ∣ n ∨ n ≤ 2002)) (hc : ¬ Nat.Prime (n - 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1102 he hd hc
  · exact exists_1103 he hd hc
  · exact exists_1104 he hd hc
  · exact exists_1105 he hd hc
  · exact exists_1106 he hd hc
  · exact exists_1107 he hd hc
  · exact exists_1108 he hd hc
  · exact exists_1109 he hd hc
  · exact exists_1110 he hd hc
  · exact exists_1111 he hd hc
  · exact exists_1112 he hd hc
  · exact exists_1113 he hd hc
  · exact exists_1114 he hd hc
  · exact exists_1115 he hd hc
  · exact exists_1116 he hd hc
  · exact exists_1117 he hd hc
  · exact exists_1118 he hd hc
  · exact exists_1119 he hd hc
  · exact exists_1120 he hd hc
  · exact exists_1121 he hd hc
private theorem exists_block_1122_1141 (n : ℕ) (hlo : 1122 ≤ n) (hhi : n ≤ 1141) (he : Even n) (hd : (4 ∣ n ∨ n ≤ 2002)) (hc : ¬ Nat.Prime (n - 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1122 he hd hc
  · exact exists_1123 he hd hc
  · exact exists_1124 he hd hc
  · exact exists_1125 he hd hc
  · exact exists_1126 he hd hc
  · exact exists_1127 he hd hc
  · exact exists_1128 he hd hc
  · exact exists_1129 he hd hc
  · exact exists_1130 he hd hc
  · exact exists_1131 he hd hc
  · exact exists_1132 he hd hc
  · exact exists_1133 he hd hc
  · exact exists_1134 he hd hc
  · exact exists_1135 he hd hc
  · exact exists_1136 he hd hc
  · exact exists_1137 he hd hc
  · exact exists_1138 he hd hc
  · exact exists_1139 he hd hc
  · exact exists_1140 he hd hc
  · exact exists_1141 he hd hc
private theorem exists_block_1142_1151 (n : ℕ) (hlo : 1142 ≤ n) (hhi : n ≤ 1151) (he : Even n) (hd : (4 ∣ n ∨ n ≤ 2002)) (hc : ¬ Nat.Prime (n - 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1142 he hd hc
  · exact exists_1143 he hd hc
  · exact exists_1144 he hd hc
  · exact exists_1145 he hd hc
  · exact exists_1146 he hd hc
  · exact exists_1147 he hd hc
  · exact exists_1148 he hd hc
  · exact exists_1149 he hd hc
  · exact exists_1150 he hd hc
  · exact exists_1151 he hd hc

private theorem exists_of_range (n : ℕ) (hn : 1001 < n) (hN : n ≤ 1151) (he : Even n) (hd : (4 ∣ n ∨ n ≤ 2002)) (hc : ¬ Nat.Prime (n - 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 1022 with h1022 | h1022
  · exact exists_block_1002_1021 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1022) he hd hc
  rcases Nat.lt_or_ge n 1042 with h1042 | h1042
  · exact exists_block_1022_1041 n h1022 (Nat.lt_succ_iff.mp h1042) he hd hc
  rcases Nat.lt_or_ge n 1062 with h1062 | h1062
  · exact exists_block_1042_1061 n h1042 (Nat.lt_succ_iff.mp h1062) he hd hc
  rcases Nat.lt_or_ge n 1082 with h1082 | h1082
  · exact exists_block_1062_1081 n h1062 (Nat.lt_succ_iff.mp h1082) he hd hc
  rcases Nat.lt_or_ge n 1102 with h1102 | h1102
  · exact exists_block_1082_1101 n h1082 (Nat.lt_succ_iff.mp h1102) he hd hc
  rcases Nat.lt_or_ge n 1122 with h1122 | h1122
  · exact exists_block_1102_1121 n h1102 (Nat.lt_succ_iff.mp h1122) he hd hc
  rcases Nat.lt_or_ge n 1142 with h1142 | h1142
  · exact exists_block_1122_1141 n h1122 (Nat.lt_succ_iff.mp h1142) he hd hc
  exact exists_block_1142_1151 n h1142 hN he hd hc

def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → n ≤ 1151 → Even n → (4 ∣ n ∨ n ≤ 2002) → ¬ Nat.Prime (n - 1) → ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n

def H2 : Prop :=
  ∀ n : ℕ, 1151 < n → Even n → (4 ∣ n ∨ n ≤ 2002) → ¬ Nat.Prime (n - 1) → ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hn hN he hd hc
  exact exists_of_range n hn hN he hd hc

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2.H2 := by
  intro h1 h2 n hl he hd hc
  rcases Nat.lt_or_ge 1151 n with h | h
  · exact h2 n h he hd hc
  · exact h1 n hl h he hd hc

end OMA.R_oeis_a196660_R1_H2_R2_H2_R1
