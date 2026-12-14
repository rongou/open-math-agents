import OMAReductions.R_oeis_a196660_R1_H2_R2
import Mathlib

/-
  Every n with 1001 < n ≤ 1151 and n - 1 prime has primes p < q < n^2 with n ∣ p + 1 and n ∣ q + 1.
  The leftover is every such n > 1151.
-/

namespace OMA.R_oeis_a196660_R1_H2_R2_H3_R1

private theorem exists_1002 (hp : Nat.Prime (1002 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1002 ∣ p + 1 ∧ 1002 ∣ q + 1 ∧ p < q ∧ q < 1002 * 1002 :=
  absurd hp (by norm_num)
private theorem exists_1003 (hp : Nat.Prime (1003 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1003 ∣ p + 1 ∧ 1003 ∣ q + 1 ∧ p < q ∧ q < 1003 * 1003 :=
  absurd hp (by norm_num)
private theorem exists_1004 (hp : Nat.Prime (1004 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1004 ∣ p + 1 ∧ 1004 ∣ q + 1 ∧ p < q ∧ q < 1004 * 1004 :=
  absurd hp (by norm_num)
private theorem exists_1005 (hp : Nat.Prime (1005 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1005 ∣ p + 1 ∧ 1005 ∣ q + 1 ∧ p < q ∧ q < 1005 * 1005 :=
  absurd hp (by norm_num)
private theorem exists_1006 (hp : Nat.Prime (1006 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1006 ∣ p + 1 ∧ 1006 ∣ q + 1 ∧ p < q ∧ q < 1006 * 1006 :=
  absurd hp (by norm_num)
private theorem exists_1007 (hp : Nat.Prime (1007 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1007 ∣ p + 1 ∧ 1007 ∣ q + 1 ∧ p < q ∧ q < 1007 * 1007 :=
  absurd hp (by norm_num)
private theorem exists_1008 (hp : Nat.Prime (1008 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1008 ∣ p + 1 ∧ 1008 ∣ q + 1 ∧ p < q ∧ q < 1008 * 1008 :=
  absurd hp (by norm_num)
private theorem exists_1009 (hp : Nat.Prime (1009 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1009 ∣ p + 1 ∧ 1009 ∣ q + 1 ∧ p < q ∧ q < 1009 * 1009 :=
  absurd hp (by norm_num)
private theorem exists_1010 (hp : Nat.Prime (1010 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1010 ∣ p + 1 ∧ 1010 ∣ q + 1 ∧ p < q ∧ q < 1010 * 1010 :=
  ⟨1009, 7069, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1011 (hp : Nat.Prime (1011 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1011 ∣ p + 1 ∧ 1011 ∣ q + 1 ∧ p < q ∧ q < 1011 * 1011 :=
  absurd hp (by norm_num)
private theorem exists_1012 (hp : Nat.Prime (1012 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1012 ∣ p + 1 ∧ 1012 ∣ q + 1 ∧ p < q ∧ q < 1012 * 1012 :=
  absurd hp (by norm_num)
private theorem exists_1013 (hp : Nat.Prime (1013 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1013 ∣ p + 1 ∧ 1013 ∣ q + 1 ∧ p < q ∧ q < 1013 * 1013 :=
  absurd hp (by norm_num)
private theorem exists_1014 (hp : Nat.Prime (1014 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1014 ∣ p + 1 ∧ 1014 ∣ q + 1 ∧ p < q ∧ q < 1014 * 1014 :=
  ⟨1013, 2027, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1015 (hp : Nat.Prime (1015 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1015 ∣ p + 1 ∧ 1015 ∣ q + 1 ∧ p < q ∧ q < 1015 * 1015 :=
  absurd hp (by norm_num)
private theorem exists_1016 (hp : Nat.Prime (1016 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1016 ∣ p + 1 ∧ 1016 ∣ q + 1 ∧ p < q ∧ q < 1016 * 1016 :=
  absurd hp (by norm_num)
private theorem exists_1017 (hp : Nat.Prime (1017 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1017 ∣ p + 1 ∧ 1017 ∣ q + 1 ∧ p < q ∧ q < 1017 * 1017 :=
  absurd hp (by norm_num)
private theorem exists_1018 (hp : Nat.Prime (1018 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1018 ∣ p + 1 ∧ 1018 ∣ q + 1 ∧ p < q ∧ q < 1018 * 1018 :=
  absurd hp (by norm_num)
private theorem exists_1019 (hp : Nat.Prime (1019 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1019 ∣ p + 1 ∧ 1019 ∣ q + 1 ∧ p < q ∧ q < 1019 * 1019 :=
  absurd hp (by norm_num)
private theorem exists_1020 (hp : Nat.Prime (1020 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1020 ∣ p + 1 ∧ 1020 ∣ q + 1 ∧ p < q ∧ q < 1020 * 1020 :=
  ⟨1019, 2039, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1021 (hp : Nat.Prime (1021 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1021 ∣ p + 1 ∧ 1021 ∣ q + 1 ∧ p < q ∧ q < 1021 * 1021 :=
  absurd hp (by norm_num)
private theorem exists_1022 (hp : Nat.Prime (1022 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1022 ∣ p + 1 ∧ 1022 ∣ q + 1 ∧ p < q ∧ q < 1022 * 1022 :=
  ⟨1021, 6131, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1023 (hp : Nat.Prime (1023 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1023 ∣ p + 1 ∧ 1023 ∣ q + 1 ∧ p < q ∧ q < 1023 * 1023 :=
  absurd hp (by norm_num)
private theorem exists_1024 (hp : Nat.Prime (1024 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1024 ∣ p + 1 ∧ 1024 ∣ q + 1 ∧ p < q ∧ q < 1024 * 1024 :=
  absurd hp (by norm_num)
private theorem exists_1025 (hp : Nat.Prime (1025 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1025 ∣ p + 1 ∧ 1025 ∣ q + 1 ∧ p < q ∧ q < 1025 * 1025 :=
  absurd hp (by norm_num)
private theorem exists_1026 (hp : Nat.Prime (1026 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1026 ∣ p + 1 ∧ 1026 ∣ q + 1 ∧ p < q ∧ q < 1026 * 1026 :=
  absurd hp (by norm_num)
private theorem exists_1027 (hp : Nat.Prime (1027 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1027 ∣ p + 1 ∧ 1027 ∣ q + 1 ∧ p < q ∧ q < 1027 * 1027 :=
  absurd hp (by norm_num)
private theorem exists_1028 (hp : Nat.Prime (1028 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1028 ∣ p + 1 ∧ 1028 ∣ q + 1 ∧ p < q ∧ q < 1028 * 1028 :=
  absurd hp (by norm_num)
private theorem exists_1029 (hp : Nat.Prime (1029 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1029 ∣ p + 1 ∧ 1029 ∣ q + 1 ∧ p < q ∧ q < 1029 * 1029 :=
  absurd hp (by norm_num)
private theorem exists_1030 (hp : Nat.Prime (1030 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1030 ∣ p + 1 ∧ 1030 ∣ q + 1 ∧ p < q ∧ q < 1030 * 1030 :=
  absurd hp (by norm_num)
private theorem exists_1031 (hp : Nat.Prime (1031 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1031 ∣ p + 1 ∧ 1031 ∣ q + 1 ∧ p < q ∧ q < 1031 * 1031 :=
  absurd hp (by norm_num)
private theorem exists_1032 (hp : Nat.Prime (1032 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1032 ∣ p + 1 ∧ 1032 ∣ q + 1 ∧ p < q ∧ q < 1032 * 1032 :=
  ⟨1031, 2063, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1033 (hp : Nat.Prime (1033 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1033 ∣ p + 1 ∧ 1033 ∣ q + 1 ∧ p < q ∧ q < 1033 * 1033 :=
  absurd hp (by norm_num)
private theorem exists_1034 (hp : Nat.Prime (1034 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1034 ∣ p + 1 ∧ 1034 ∣ q + 1 ∧ p < q ∧ q < 1034 * 1034 :=
  ⟨1033, 6203, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1035 (hp : Nat.Prime (1035 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1035 ∣ p + 1 ∧ 1035 ∣ q + 1 ∧ p < q ∧ q < 1035 * 1035 :=
  absurd hp (by norm_num)
private theorem exists_1036 (hp : Nat.Prime (1036 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1036 ∣ p + 1 ∧ 1036 ∣ q + 1 ∧ p < q ∧ q < 1036 * 1036 :=
  absurd hp (by norm_num)
private theorem exists_1037 (hp : Nat.Prime (1037 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1037 ∣ p + 1 ∧ 1037 ∣ q + 1 ∧ p < q ∧ q < 1037 * 1037 :=
  absurd hp (by norm_num)
private theorem exists_1038 (hp : Nat.Prime (1038 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1038 ∣ p + 1 ∧ 1038 ∣ q + 1 ∧ p < q ∧ q < 1038 * 1038 :=
  absurd hp (by norm_num)
private theorem exists_1039 (hp : Nat.Prime (1039 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1039 ∣ p + 1 ∧ 1039 ∣ q + 1 ∧ p < q ∧ q < 1039 * 1039 :=
  absurd hp (by norm_num)
private theorem exists_1040 (hp : Nat.Prime (1040 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1040 ∣ p + 1 ∧ 1040 ∣ q + 1 ∧ p < q ∧ q < 1040 * 1040 :=
  ⟨1039, 3119, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1041 (hp : Nat.Prime (1041 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1041 ∣ p + 1 ∧ 1041 ∣ q + 1 ∧ p < q ∧ q < 1041 * 1041 :=
  absurd hp (by norm_num)
private theorem exists_1042 (hp : Nat.Prime (1042 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1042 ∣ p + 1 ∧ 1042 ∣ q + 1 ∧ p < q ∧ q < 1042 * 1042 :=
  absurd hp (by norm_num)
private theorem exists_1043 (hp : Nat.Prime (1043 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1043 ∣ p + 1 ∧ 1043 ∣ q + 1 ∧ p < q ∧ q < 1043 * 1043 :=
  absurd hp (by norm_num)
private theorem exists_1044 (hp : Nat.Prime (1044 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1044 ∣ p + 1 ∧ 1044 ∣ q + 1 ∧ p < q ∧ q < 1044 * 1044 :=
  absurd hp (by norm_num)
private theorem exists_1045 (hp : Nat.Prime (1045 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1045 ∣ p + 1 ∧ 1045 ∣ q + 1 ∧ p < q ∧ q < 1045 * 1045 :=
  absurd hp (by norm_num)
private theorem exists_1046 (hp : Nat.Prime (1046 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1046 ∣ p + 1 ∧ 1046 ∣ q + 1 ∧ p < q ∧ q < 1046 * 1046 :=
  absurd hp (by norm_num)
private theorem exists_1047 (hp : Nat.Prime (1047 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1047 ∣ p + 1 ∧ 1047 ∣ q + 1 ∧ p < q ∧ q < 1047 * 1047 :=
  absurd hp (by norm_num)
private theorem exists_1048 (hp : Nat.Prime (1048 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1048 ∣ p + 1 ∧ 1048 ∣ q + 1 ∧ p < q ∧ q < 1048 * 1048 :=
  absurd hp (by norm_num)
private theorem exists_1049 (hp : Nat.Prime (1049 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1049 ∣ p + 1 ∧ 1049 ∣ q + 1 ∧ p < q ∧ q < 1049 * 1049 :=
  absurd hp (by norm_num)
private theorem exists_1050 (hp : Nat.Prime (1050 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1050 ∣ p + 1 ∧ 1050 ∣ q + 1 ∧ p < q ∧ q < 1050 * 1050 :=
  ⟨1049, 2099, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1051 (hp : Nat.Prime (1051 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1051 ∣ p + 1 ∧ 1051 ∣ q + 1 ∧ p < q ∧ q < 1051 * 1051 :=
  absurd hp (by norm_num)
private theorem exists_1052 (hp : Nat.Prime (1052 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1052 ∣ p + 1 ∧ 1052 ∣ q + 1 ∧ p < q ∧ q < 1052 * 1052 :=
  ⟨1051, 6311, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1053 (hp : Nat.Prime (1053 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1053 ∣ p + 1 ∧ 1053 ∣ q + 1 ∧ p < q ∧ q < 1053 * 1053 :=
  absurd hp (by norm_num)
private theorem exists_1054 (hp : Nat.Prime (1054 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1054 ∣ p + 1 ∧ 1054 ∣ q + 1 ∧ p < q ∧ q < 1054 * 1054 :=
  absurd hp (by norm_num)
private theorem exists_1055 (hp : Nat.Prime (1055 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1055 ∣ p + 1 ∧ 1055 ∣ q + 1 ∧ p < q ∧ q < 1055 * 1055 :=
  absurd hp (by norm_num)
private theorem exists_1056 (hp : Nat.Prime (1056 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1056 ∣ p + 1 ∧ 1056 ∣ q + 1 ∧ p < q ∧ q < 1056 * 1056 :=
  absurd hp (by norm_num)
private theorem exists_1057 (hp : Nat.Prime (1057 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1057 ∣ p + 1 ∧ 1057 ∣ q + 1 ∧ p < q ∧ q < 1057 * 1057 :=
  absurd hp (by norm_num)
private theorem exists_1058 (hp : Nat.Prime (1058 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1058 ∣ p + 1 ∧ 1058 ∣ q + 1 ∧ p < q ∧ q < 1058 * 1058 :=
  absurd hp (by norm_num)
private theorem exists_1059 (hp : Nat.Prime (1059 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1059 ∣ p + 1 ∧ 1059 ∣ q + 1 ∧ p < q ∧ q < 1059 * 1059 :=
  absurd hp (by norm_num)
private theorem exists_1060 (hp : Nat.Prime (1060 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1060 ∣ p + 1 ∧ 1060 ∣ q + 1 ∧ p < q ∧ q < 1060 * 1060 :=
  absurd hp (by norm_num)
private theorem exists_1061 (hp : Nat.Prime (1061 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1061 ∣ p + 1 ∧ 1061 ∣ q + 1 ∧ p < q ∧ q < 1061 * 1061 :=
  absurd hp (by norm_num)
private theorem exists_1062 (hp : Nat.Prime (1062 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1062 ∣ p + 1 ∧ 1062 ∣ q + 1 ∧ p < q ∧ q < 1062 * 1062 :=
  ⟨1061, 5309, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1063 (hp : Nat.Prime (1063 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1063 ∣ p + 1 ∧ 1063 ∣ q + 1 ∧ p < q ∧ q < 1063 * 1063 :=
  absurd hp (by norm_num)
private theorem exists_1064 (hp : Nat.Prime (1064 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1064 ∣ p + 1 ∧ 1064 ∣ q + 1 ∧ p < q ∧ q < 1064 * 1064 :=
  ⟨1063, 3191, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1065 (hp : Nat.Prime (1065 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1065 ∣ p + 1 ∧ 1065 ∣ q + 1 ∧ p < q ∧ q < 1065 * 1065 :=
  absurd hp (by norm_num)
private theorem exists_1066 (hp : Nat.Prime (1066 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1066 ∣ p + 1 ∧ 1066 ∣ q + 1 ∧ p < q ∧ q < 1066 * 1066 :=
  absurd hp (by norm_num)
private theorem exists_1067 (hp : Nat.Prime (1067 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1067 ∣ p + 1 ∧ 1067 ∣ q + 1 ∧ p < q ∧ q < 1067 * 1067 :=
  absurd hp (by norm_num)
private theorem exists_1068 (hp : Nat.Prime (1068 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1068 ∣ p + 1 ∧ 1068 ∣ q + 1 ∧ p < q ∧ q < 1068 * 1068 :=
  absurd hp (by norm_num)
private theorem exists_1069 (hp : Nat.Prime (1069 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1069 ∣ p + 1 ∧ 1069 ∣ q + 1 ∧ p < q ∧ q < 1069 * 1069 :=
  absurd hp (by norm_num)
private theorem exists_1070 (hp : Nat.Prime (1070 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1070 ∣ p + 1 ∧ 1070 ∣ q + 1 ∧ p < q ∧ q < 1070 * 1070 :=
  ⟨1069, 3209, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1071 (hp : Nat.Prime (1071 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1071 ∣ p + 1 ∧ 1071 ∣ q + 1 ∧ p < q ∧ q < 1071 * 1071 :=
  absurd hp (by norm_num)
private theorem exists_1072 (hp : Nat.Prime (1072 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1072 ∣ p + 1 ∧ 1072 ∣ q + 1 ∧ p < q ∧ q < 1072 * 1072 :=
  absurd hp (by norm_num)
private theorem exists_1073 (hp : Nat.Prime (1073 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1073 ∣ p + 1 ∧ 1073 ∣ q + 1 ∧ p < q ∧ q < 1073 * 1073 :=
  absurd hp (by norm_num)
private theorem exists_1074 (hp : Nat.Prime (1074 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1074 ∣ p + 1 ∧ 1074 ∣ q + 1 ∧ p < q ∧ q < 1074 * 1074 :=
  absurd hp (by norm_num)
private theorem exists_1075 (hp : Nat.Prime (1075 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1075 ∣ p + 1 ∧ 1075 ∣ q + 1 ∧ p < q ∧ q < 1075 * 1075 :=
  absurd hp (by norm_num)
private theorem exists_1076 (hp : Nat.Prime (1076 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1076 ∣ p + 1 ∧ 1076 ∣ q + 1 ∧ p < q ∧ q < 1076 * 1076 :=
  absurd hp (by norm_num)
private theorem exists_1077 (hp : Nat.Prime (1077 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1077 ∣ p + 1 ∧ 1077 ∣ q + 1 ∧ p < q ∧ q < 1077 * 1077 :=
  absurd hp (by norm_num)
private theorem exists_1078 (hp : Nat.Prime (1078 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1078 ∣ p + 1 ∧ 1078 ∣ q + 1 ∧ p < q ∧ q < 1078 * 1078 :=
  absurd hp (by norm_num)
private theorem exists_1079 (hp : Nat.Prime (1079 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1079 ∣ p + 1 ∧ 1079 ∣ q + 1 ∧ p < q ∧ q < 1079 * 1079 :=
  absurd hp (by norm_num)
private theorem exists_1080 (hp : Nat.Prime (1080 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1080 ∣ p + 1 ∧ 1080 ∣ q + 1 ∧ p < q ∧ q < 1080 * 1080 :=
  absurd hp (by norm_num)
private theorem exists_1081 (hp : Nat.Prime (1081 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1081 ∣ p + 1 ∧ 1081 ∣ q + 1 ∧ p < q ∧ q < 1081 * 1081 :=
  absurd hp (by norm_num)
private theorem exists_1082 (hp : Nat.Prime (1082 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1082 ∣ p + 1 ∧ 1082 ∣ q + 1 ∧ p < q ∧ q < 1082 * 1082 :=
  absurd hp (by norm_num)
private theorem exists_1083 (hp : Nat.Prime (1083 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1083 ∣ p + 1 ∧ 1083 ∣ q + 1 ∧ p < q ∧ q < 1083 * 1083 :=
  absurd hp (by norm_num)
private theorem exists_1084 (hp : Nat.Prime (1084 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1084 ∣ p + 1 ∧ 1084 ∣ q + 1 ∧ p < q ∧ q < 1084 * 1084 :=
  absurd hp (by norm_num)
private theorem exists_1085 (hp : Nat.Prime (1085 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1085 ∣ p + 1 ∧ 1085 ∣ q + 1 ∧ p < q ∧ q < 1085 * 1085 :=
  absurd hp (by norm_num)
private theorem exists_1086 (hp : Nat.Prime (1086 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1086 ∣ p + 1 ∧ 1086 ∣ q + 1 ∧ p < q ∧ q < 1086 * 1086 :=
  absurd hp (by norm_num)
private theorem exists_1087 (hp : Nat.Prime (1087 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1087 ∣ p + 1 ∧ 1087 ∣ q + 1 ∧ p < q ∧ q < 1087 * 1087 :=
  absurd hp (by norm_num)
private theorem exists_1088 (hp : Nat.Prime (1088 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1088 ∣ p + 1 ∧ 1088 ∣ q + 1 ∧ p < q ∧ q < 1088 * 1088 :=
  ⟨1087, 9791, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1089 (hp : Nat.Prime (1089 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1089 ∣ p + 1 ∧ 1089 ∣ q + 1 ∧ p < q ∧ q < 1089 * 1089 :=
  absurd hp (by norm_num)
private theorem exists_1090 (hp : Nat.Prime (1090 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1090 ∣ p + 1 ∧ 1090 ∣ q + 1 ∧ p < q ∧ q < 1090 * 1090 :=
  absurd hp (by norm_num)
private theorem exists_1091 (hp : Nat.Prime (1091 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1091 ∣ p + 1 ∧ 1091 ∣ q + 1 ∧ p < q ∧ q < 1091 * 1091 :=
  absurd hp (by norm_num)
private theorem exists_1092 (hp : Nat.Prime (1092 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1092 ∣ p + 1 ∧ 1092 ∣ q + 1 ∧ p < q ∧ q < 1092 * 1092 :=
  ⟨1091, 6551, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1093 (hp : Nat.Prime (1093 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1093 ∣ p + 1 ∧ 1093 ∣ q + 1 ∧ p < q ∧ q < 1093 * 1093 :=
  absurd hp (by norm_num)
private theorem exists_1094 (hp : Nat.Prime (1094 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1094 ∣ p + 1 ∧ 1094 ∣ q + 1 ∧ p < q ∧ q < 1094 * 1094 :=
  ⟨1093, 6563, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1095 (hp : Nat.Prime (1095 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1095 ∣ p + 1 ∧ 1095 ∣ q + 1 ∧ p < q ∧ q < 1095 * 1095 :=
  absurd hp (by norm_num)
private theorem exists_1096 (hp : Nat.Prime (1096 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1096 ∣ p + 1 ∧ 1096 ∣ q + 1 ∧ p < q ∧ q < 1096 * 1096 :=
  absurd hp (by norm_num)
private theorem exists_1097 (hp : Nat.Prime (1097 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1097 ∣ p + 1 ∧ 1097 ∣ q + 1 ∧ p < q ∧ q < 1097 * 1097 :=
  absurd hp (by norm_num)
private theorem exists_1098 (hp : Nat.Prime (1098 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1098 ∣ p + 1 ∧ 1098 ∣ q + 1 ∧ p < q ∧ q < 1098 * 1098 :=
  ⟨1097, 4391, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1099 (hp : Nat.Prime (1099 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1099 ∣ p + 1 ∧ 1099 ∣ q + 1 ∧ p < q ∧ q < 1099 * 1099 :=
  absurd hp (by norm_num)
private theorem exists_1100 (hp : Nat.Prime (1100 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1100 ∣ p + 1 ∧ 1100 ∣ q + 1 ∧ p < q ∧ q < 1100 * 1100 :=
  absurd hp (by norm_num)
private theorem exists_1101 (hp : Nat.Prime (1101 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1101 ∣ p + 1 ∧ 1101 ∣ q + 1 ∧ p < q ∧ q < 1101 * 1101 :=
  absurd hp (by norm_num)
private theorem exists_1102 (hp : Nat.Prime (1102 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1102 ∣ p + 1 ∧ 1102 ∣ q + 1 ∧ p < q ∧ q < 1102 * 1102 :=
  absurd hp (by norm_num)
private theorem exists_1103 (hp : Nat.Prime (1103 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1103 ∣ p + 1 ∧ 1103 ∣ q + 1 ∧ p < q ∧ q < 1103 * 1103 :=
  absurd hp (by norm_num)
private theorem exists_1104 (hp : Nat.Prime (1104 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1104 ∣ p + 1 ∧ 1104 ∣ q + 1 ∧ p < q ∧ q < 1104 * 1104 :=
  ⟨1103, 2207, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1105 (hp : Nat.Prime (1105 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1105 ∣ p + 1 ∧ 1105 ∣ q + 1 ∧ p < q ∧ q < 1105 * 1105 :=
  absurd hp (by norm_num)
private theorem exists_1106 (hp : Nat.Prime (1106 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1106 ∣ p + 1 ∧ 1106 ∣ q + 1 ∧ p < q ∧ q < 1106 * 1106 :=
  absurd hp (by norm_num)
private theorem exists_1107 (hp : Nat.Prime (1107 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1107 ∣ p + 1 ∧ 1107 ∣ q + 1 ∧ p < q ∧ q < 1107 * 1107 :=
  absurd hp (by norm_num)
private theorem exists_1108 (hp : Nat.Prime (1108 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1108 ∣ p + 1 ∧ 1108 ∣ q + 1 ∧ p < q ∧ q < 1108 * 1108 :=
  absurd hp (by norm_num)
private theorem exists_1109 (hp : Nat.Prime (1109 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1109 ∣ p + 1 ∧ 1109 ∣ q + 1 ∧ p < q ∧ q < 1109 * 1109 :=
  absurd hp (by norm_num)
private theorem exists_1110 (hp : Nat.Prime (1110 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1110 ∣ p + 1 ∧ 1110 ∣ q + 1 ∧ p < q ∧ q < 1110 * 1110 :=
  ⟨1109, 3329, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1111 (hp : Nat.Prime (1111 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1111 ∣ p + 1 ∧ 1111 ∣ q + 1 ∧ p < q ∧ q < 1111 * 1111 :=
  absurd hp (by norm_num)
private theorem exists_1112 (hp : Nat.Prime (1112 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1112 ∣ p + 1 ∧ 1112 ∣ q + 1 ∧ p < q ∧ q < 1112 * 1112 :=
  absurd hp (by norm_num)
private theorem exists_1113 (hp : Nat.Prime (1113 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1113 ∣ p + 1 ∧ 1113 ∣ q + 1 ∧ p < q ∧ q < 1113 * 1113 :=
  absurd hp (by norm_num)
private theorem exists_1114 (hp : Nat.Prime (1114 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1114 ∣ p + 1 ∧ 1114 ∣ q + 1 ∧ p < q ∧ q < 1114 * 1114 :=
  absurd hp (by norm_num)
private theorem exists_1115 (hp : Nat.Prime (1115 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1115 ∣ p + 1 ∧ 1115 ∣ q + 1 ∧ p < q ∧ q < 1115 * 1115 :=
  absurd hp (by norm_num)
private theorem exists_1116 (hp : Nat.Prime (1116 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1116 ∣ p + 1 ∧ 1116 ∣ q + 1 ∧ p < q ∧ q < 1116 * 1116 :=
  absurd hp (by norm_num)
private theorem exists_1117 (hp : Nat.Prime (1117 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1117 ∣ p + 1 ∧ 1117 ∣ q + 1 ∧ p < q ∧ q < 1117 * 1117 :=
  absurd hp (by norm_num)
private theorem exists_1118 (hp : Nat.Prime (1118 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1118 ∣ p + 1 ∧ 1118 ∣ q + 1 ∧ p < q ∧ q < 1118 * 1118 :=
  ⟨1117, 10061, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨9, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1119 (hp : Nat.Prime (1119 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1119 ∣ p + 1 ∧ 1119 ∣ q + 1 ∧ p < q ∧ q < 1119 * 1119 :=
  absurd hp (by norm_num)
private theorem exists_1120 (hp : Nat.Prime (1120 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1120 ∣ p + 1 ∧ 1120 ∣ q + 1 ∧ p < q ∧ q < 1120 * 1120 :=
  absurd hp (by norm_num)
private theorem exists_1121 (hp : Nat.Prime (1121 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1121 ∣ p + 1 ∧ 1121 ∣ q + 1 ∧ p < q ∧ q < 1121 * 1121 :=
  absurd hp (by norm_num)
private theorem exists_1122 (hp : Nat.Prime (1122 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1122 ∣ p + 1 ∧ 1122 ∣ q + 1 ∧ p < q ∧ q < 1122 * 1122 :=
  absurd hp (by norm_num)
private theorem exists_1123 (hp : Nat.Prime (1123 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1123 ∣ p + 1 ∧ 1123 ∣ q + 1 ∧ p < q ∧ q < 1123 * 1123 :=
  absurd hp (by norm_num)
private theorem exists_1124 (hp : Nat.Prime (1124 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1124 ∣ p + 1 ∧ 1124 ∣ q + 1 ∧ p < q ∧ q < 1124 * 1124 :=
  ⟨1123, 3371, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1125 (hp : Nat.Prime (1125 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1125 ∣ p + 1 ∧ 1125 ∣ q + 1 ∧ p < q ∧ q < 1125 * 1125 :=
  absurd hp (by norm_num)
private theorem exists_1126 (hp : Nat.Prime (1126 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1126 ∣ p + 1 ∧ 1126 ∣ q + 1 ∧ p < q ∧ q < 1126 * 1126 :=
  absurd hp (by norm_num)
private theorem exists_1127 (hp : Nat.Prime (1127 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1127 ∣ p + 1 ∧ 1127 ∣ q + 1 ∧ p < q ∧ q < 1127 * 1127 :=
  absurd hp (by norm_num)
private theorem exists_1128 (hp : Nat.Prime (1128 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1128 ∣ p + 1 ∧ 1128 ∣ q + 1 ∧ p < q ∧ q < 1128 * 1128 :=
  absurd hp (by norm_num)
private theorem exists_1129 (hp : Nat.Prime (1129 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1129 ∣ p + 1 ∧ 1129 ∣ q + 1 ∧ p < q ∧ q < 1129 * 1129 :=
  absurd hp (by norm_num)
private theorem exists_1130 (hp : Nat.Prime (1130 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1130 ∣ p + 1 ∧ 1130 ∣ q + 1 ∧ p < q ∧ q < 1130 * 1130 :=
  ⟨1129, 3389, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_1131 (hp : Nat.Prime (1131 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1131 ∣ p + 1 ∧ 1131 ∣ q + 1 ∧ p < q ∧ q < 1131 * 1131 :=
  absurd hp (by norm_num)
private theorem exists_1132 (hp : Nat.Prime (1132 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1132 ∣ p + 1 ∧ 1132 ∣ q + 1 ∧ p < q ∧ q < 1132 * 1132 :=
  absurd hp (by norm_num)
private theorem exists_1133 (hp : Nat.Prime (1133 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1133 ∣ p + 1 ∧ 1133 ∣ q + 1 ∧ p < q ∧ q < 1133 * 1133 :=
  absurd hp (by norm_num)
private theorem exists_1134 (hp : Nat.Prime (1134 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1134 ∣ p + 1 ∧ 1134 ∣ q + 1 ∧ p < q ∧ q < 1134 * 1134 :=
  absurd hp (by norm_num)
private theorem exists_1135 (hp : Nat.Prime (1135 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1135 ∣ p + 1 ∧ 1135 ∣ q + 1 ∧ p < q ∧ q < 1135 * 1135 :=
  absurd hp (by norm_num)
private theorem exists_1136 (hp : Nat.Prime (1136 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1136 ∣ p + 1 ∧ 1136 ∣ q + 1 ∧ p < q ∧ q < 1136 * 1136 :=
  absurd hp (by norm_num)
private theorem exists_1137 (hp : Nat.Prime (1137 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1137 ∣ p + 1 ∧ 1137 ∣ q + 1 ∧ p < q ∧ q < 1137 * 1137 :=
  absurd hp (by norm_num)
private theorem exists_1138 (hp : Nat.Prime (1138 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1138 ∣ p + 1 ∧ 1138 ∣ q + 1 ∧ p < q ∧ q < 1138 * 1138 :=
  absurd hp (by norm_num)
private theorem exists_1139 (hp : Nat.Prime (1139 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1139 ∣ p + 1 ∧ 1139 ∣ q + 1 ∧ p < q ∧ q < 1139 * 1139 :=
  absurd hp (by norm_num)
private theorem exists_1140 (hp : Nat.Prime (1140 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1140 ∣ p + 1 ∧ 1140 ∣ q + 1 ∧ p < q ∧ q < 1140 * 1140 :=
  absurd hp (by norm_num)
private theorem exists_1141 (hp : Nat.Prime (1141 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1141 ∣ p + 1 ∧ 1141 ∣ q + 1 ∧ p < q ∧ q < 1141 * 1141 :=
  absurd hp (by norm_num)
private theorem exists_1142 (hp : Nat.Prime (1142 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1142 ∣ p + 1 ∧ 1142 ∣ q + 1 ∧ p < q ∧ q < 1142 * 1142 :=
  absurd hp (by norm_num)
private theorem exists_1143 (hp : Nat.Prime (1143 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1143 ∣ p + 1 ∧ 1143 ∣ q + 1 ∧ p < q ∧ q < 1143 * 1143 :=
  absurd hp (by norm_num)
private theorem exists_1144 (hp : Nat.Prime (1144 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1144 ∣ p + 1 ∧ 1144 ∣ q + 1 ∧ p < q ∧ q < 1144 * 1144 :=
  absurd hp (by norm_num)
private theorem exists_1145 (hp : Nat.Prime (1145 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1145 ∣ p + 1 ∧ 1145 ∣ q + 1 ∧ p < q ∧ q < 1145 * 1145 :=
  absurd hp (by norm_num)
private theorem exists_1146 (hp : Nat.Prime (1146 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1146 ∣ p + 1 ∧ 1146 ∣ q + 1 ∧ p < q ∧ q < 1146 * 1146 :=
  absurd hp (by norm_num)
private theorem exists_1147 (hp : Nat.Prime (1147 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1147 ∣ p + 1 ∧ 1147 ∣ q + 1 ∧ p < q ∧ q < 1147 * 1147 :=
  absurd hp (by norm_num)
private theorem exists_1148 (hp : Nat.Prime (1148 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1148 ∣ p + 1 ∧ 1148 ∣ q + 1 ∧ p < q ∧ q < 1148 * 1148 :=
  absurd hp (by norm_num)
private theorem exists_1149 (hp : Nat.Prime (1149 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1149 ∣ p + 1 ∧ 1149 ∣ q + 1 ∧ p < q ∧ q < 1149 * 1149 :=
  absurd hp (by norm_num)
private theorem exists_1150 (hp : Nat.Prime (1150 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1150 ∣ p + 1 ∧ 1150 ∣ q + 1 ∧ p < q ∧ q < 1150 * 1150 :=
  absurd hp (by norm_num)
private theorem exists_1151 (hp : Nat.Prime (1151 - 1)) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1151 ∣ p + 1 ∧ 1151 ∣ q + 1 ∧ p < q ∧ q < 1151 * 1151 :=
  absurd hp (by norm_num)
private theorem exists_block_1002_1021 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1021) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1002 hp
  · exact exists_1003 hp
  · exact exists_1004 hp
  · exact exists_1005 hp
  · exact exists_1006 hp
  · exact exists_1007 hp
  · exact exists_1008 hp
  · exact exists_1009 hp
  · exact exists_1010 hp
  · exact exists_1011 hp
  · exact exists_1012 hp
  · exact exists_1013 hp
  · exact exists_1014 hp
  · exact exists_1015 hp
  · exact exists_1016 hp
  · exact exists_1017 hp
  · exact exists_1018 hp
  · exact exists_1019 hp
  · exact exists_1020 hp
  · exact exists_1021 hp
private theorem exists_block_1022_1041 (n : ℕ) (hlo : 1022 ≤ n) (hhi : n ≤ 1041) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1022 hp
  · exact exists_1023 hp
  · exact exists_1024 hp
  · exact exists_1025 hp
  · exact exists_1026 hp
  · exact exists_1027 hp
  · exact exists_1028 hp
  · exact exists_1029 hp
  · exact exists_1030 hp
  · exact exists_1031 hp
  · exact exists_1032 hp
  · exact exists_1033 hp
  · exact exists_1034 hp
  · exact exists_1035 hp
  · exact exists_1036 hp
  · exact exists_1037 hp
  · exact exists_1038 hp
  · exact exists_1039 hp
  · exact exists_1040 hp
  · exact exists_1041 hp
private theorem exists_block_1042_1061 (n : ℕ) (hlo : 1042 ≤ n) (hhi : n ≤ 1061) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1042 hp
  · exact exists_1043 hp
  · exact exists_1044 hp
  · exact exists_1045 hp
  · exact exists_1046 hp
  · exact exists_1047 hp
  · exact exists_1048 hp
  · exact exists_1049 hp
  · exact exists_1050 hp
  · exact exists_1051 hp
  · exact exists_1052 hp
  · exact exists_1053 hp
  · exact exists_1054 hp
  · exact exists_1055 hp
  · exact exists_1056 hp
  · exact exists_1057 hp
  · exact exists_1058 hp
  · exact exists_1059 hp
  · exact exists_1060 hp
  · exact exists_1061 hp
private theorem exists_block_1062_1081 (n : ℕ) (hlo : 1062 ≤ n) (hhi : n ≤ 1081) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1062 hp
  · exact exists_1063 hp
  · exact exists_1064 hp
  · exact exists_1065 hp
  · exact exists_1066 hp
  · exact exists_1067 hp
  · exact exists_1068 hp
  · exact exists_1069 hp
  · exact exists_1070 hp
  · exact exists_1071 hp
  · exact exists_1072 hp
  · exact exists_1073 hp
  · exact exists_1074 hp
  · exact exists_1075 hp
  · exact exists_1076 hp
  · exact exists_1077 hp
  · exact exists_1078 hp
  · exact exists_1079 hp
  · exact exists_1080 hp
  · exact exists_1081 hp
private theorem exists_block_1082_1101 (n : ℕ) (hlo : 1082 ≤ n) (hhi : n ≤ 1101) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1082 hp
  · exact exists_1083 hp
  · exact exists_1084 hp
  · exact exists_1085 hp
  · exact exists_1086 hp
  · exact exists_1087 hp
  · exact exists_1088 hp
  · exact exists_1089 hp
  · exact exists_1090 hp
  · exact exists_1091 hp
  · exact exists_1092 hp
  · exact exists_1093 hp
  · exact exists_1094 hp
  · exact exists_1095 hp
  · exact exists_1096 hp
  · exact exists_1097 hp
  · exact exists_1098 hp
  · exact exists_1099 hp
  · exact exists_1100 hp
  · exact exists_1101 hp
private theorem exists_block_1102_1121 (n : ℕ) (hlo : 1102 ≤ n) (hhi : n ≤ 1121) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1102 hp
  · exact exists_1103 hp
  · exact exists_1104 hp
  · exact exists_1105 hp
  · exact exists_1106 hp
  · exact exists_1107 hp
  · exact exists_1108 hp
  · exact exists_1109 hp
  · exact exists_1110 hp
  · exact exists_1111 hp
  · exact exists_1112 hp
  · exact exists_1113 hp
  · exact exists_1114 hp
  · exact exists_1115 hp
  · exact exists_1116 hp
  · exact exists_1117 hp
  · exact exists_1118 hp
  · exact exists_1119 hp
  · exact exists_1120 hp
  · exact exists_1121 hp
private theorem exists_block_1122_1141 (n : ℕ) (hlo : 1122 ≤ n) (hhi : n ≤ 1141) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1122 hp
  · exact exists_1123 hp
  · exact exists_1124 hp
  · exact exists_1125 hp
  · exact exists_1126 hp
  · exact exists_1127 hp
  · exact exists_1128 hp
  · exact exists_1129 hp
  · exact exists_1130 hp
  · exact exists_1131 hp
  · exact exists_1132 hp
  · exact exists_1133 hp
  · exact exists_1134 hp
  · exact exists_1135 hp
  · exact exists_1136 hp
  · exact exists_1137 hp
  · exact exists_1138 hp
  · exact exists_1139 hp
  · exact exists_1140 hp
  · exact exists_1141 hp
private theorem exists_block_1142_1151 (n : ℕ) (hlo : 1142 ≤ n) (hhi : n ≤ 1151) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  interval_cases n
  · exact exists_1142 hp
  · exact exists_1143 hp
  · exact exists_1144 hp
  · exact exists_1145 hp
  · exact exists_1146 hp
  · exact exists_1147 hp
  · exact exists_1148 hp
  · exact exists_1149 hp
  · exact exists_1150 hp
  · exact exists_1151 hp

private theorem exists_of_range (n : ℕ) (hn : 1001 < n) (hN : n ≤ 1151) (hp : Nat.Prime (n - 1)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n := by
  rcases Nat.lt_or_ge n 1022 with h1022 | h1022
  · exact exists_block_1002_1021 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1022) hp
  rcases Nat.lt_or_ge n 1042 with h1042 | h1042
  · exact exists_block_1022_1041 n h1022 (Nat.lt_succ_iff.mp h1042) hp
  rcases Nat.lt_or_ge n 1062 with h1062 | h1062
  · exact exists_block_1042_1061 n h1042 (Nat.lt_succ_iff.mp h1062) hp
  rcases Nat.lt_or_ge n 1082 with h1082 | h1082
  · exact exists_block_1062_1081 n h1062 (Nat.lt_succ_iff.mp h1082) hp
  rcases Nat.lt_or_ge n 1102 with h1102 | h1102
  · exact exists_block_1082_1101 n h1082 (Nat.lt_succ_iff.mp h1102) hp
  rcases Nat.lt_or_ge n 1122 with h1122 | h1122
  · exact exists_block_1102_1121 n h1102 (Nat.lt_succ_iff.mp h1122) hp
  rcases Nat.lt_or_ge n 1142 with h1142 | h1142
  · exact exists_block_1122_1141 n h1122 (Nat.lt_succ_iff.mp h1142) hp
  exact exists_block_1142_1151 n h1142 hN hp

def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → n ≤ 1151 → Nat.Prime (n - 1) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n

def H2 : Prop :=
  ∀ n : ℕ, 1151 < n → Nat.Prime (n - 1) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧ p < q ∧ q < n * n

theorem H1_holds : H1 := by
  intro n hn hN hp
  exact exists_of_range n hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2.H3 := by
  intro h1 h2 n hl hp
  rcases Nat.lt_or_ge 1151 n with h | h
  · exact h2 n h hp
  · exact h1 n hl h hp

end OMA.R_oeis_a196660_R1_H2_R2_H3_R1
