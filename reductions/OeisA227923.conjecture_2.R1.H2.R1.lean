import OMAReductions.R_OeisA227923_conjecture_2_R1
import Mathlib

/-
  Every n with 1004 < n ≤ 1154 is x + y with x ≠ y > 1, 6x - 1, 12x - 1, 6y ± 1 prime.
  The leftover is every n > 1154.
-/

namespace OMA.R_OeisA227923_conjecture_2_R1_H2_R1

private theorem exists_1005 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1005 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 975, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1006 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨49, 957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1007 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨29, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1008 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1009 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨29, 980, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1010 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 980, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1011 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨264, 747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1012 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨32, 980, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1013 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨70, 943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1014 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨39, 975, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1015 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 975, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1016 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨74, 942, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1017 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1018 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1019 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1020 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1021 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨114, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1022 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1023 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨110, 913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1024 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1025 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨47, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1026 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1027 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1028 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨85, 943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1029 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1030 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1031 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1032 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨152, 880, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1033 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨120, 913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1034 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1035 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1036 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1037 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1038 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1039 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨82, 957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1040 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1041 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1042 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1043 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨215, 828, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1044 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨22, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1045 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 1015, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1046 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨334, 712, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1047 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1048 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1049 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1050 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1051 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨29, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1052 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1053 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨110, 943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1054 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1055 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1056 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨99, 957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1057 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1058 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨260, 798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1059 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1060 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1061 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨39, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1062 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1063 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1064 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1065 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1066 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨109, 957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1067 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1068 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨240, 828, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1069 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1070 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨127, 943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1071 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨49, 1022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1072 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨22, 1050, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1073 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1074 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1075 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1076 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨159, 917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1077 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1075, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1078 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨135, 943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1079 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1075, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1080 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1075, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1081 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨124, 957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1082 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1075, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1083 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨170, 913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1084 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1075, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1085 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 1045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1086 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨169, 917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1087 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨42, 1045, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1088 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨110, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1089 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1075, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1090 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1075, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1091 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨184, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1092 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨32, 1060, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1093 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨60, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1094 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1095 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨120, 975, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1096 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1097 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1095, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1098 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨120, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1099 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1095, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1100 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1095, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1101 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1102 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1095, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1103 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨70, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1104 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1095, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1105 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 1075, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1106 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1107 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1108 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨205, 903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1109 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1095, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1110 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1095, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1111 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1112 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1113 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨135, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1114 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1115 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1116 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨159, 957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1117 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1118 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨85, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1119 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1120 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1121 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1122 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1123 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨400, 723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1124 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1125 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1126 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1127 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨32, 1095, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1128 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨215, 913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1129 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1130 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1131 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1132 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1133 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨410, 723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1134 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1135 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1136 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1137 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1138 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨235, 903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1139 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1140 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1141 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1142 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1143 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1144 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1145 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1146 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1147 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1148 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨170, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1149 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1150 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1151 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1152 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1153 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1154 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1005_1024 (n : ℕ) (hlo : 1005 ≤ n) (hhi : n ≤ 1024) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1024
private theorem exists_block_1025_1044 (n : ℕ) (hlo : 1025 ≤ n) (hhi : n ≤ 1044) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1044
private theorem exists_block_1045_1064 (n : ℕ) (hlo : 1045 ≤ n) (hhi : n ≤ 1064) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1064
private theorem exists_block_1065_1084 (n : ℕ) (hlo : 1065 ≤ n) (hhi : n ≤ 1084) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1084
private theorem exists_block_1085_1104 (n : ℕ) (hlo : 1085 ≤ n) (hhi : n ≤ 1104) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1104
private theorem exists_block_1105_1124 (n : ℕ) (hlo : 1105 ≤ n) (hhi : n ≤ 1124) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1124
private theorem exists_block_1125_1144 (n : ℕ) (hlo : 1125 ≤ n) (hhi : n ≤ 1144) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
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
  · exact exists_1144
private theorem exists_block_1145_1154 (n : ℕ) (hlo : 1145 ≤ n) (hhi : n ≤ 1154) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154

private theorem exists_of_range (n : ℕ) (hn : 1004 < n) (hN : n ≤ 1154) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  rcases Nat.lt_or_ge n 1025 with h1025 | h1025
  · exact exists_block_1005_1024 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1025)
  rcases Nat.lt_or_ge n 1045 with h1045 | h1045
  · exact exists_block_1025_1044 n h1025 (Nat.lt_succ_iff.mp h1045)
  rcases Nat.lt_or_ge n 1065 with h1065 | h1065
  · exact exists_block_1045_1064 n h1045 (Nat.lt_succ_iff.mp h1065)
  rcases Nat.lt_or_ge n 1085 with h1085 | h1085
  · exact exists_block_1065_1084 n h1065 (Nat.lt_succ_iff.mp h1085)
  rcases Nat.lt_or_ge n 1105 with h1105 | h1105
  · exact exists_block_1085_1104 n h1085 (Nat.lt_succ_iff.mp h1105)
  rcases Nat.lt_or_ge n 1125 with h1125 | h1125
  · exact exists_block_1105_1124 n h1105 (Nat.lt_succ_iff.mp h1125)
  rcases Nat.lt_or_ge n 1145 with h1145 | h1145
  · exact exists_block_1125_1144 n h1125 (Nat.lt_succ_iff.mp h1145)
  exact exists_block_1145_1154 n h1145 hN

def H1 : Prop :=
  ∀ n : ℕ, 1004 < n → n ≤ 1154 → ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1154 < n → n > 4 → n ≠ 13 → ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA227923_conjecture_2_R1.H2 := by
  intro h1 h2 n h4 h13 hl
  rcases Nat.lt_or_ge 1154 n with h | h
  · exact h2 n h h4 h13
  · exact h1 n hl h

end OMA.R_OeisA227923_conjecture_2_R1_H2_R1
