import OMAReductions.R_mo_300832_R1
import Mathlib

/-
  Every n with 10000 < n ≤ 10150 is a^2 + b^2 + 3^c + 5^d.
  The leftover is every n > 10150.
-/

namespace OMA.R_mo_300832_R1_H2_R1

private theorem exists_10001 : ∃ a b c d : ℕ, 10001 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨14, 99, 1, 0, by norm_num⟩
private theorem exists_10002 : ∃ a b c d : ℕ, 10002 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨0, 100, 0, 0, by norm_num⟩
private theorem exists_10003 : ∃ a b c d : ℕ, 10003 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨1, 100, 0, 0, by norm_num⟩
private theorem exists_10004 : ∃ a b c d : ℕ, 10004 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨27, 93, 0, 4, by norm_num⟩
private theorem exists_10005 : ∃ a b c d : ℕ, 10005 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨1, 100, 1, 0, by norm_num⟩
private theorem exists_10006 : ∃ a b c d : ℕ, 10006 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨2, 100, 0, 0, by norm_num⟩
private theorem exists_10007 : ∃ a b c d : ℕ, 10007 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨1, 100, 0, 1, by norm_num⟩
private theorem exists_10008 : ∃ a b c d : ℕ, 10008 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨9, 99, 0, 3, by norm_num⟩
private theorem exists_10009 : ∃ a b c d : ℕ, 10009 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨1, 100, 1, 1, by norm_num⟩
private theorem exists_10010 : ∃ a b c d : ℕ, 10010 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨2, 100, 0, 1, by norm_num⟩
private theorem exists_10011 : ∃ a b c d : ℕ, 10011 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨3, 100, 0, 0, by norm_num⟩
private theorem exists_10012 : ∃ a b c d : ℕ, 10012 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨31, 95, 0, 2, by norm_num⟩
private theorem exists_10013 : ∃ a b c d : ℕ, 10013 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨3, 100, 1, 0, by norm_num⟩
private theorem exists_10014 : ∃ a b c d : ℕ, 10014 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨31, 95, 1, 2, by norm_num⟩
private theorem exists_10015 : ∃ a b c d : ℕ, 10015 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨3, 100, 0, 1, by norm_num⟩
private theorem exists_10016 : ∃ a b c d : ℕ, 10016 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨1, 83, 0, 5, by norm_num⟩
private theorem exists_10017 : ∃ a b c d : ℕ, 10017 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨3, 100, 1, 1, by norm_num⟩
private theorem exists_10018 : ∃ a b c d : ℕ, 10018 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨4, 100, 0, 0, by norm_num⟩
private theorem exists_10019 : ∃ a b c d : ℕ, 10019 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨17, 98, 0, 3, by norm_num⟩
private theorem exists_10020 : ∃ a b c d : ℕ, 10020 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨37, 93, 0, 0, by norm_num⟩
private theorem exists_10021 : ∃ a b c d : ℕ, 10021 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨17, 98, 1, 3, by norm_num⟩
private theorem exists_10022 : ∃ a b c d : ℕ, 10022 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨4, 100, 0, 1, by norm_num⟩
private theorem exists_10023 : ∃ a b c d : ℕ, 10023 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨14, 99, 0, 2, by norm_num⟩
private theorem exists_10024 : ∃ a b c d : ℕ, 10024 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨37, 93, 0, 1, by norm_num⟩
private theorem exists_10025 : ∃ a b c d : ℕ, 10025 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨14, 99, 1, 2, by norm_num⟩
private theorem exists_10026 : ∃ a b c d : ℕ, 10026 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨0, 100, 0, 2, by norm_num⟩
private theorem exists_10027 : ∃ a b c d : ℕ, 10027 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨5, 100, 0, 0, by norm_num⟩
private theorem exists_10028 : ∃ a b c d : ℕ, 10028 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨15, 99, 0, 0, by norm_num⟩
private theorem exists_10029 : ∃ a b c d : ℕ, 10029 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨5, 100, 1, 0, by norm_num⟩
private theorem exists_10030 : ∃ a b c d : ℕ, 10030 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨2, 100, 0, 2, by norm_num⟩
private theorem exists_10031 : ∃ a b c d : ℕ, 10031 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨5, 100, 0, 1, by norm_num⟩
private theorem exists_10032 : ∃ a b c d : ℕ, 10032 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨15, 99, 0, 1, by norm_num⟩
private theorem exists_10033 : ∃ a b c d : ℕ, 10033 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨5, 100, 1, 1, by norm_num⟩
private theorem exists_10034 : ∃ a b c d : ℕ, 10034 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨38, 92, 0, 3, by norm_num⟩
private theorem exists_10035 : ∃ a b c d : ℕ, 10035 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨3, 100, 0, 2, by norm_num⟩
private theorem exists_10036 : ∃ a b c d : ℕ, 10036 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨25, 97, 0, 0, by norm_num⟩
private theorem exists_10037 : ∃ a b c d : ℕ, 10037 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨3, 100, 1, 2, by norm_num⟩
private theorem exists_10038 : ∃ a b c d : ℕ, 10038 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨6, 100, 0, 0, by norm_num⟩
private theorem exists_10039 : ∃ a b c d : ℕ, 10039 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨46, 89, 0, 0, by norm_num⟩
private theorem exists_10040 : ∃ a b c d : ℕ, 10040 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨25, 97, 0, 1, by norm_num⟩
private theorem exists_10041 : ∃ a b c d : ℕ, 10041 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨46, 89, 1, 0, by norm_num⟩
private theorem exists_10042 : ∃ a b c d : ℕ, 10042 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨6, 100, 0, 1, by norm_num⟩
private theorem exists_10043 : ∃ a b c d : ℕ, 10043 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨46, 89, 0, 1, by norm_num⟩
private theorem exists_10044 : ∃ a b c d : ℕ, 10044 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨59, 81, 0, 0, by norm_num⟩
private theorem exists_10045 : ∃ a b c d : ℕ, 10045 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨46, 89, 1, 1, by norm_num⟩
private theorem exists_10046 : ∃ a b c d : ℕ, 10046 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨14, 82, 0, 5, by norm_num⟩
private theorem exists_10047 : ∃ a b c d : ℕ, 10047 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨21, 98, 0, 0, by norm_num⟩
private theorem exists_10048 : ∃ a b c d : ℕ, 10048 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨59, 81, 0, 1, by norm_num⟩
private theorem exists_10049 : ∃ a b c d : ℕ, 10049 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨21, 98, 1, 0, by norm_num⟩
private theorem exists_10050 : ∃ a b c d : ℕ, 10050 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨48, 88, 0, 0, by norm_num⟩
private theorem exists_10051 : ∃ a b c d : ℕ, 10051 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨7, 100, 0, 0, by norm_num⟩
private theorem exists_10052 : ∃ a b c d : ℕ, 10052 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨15, 99, 0, 2, by norm_num⟩
private theorem exists_10053 : ∃ a b c d : ℕ, 10053 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨7, 100, 1, 0, by norm_num⟩
private theorem exists_10054 : ∃ a b c d : ℕ, 10054 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨48, 88, 0, 1, by norm_num⟩
private theorem exists_10055 : ∃ a b c d : ℕ, 10055 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨63, 78, 0, 0, by norm_num⟩
private theorem exists_10056 : ∃ a b c d : ℕ, 10056 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨48, 88, 1, 1, by norm_num⟩
private theorem exists_10057 : ∃ a b c d : ℕ, 10057 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨63, 78, 1, 0, by norm_num⟩
private theorem exists_10058 : ∃ a b c d : ℕ, 10058 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨34, 76, 0, 5, by norm_num⟩
private theorem exists_10059 : ∃ a b c d : ℕ, 10059 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨16, 99, 0, 0, by norm_num⟩
private theorem exists_10060 : ∃ a b c d : ℕ, 10060 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨25, 97, 0, 2, by norm_num⟩
private theorem exists_10061 : ∃ a b c d : ℕ, 10061 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨16, 99, 1, 0, by norm_num⟩
private theorem exists_10062 : ∃ a b c d : ℕ, 10062 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨6, 100, 0, 2, by norm_num⟩
private theorem exists_10063 : ∃ a b c d : ℕ, 10063 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨35, 94, 0, 0, by norm_num⟩
private theorem exists_10064 : ∃ a b c d : ℕ, 10064 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨23, 97, 0, 3, by norm_num⟩
private theorem exists_10065 : ∃ a b c d : ℕ, 10065 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨35, 94, 1, 0, by norm_num⟩
private theorem exists_10066 : ∃ a b c d : ℕ, 10066 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨8, 100, 0, 0, by norm_num⟩
private theorem exists_10067 : ∃ a b c d : ℕ, 10067 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨35, 94, 0, 1, by norm_num⟩
private theorem exists_10068 : ∃ a b c d : ℕ, 10068 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨59, 81, 0, 2, by norm_num⟩
private theorem exists_10069 : ∃ a b c d : ℕ, 10069 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨35, 94, 1, 1, by norm_num⟩
private theorem exists_10070 : ∃ a b c d : ℕ, 10070 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨8, 100, 0, 1, by norm_num⟩
private theorem exists_10071 : ∃ a b c d : ℕ, 10071 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨50, 87, 0, 0, by norm_num⟩
private theorem exists_10072 : ∃ a b c d : ℕ, 10072 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨45, 89, 0, 3, by norm_num⟩
private theorem exists_10073 : ∃ a b c d : ℕ, 10073 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨50, 87, 1, 0, by norm_num⟩
private theorem exists_10074 : ∃ a b c d : ℕ, 10074 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨48, 88, 0, 2, by norm_num⟩
private theorem exists_10075 : ∃ a b c d : ℕ, 10075 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨50, 87, 0, 1, by norm_num⟩
private theorem exists_10076 : ∃ a b c d : ℕ, 10076 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨48, 88, 1, 2, by norm_num⟩
private theorem exists_10077 : ∃ a b c d : ℕ, 10077 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨50, 87, 1, 1, by norm_num⟩
private theorem exists_10078 : ∃ a b c d : ℕ, 10078 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨8, 100, 2, 1, by norm_num⟩
private theorem exists_10079 : ∃ a b c d : ℕ, 10079 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨63, 78, 0, 2, by norm_num⟩
private theorem exists_10080 : ∃ a b c d : ℕ, 10080 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨45, 89, 2, 3, by norm_num⟩
private theorem exists_10081 : ∃ a b c d : ℕ, 10081 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨63, 78, 1, 2, by norm_num⟩
private theorem exists_10082 : ∃ a b c d : ℕ, 10082 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨48, 88, 2, 2, by norm_num⟩
private theorem exists_10083 : ∃ a b c d : ℕ, 10083 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨9, 100, 0, 0, by norm_num⟩
private theorem exists_10084 : ∃ a b c d : ℕ, 10084 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨71, 71, 0, 0, by norm_num⟩
private theorem exists_10085 : ∃ a b c d : ℕ, 10085 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨9, 100, 1, 0, by norm_num⟩
private theorem exists_10086 : ∃ a b c d : ℕ, 10086 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨70, 72, 0, 0, by norm_num⟩
private theorem exists_10087 : ∃ a b c d : ℕ, 10087 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨26, 97, 0, 0, by norm_num⟩
private theorem exists_10088 : ∃ a b c d : ℕ, 10088 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨71, 71, 0, 1, by norm_num⟩
private theorem exists_10089 : ∃ a b c d : ℕ, 10089 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨26, 97, 1, 0, by norm_num⟩
private theorem exists_10090 : ∃ a b c d : ℕ, 10090 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨22, 98, 0, 0, by norm_num⟩
private theorem exists_10091 : ∃ a b c d : ℕ, 10091 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨26, 97, 0, 1, by norm_num⟩
private theorem exists_10092 : ∃ a b c d : ℕ, 10092 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨17, 99, 0, 0, by norm_num⟩
private theorem exists_10093 : ∃ a b c d : ℕ, 10093 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨26, 97, 1, 1, by norm_num⟩
private theorem exists_10094 : ∃ a b c d : ℕ, 10094 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨22, 98, 0, 1, by norm_num⟩
private theorem exists_10095 : ∃ a b c d : ℕ, 10095 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨38, 93, 0, 0, by norm_num⟩
private theorem exists_10096 : ∃ a b c d : ℕ, 10096 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨17, 99, 0, 1, by norm_num⟩
private theorem exists_10097 : ∃ a b c d : ℕ, 10097 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨38, 93, 1, 0, by norm_num⟩
private theorem exists_10098 : ∃ a b c d : ℕ, 10098 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨54, 84, 0, 3, by norm_num⟩
private theorem exists_10099 : ∃ a b c d : ℕ, 10099 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨38, 93, 0, 1, by norm_num⟩
private theorem exists_10100 : ∃ a b c d : ℕ, 10100 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨54, 84, 1, 3, by norm_num⟩
private theorem exists_10101 : ∃ a b c d : ℕ, 10101 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨38, 93, 1, 1, by norm_num⟩
private theorem exists_10102 : ∃ a b c d : ℕ, 10102 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨10, 100, 0, 0, by norm_num⟩
private theorem exists_10103 : ∃ a b c d : ℕ, 10103 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨54, 81, 0, 4, by norm_num⟩
private theorem exists_10104 : ∃ a b c d : ℕ, 10104 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨10, 100, 1, 0, by norm_num⟩
private theorem exists_10105 : ∃ a b c d : ℕ, 10105 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨54, 81, 1, 4, by norm_num⟩
private theorem exists_10106 : ∃ a b c d : ℕ, 10106 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨10, 100, 0, 1, by norm_num⟩
private theorem exists_10107 : ∃ a b c d : ℕ, 10107 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨9, 100, 0, 2, by norm_num⟩
private theorem exists_10108 : ∃ a b c d : ℕ, 10108 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨71, 71, 0, 2, by norm_num⟩
private theorem exists_10109 : ∃ a b c d : ℕ, 10109 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨9, 100, 1, 2, by norm_num⟩
private theorem exists_10110 : ∃ a b c d : ℕ, 10110 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨70, 72, 0, 2, by norm_num⟩
private theorem exists_10111 : ∃ a b c d : ℕ, 10111 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨26, 97, 0, 2, by norm_num⟩
private theorem exists_10112 : ∃ a b c d : ℕ, 10112 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨31, 95, 0, 3, by norm_num⟩
private theorem exists_10113 : ∃ a b c d : ℕ, 10113 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨26, 97, 1, 2, by norm_num⟩
private theorem exists_10114 : ∃ a b c d : ℕ, 10114 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨22, 98, 0, 2, by norm_num⟩
private theorem exists_10115 : ∃ a b c d : ℕ, 10115 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨10, 83, 0, 5, by norm_num⟩
private theorem exists_10116 : ∃ a b c d : ℕ, 10116 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨33, 95, 0, 0, by norm_num⟩
private theorem exists_10117 : ∃ a b c d : ℕ, 10117 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨10, 83, 1, 5, by norm_num⟩
private theorem exists_10118 : ∃ a b c d : ℕ, 10118 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨30, 96, 0, 0, by norm_num⟩
private theorem exists_10119 : ∃ a b c d : ℕ, 10119 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨38, 93, 0, 2, by norm_num⟩
private theorem exists_10120 : ∃ a b c d : ℕ, 10120 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨33, 95, 0, 1, by norm_num⟩
private theorem exists_10121 : ∃ a b c d : ℕ, 10121 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨38, 93, 1, 2, by norm_num⟩
private theorem exists_10122 : ∃ a b c d : ℕ, 10122 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨30, 96, 0, 1, by norm_num⟩
private theorem exists_10123 : ∃ a b c d : ℕ, 10123 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨11, 100, 0, 0, by norm_num⟩
private theorem exists_10124 : ∃ a b c d : ℕ, 10124 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨30, 96, 1, 1, by norm_num⟩
private theorem exists_10125 : ∃ a b c d : ℕ, 10125 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨11, 100, 1, 0, by norm_num⟩
private theorem exists_10126 : ∃ a b c d : ℕ, 10126 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨10, 100, 0, 2, by norm_num⟩
private theorem exists_10127 : ∃ a b c d : ℕ, 10127 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨18, 99, 0, 0, by norm_num⟩
private theorem exists_10128 : ∃ a b c d : ℕ, 10128 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨21, 81, 0, 5, by norm_num⟩
private theorem exists_10129 : ∃ a b c d : ℕ, 10129 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨18, 99, 1, 0, by norm_num⟩
private theorem exists_10130 : ∃ a b c d : ℕ, 10130 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨2, 100, 0, 3, by norm_num⟩
private theorem exists_10131 : ∃ a b c d : ℕ, 10131 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨18, 99, 0, 1, by norm_num⟩
private theorem exists_10132 : ∃ a b c d : ℕ, 10132 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨43, 91, 0, 0, by norm_num⟩
private theorem exists_10133 : ∃ a b c d : ℕ, 10133 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨18, 99, 1, 1, by norm_num⟩
private theorem exists_10134 : ∃ a b c d : ℕ, 10134 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨36, 94, 0, 0, by norm_num⟩
private theorem exists_10135 : ∃ a b c d : ℕ, 10135 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨23, 98, 0, 0, by norm_num⟩
private theorem exists_10136 : ∃ a b c d : ℕ, 10136 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨43, 91, 0, 1, by norm_num⟩
private theorem exists_10137 : ∃ a b c d : ℕ, 10137 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨23, 98, 1, 0, by norm_num⟩
private theorem exists_10138 : ∃ a b c d : ℕ, 10138 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨36, 94, 0, 1, by norm_num⟩
private theorem exists_10139 : ∃ a b c d : ℕ, 10139 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨23, 98, 0, 1, by norm_num⟩
private theorem exists_10140 : ∃ a b c d : ℕ, 10140 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨27, 97, 0, 0, by norm_num⟩
private theorem exists_10141 : ∃ a b c d : ℕ, 10141 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨23, 98, 1, 1, by norm_num⟩
private theorem exists_10142 : ∃ a b c d : ℕ, 10142 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨30, 96, 0, 2, by norm_num⟩
private theorem exists_10143 : ∃ a b c d : ℕ, 10143 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨54, 85, 0, 0, by norm_num⟩
private theorem exists_10144 : ∃ a b c d : ℕ, 10144 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨27, 97, 0, 1, by norm_num⟩
private theorem exists_10145 : ∃ a b c d : ℕ, 10145 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨54, 85, 1, 0, by norm_num⟩
private theorem exists_10146 : ∃ a b c d : ℕ, 10146 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨12, 100, 0, 0, by norm_num⟩
private theorem exists_10147 : ∃ a b c d : ℕ, 10147 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨41, 92, 0, 0, by norm_num⟩
private theorem exists_10148 : ∃ a b c d : ℕ, 10148 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨69, 69, 0, 4, by norm_num⟩
private theorem exists_10149 : ∃ a b c d : ℕ, 10149 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨41, 92, 1, 0, by norm_num⟩
private theorem exists_10150 : ∃ a b c d : ℕ, 10150 = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d :=
  ⟨12, 100, 0, 1, by norm_num⟩
private theorem exists_block_10001_10020 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 10020) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d := by
  interval_cases n
  · exact exists_10001
  · exact exists_10002
  · exact exists_10003
  · exact exists_10004
  · exact exists_10005
  · exact exists_10006
  · exact exists_10007
  · exact exists_10008
  · exact exists_10009
  · exact exists_10010
  · exact exists_10011
  · exact exists_10012
  · exact exists_10013
  · exact exists_10014
  · exact exists_10015
  · exact exists_10016
  · exact exists_10017
  · exact exists_10018
  · exact exists_10019
  · exact exists_10020
private theorem exists_block_10021_10040 (n : ℕ) (hlo : 10021 ≤ n) (hhi : n ≤ 10040) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d := by
  interval_cases n
  · exact exists_10021
  · exact exists_10022
  · exact exists_10023
  · exact exists_10024
  · exact exists_10025
  · exact exists_10026
  · exact exists_10027
  · exact exists_10028
  · exact exists_10029
  · exact exists_10030
  · exact exists_10031
  · exact exists_10032
  · exact exists_10033
  · exact exists_10034
  · exact exists_10035
  · exact exists_10036
  · exact exists_10037
  · exact exists_10038
  · exact exists_10039
  · exact exists_10040
private theorem exists_block_10041_10060 (n : ℕ) (hlo : 10041 ≤ n) (hhi : n ≤ 10060) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d := by
  interval_cases n
  · exact exists_10041
  · exact exists_10042
  · exact exists_10043
  · exact exists_10044
  · exact exists_10045
  · exact exists_10046
  · exact exists_10047
  · exact exists_10048
  · exact exists_10049
  · exact exists_10050
  · exact exists_10051
  · exact exists_10052
  · exact exists_10053
  · exact exists_10054
  · exact exists_10055
  · exact exists_10056
  · exact exists_10057
  · exact exists_10058
  · exact exists_10059
  · exact exists_10060
private theorem exists_block_10061_10080 (n : ℕ) (hlo : 10061 ≤ n) (hhi : n ≤ 10080) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d := by
  interval_cases n
  · exact exists_10061
  · exact exists_10062
  · exact exists_10063
  · exact exists_10064
  · exact exists_10065
  · exact exists_10066
  · exact exists_10067
  · exact exists_10068
  · exact exists_10069
  · exact exists_10070
  · exact exists_10071
  · exact exists_10072
  · exact exists_10073
  · exact exists_10074
  · exact exists_10075
  · exact exists_10076
  · exact exists_10077
  · exact exists_10078
  · exact exists_10079
  · exact exists_10080
private theorem exists_block_10081_10100 (n : ℕ) (hlo : 10081 ≤ n) (hhi : n ≤ 10100) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d := by
  interval_cases n
  · exact exists_10081
  · exact exists_10082
  · exact exists_10083
  · exact exists_10084
  · exact exists_10085
  · exact exists_10086
  · exact exists_10087
  · exact exists_10088
  · exact exists_10089
  · exact exists_10090
  · exact exists_10091
  · exact exists_10092
  · exact exists_10093
  · exact exists_10094
  · exact exists_10095
  · exact exists_10096
  · exact exists_10097
  · exact exists_10098
  · exact exists_10099
  · exact exists_10100
private theorem exists_block_10101_10120 (n : ℕ) (hlo : 10101 ≤ n) (hhi : n ≤ 10120) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d := by
  interval_cases n
  · exact exists_10101
  · exact exists_10102
  · exact exists_10103
  · exact exists_10104
  · exact exists_10105
  · exact exists_10106
  · exact exists_10107
  · exact exists_10108
  · exact exists_10109
  · exact exists_10110
  · exact exists_10111
  · exact exists_10112
  · exact exists_10113
  · exact exists_10114
  · exact exists_10115
  · exact exists_10116
  · exact exists_10117
  · exact exists_10118
  · exact exists_10119
  · exact exists_10120
private theorem exists_block_10121_10140 (n : ℕ) (hlo : 10121 ≤ n) (hhi : n ≤ 10140) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d := by
  interval_cases n
  · exact exists_10121
  · exact exists_10122
  · exact exists_10123
  · exact exists_10124
  · exact exists_10125
  · exact exists_10126
  · exact exists_10127
  · exact exists_10128
  · exact exists_10129
  · exact exists_10130
  · exact exists_10131
  · exact exists_10132
  · exact exists_10133
  · exact exists_10134
  · exact exists_10135
  · exact exists_10136
  · exact exists_10137
  · exact exists_10138
  · exact exists_10139
  · exact exists_10140
private theorem exists_block_10141_10150 (n : ℕ) (hlo : 10141 ≤ n) (hhi : n ≤ 10150) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d := by
  interval_cases n
  · exact exists_10141
  · exact exists_10142
  · exact exists_10143
  · exact exists_10144
  · exact exists_10145
  · exact exists_10146
  · exact exists_10147
  · exact exists_10148
  · exact exists_10149
  · exact exists_10150

private theorem exists_of_range (n : ℕ) (hn : 10000 < n) (hN : n ≤ 10150) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d := by
  rcases Nat.lt_or_ge n 10021 with h10021 | h10021
  · exact exists_block_10001_10020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10021)
  rcases Nat.lt_or_ge n 10041 with h10041 | h10041
  · exact exists_block_10021_10040 n h10021 (Nat.lt_succ_iff.mp h10041)
  rcases Nat.lt_or_ge n 10061 with h10061 | h10061
  · exact exists_block_10041_10060 n h10041 (Nat.lt_succ_iff.mp h10061)
  rcases Nat.lt_or_ge n 10081 with h10081 | h10081
  · exact exists_block_10061_10080 n h10061 (Nat.lt_succ_iff.mp h10081)
  rcases Nat.lt_or_ge n 10101 with h10101 | h10101
  · exact exists_block_10081_10100 n h10081 (Nat.lt_succ_iff.mp h10101)
  rcases Nat.lt_or_ge n 10121 with h10121 | h10121
  · exact exists_block_10101_10120 n h10101 (Nat.lt_succ_iff.mp h10121)
  rcases Nat.lt_or_ge n 10141 with h10141 | h10141
  · exact exists_block_10121_10140 n h10121 (Nat.lt_succ_iff.mp h10141)
  exact exists_block_10141_10150 n h10141 hN

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10150 → ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d

def H2 : Prop :=
  ∀ n : ℕ, 10150 < n → ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_mo_300832_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 10150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_mo_300832_R1_H2_R1
