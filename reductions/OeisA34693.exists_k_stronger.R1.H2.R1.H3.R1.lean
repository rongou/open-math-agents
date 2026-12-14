import OMAReductions.R_OeisA34693_exists_k_stronger_R1_H2_R1
import Mathlib

/-
  Every m with 50000 < m ≤ 50150 has j with j^4 < (4m)^3 and 4m(j + 1) + 1 prime.
  The leftover is every m > 50150.
-/

namespace OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1_H3_R1

private theorem exists_50001 : ∃ j : ℕ, j ^ 4 < (4 * 50001) ^ 3 ∧ (4 * 50001 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50002 : ∃ j : ℕ, j ^ 4 < (4 * 50002) ^ 3 ∧ (4 * 50002 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50003 : ∃ j : ℕ, j ^ 4 < (4 * 50003) ^ 3 ∧ (4 * 50003 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_50004 : ∃ j : ℕ, j ^ 4 < (4 * 50004) ^ 3 ∧ (4 * 50004 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50005 : ∃ j : ℕ, j ^ 4 < (4 * 50005) ^ 3 ∧ (4 * 50005 * (j + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_50006 : ∃ j : ℕ, j ^ 4 < (4 * 50006) ^ 3 ∧ (4 * 50006 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50007 : ∃ j : ℕ, j ^ 4 < (4 * 50007) ^ 3 ∧ (4 * 50007 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50008 : ∃ j : ℕ, j ^ 4 < (4 * 50008) ^ 3 ∧ (4 * 50008 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50009 : ∃ j : ℕ, j ^ 4 < (4 * 50009) ^ 3 ∧ (4 * 50009 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50010 : ∃ j : ℕ, j ^ 4 < (4 * 50010) ^ 3 ∧ (4 * 50010 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50011 : ∃ j : ℕ, j ^ 4 < (4 * 50011) ^ 3 ∧ (4 * 50011 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_50012 : ∃ j : ℕ, j ^ 4 < (4 * 50012) ^ 3 ∧ (4 * 50012 * (j + 1) + 1).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_50013 : ∃ j : ℕ, j ^ 4 < (4 * 50013) ^ 3 ∧ (4 * 50013 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_50014 : ∃ j : ℕ, j ^ 4 < (4 * 50014) ^ 3 ∧ (4 * 50014 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50015 : ∃ j : ℕ, j ^ 4 < (4 * 50015) ^ 3 ∧ (4 * 50015 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50016 : ∃ j : ℕ, j ^ 4 < (4 * 50016) ^ 3 ∧ (4 * 50016 * (j + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_50017 : ∃ j : ℕ, j ^ 4 < (4 * 50017) ^ 3 ∧ (4 * 50017 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_50018 : ∃ j : ℕ, j ^ 4 < (4 * 50018) ^ 3 ∧ (4 * 50018 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50019 : ∃ j : ℕ, j ^ 4 < (4 * 50019) ^ 3 ∧ (4 * 50019 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50020 : ∃ j : ℕ, j ^ 4 < (4 * 50020) ^ 3 ∧ (4 * 50020 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50021 : ∃ j : ℕ, j ^ 4 < (4 * 50021) ^ 3 ∧ (4 * 50021 * (j + 1) + 1).Prime :=
  ⟨49, by norm_num, by norm_num⟩
private theorem exists_50022 : ∃ j : ℕ, j ^ 4 < (4 * 50022) ^ 3 ∧ (4 * 50022 * (j + 1) + 1).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_50023 : ∃ j : ℕ, j ^ 4 < (4 * 50023) ^ 3 ∧ (4 * 50023 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_50024 : ∃ j : ℕ, j ^ 4 < (4 * 50024) ^ 3 ∧ (4 * 50024 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50025 : ∃ j : ℕ, j ^ 4 < (4 * 50025) ^ 3 ∧ (4 * 50025 * (j + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_50026 : ∃ j : ℕ, j ^ 4 < (4 * 50026) ^ 3 ∧ (4 * 50026 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_50027 : ∃ j : ℕ, j ^ 4 < (4 * 50027) ^ 3 ∧ (4 * 50027 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50028 : ∃ j : ℕ, j ^ 4 < (4 * 50028) ^ 3 ∧ (4 * 50028 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50029 : ∃ j : ℕ, j ^ 4 < (4 * 50029) ^ 3 ∧ (4 * 50029 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50030 : ∃ j : ℕ, j ^ 4 < (4 * 50030) ^ 3 ∧ (4 * 50030 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50031 : ∃ j : ℕ, j ^ 4 < (4 * 50031) ^ 3 ∧ (4 * 50031 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50032 : ∃ j : ℕ, j ^ 4 < (4 * 50032) ^ 3 ∧ (4 * 50032 * (j + 1) + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_50033 : ∃ j : ℕ, j ^ 4 < (4 * 50033) ^ 3 ∧ (4 * 50033 * (j + 1) + 1).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_50034 : ∃ j : ℕ, j ^ 4 < (4 * 50034) ^ 3 ∧ (4 * 50034 * (j + 1) + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_50035 : ∃ j : ℕ, j ^ 4 < (4 * 50035) ^ 3 ∧ (4 * 50035 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50036 : ∃ j : ℕ, j ^ 4 < (4 * 50036) ^ 3 ∧ (4 * 50036 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50037 : ∃ j : ℕ, j ^ 4 < (4 * 50037) ^ 3 ∧ (4 * 50037 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50038 : ∃ j : ℕ, j ^ 4 < (4 * 50038) ^ 3 ∧ (4 * 50038 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50039 : ∃ j : ℕ, j ^ 4 < (4 * 50039) ^ 3 ∧ (4 * 50039 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50040 : ∃ j : ℕ, j ^ 4 < (4 * 50040) ^ 3 ∧ (4 * 50040 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50041 : ∃ j : ℕ, j ^ 4 < (4 * 50041) ^ 3 ∧ (4 * 50041 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_50042 : ∃ j : ℕ, j ^ 4 < (4 * 50042) ^ 3 ∧ (4 * 50042 * (j + 1) + 1).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_50043 : ∃ j : ℕ, j ^ 4 < (4 * 50043) ^ 3 ∧ (4 * 50043 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50044 : ∃ j : ℕ, j ^ 4 < (4 * 50044) ^ 3 ∧ (4 * 50044 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50045 : ∃ j : ℕ, j ^ 4 < (4 * 50045) ^ 3 ∧ (4 * 50045 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_50046 : ∃ j : ℕ, j ^ 4 < (4 * 50046) ^ 3 ∧ (4 * 50046 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50047 : ∃ j : ℕ, j ^ 4 < (4 * 50047) ^ 3 ∧ (4 * 50047 * (j + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_50048 : ∃ j : ℕ, j ^ 4 < (4 * 50048) ^ 3 ∧ (4 * 50048 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50049 : ∃ j : ℕ, j ^ 4 < (4 * 50049) ^ 3 ∧ (4 * 50049 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50050 : ∃ j : ℕ, j ^ 4 < (4 * 50050) ^ 3 ∧ (4 * 50050 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50051 : ∃ j : ℕ, j ^ 4 < (4 * 50051) ^ 3 ∧ (4 * 50051 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50052 : ∃ j : ℕ, j ^ 4 < (4 * 50052) ^ 3 ∧ (4 * 50052 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50053 : ∃ j : ℕ, j ^ 4 < (4 * 50053) ^ 3 ∧ (4 * 50053 * (j + 1) + 1).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_50054 : ∃ j : ℕ, j ^ 4 < (4 * 50054) ^ 3 ∧ (4 * 50054 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50055 : ∃ j : ℕ, j ^ 4 < (4 * 50055) ^ 3 ∧ (4 * 50055 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50056 : ∃ j : ℕ, j ^ 4 < (4 * 50056) ^ 3 ∧ (4 * 50056 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50057 : ∃ j : ℕ, j ^ 4 < (4 * 50057) ^ 3 ∧ (4 * 50057 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50058 : ∃ j : ℕ, j ^ 4 < (4 * 50058) ^ 3 ∧ (4 * 50058 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50059 : ∃ j : ℕ, j ^ 4 < (4 * 50059) ^ 3 ∧ (4 * 50059 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50060 : ∃ j : ℕ, j ^ 4 < (4 * 50060) ^ 3 ∧ (4 * 50060 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50061 : ∃ j : ℕ, j ^ 4 < (4 * 50061) ^ 3 ∧ (4 * 50061 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_50062 : ∃ j : ℕ, j ^ 4 < (4 * 50062) ^ 3 ∧ (4 * 50062 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_50063 : ∃ j : ℕ, j ^ 4 < (4 * 50063) ^ 3 ∧ (4 * 50063 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50064 : ∃ j : ℕ, j ^ 4 < (4 * 50064) ^ 3 ∧ (4 * 50064 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50065 : ∃ j : ℕ, j ^ 4 < (4 * 50065) ^ 3 ∧ (4 * 50065 * (j + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_50066 : ∃ j : ℕ, j ^ 4 < (4 * 50066) ^ 3 ∧ (4 * 50066 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50067 : ∃ j : ℕ, j ^ 4 < (4 * 50067) ^ 3 ∧ (4 * 50067 * (j + 1) + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_50068 : ∃ j : ℕ, j ^ 4 < (4 * 50068) ^ 3 ∧ (4 * 50068 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50069 : ∃ j : ℕ, j ^ 4 < (4 * 50069) ^ 3 ∧ (4 * 50069 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50070 : ∃ j : ℕ, j ^ 4 < (4 * 50070) ^ 3 ∧ (4 * 50070 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50071 : ∃ j : ℕ, j ^ 4 < (4 * 50071) ^ 3 ∧ (4 * 50071 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_50072 : ∃ j : ℕ, j ^ 4 < (4 * 50072) ^ 3 ∧ (4 * 50072 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50073 : ∃ j : ℕ, j ^ 4 < (4 * 50073) ^ 3 ∧ (4 * 50073 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50074 : ∃ j : ℕ, j ^ 4 < (4 * 50074) ^ 3 ∧ (4 * 50074 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50075 : ∃ j : ℕ, j ^ 4 < (4 * 50075) ^ 3 ∧ (4 * 50075 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50076 : ∃ j : ℕ, j ^ 4 < (4 * 50076) ^ 3 ∧ (4 * 50076 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_50077 : ∃ j : ℕ, j ^ 4 < (4 * 50077) ^ 3 ∧ (4 * 50077 * (j + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_50078 : ∃ j : ℕ, j ^ 4 < (4 * 50078) ^ 3 ∧ (4 * 50078 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50079 : ∃ j : ℕ, j ^ 4 < (4 * 50079) ^ 3 ∧ (4 * 50079 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50080 : ∃ j : ℕ, j ^ 4 < (4 * 50080) ^ 3 ∧ (4 * 50080 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50081 : ∃ j : ℕ, j ^ 4 < (4 * 50081) ^ 3 ∧ (4 * 50081 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50082 : ∃ j : ℕ, j ^ 4 < (4 * 50082) ^ 3 ∧ (4 * 50082 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50083 : ∃ j : ℕ, j ^ 4 < (4 * 50083) ^ 3 ∧ (4 * 50083 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_50084 : ∃ j : ℕ, j ^ 4 < (4 * 50084) ^ 3 ∧ (4 * 50084 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50085 : ∃ j : ℕ, j ^ 4 < (4 * 50085) ^ 3 ∧ (4 * 50085 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50086 : ∃ j : ℕ, j ^ 4 < (4 * 50086) ^ 3 ∧ (4 * 50086 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_50087 : ∃ j : ℕ, j ^ 4 < (4 * 50087) ^ 3 ∧ (4 * 50087 * (j + 1) + 1).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_50088 : ∃ j : ℕ, j ^ 4 < (4 * 50088) ^ 3 ∧ (4 * 50088 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_50089 : ∃ j : ℕ, j ^ 4 < (4 * 50089) ^ 3 ∧ (4 * 50089 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50090 : ∃ j : ℕ, j ^ 4 < (4 * 50090) ^ 3 ∧ (4 * 50090 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50091 : ∃ j : ℕ, j ^ 4 < (4 * 50091) ^ 3 ∧ (4 * 50091 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50092 : ∃ j : ℕ, j ^ 4 < (4 * 50092) ^ 3 ∧ (4 * 50092 * (j + 1) + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_50093 : ∃ j : ℕ, j ^ 4 < (4 * 50093) ^ 3 ∧ (4 * 50093 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_50094 : ∃ j : ℕ, j ^ 4 < (4 * 50094) ^ 3 ∧ (4 * 50094 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50095 : ∃ j : ℕ, j ^ 4 < (4 * 50095) ^ 3 ∧ (4 * 50095 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50096 : ∃ j : ℕ, j ^ 4 < (4 * 50096) ^ 3 ∧ (4 * 50096 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_50097 : ∃ j : ℕ, j ^ 4 < (4 * 50097) ^ 3 ∧ (4 * 50097 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50098 : ∃ j : ℕ, j ^ 4 < (4 * 50098) ^ 3 ∧ (4 * 50098 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_50099 : ∃ j : ℕ, j ^ 4 < (4 * 50099) ^ 3 ∧ (4 * 50099 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50100 : ∃ j : ℕ, j ^ 4 < (4 * 50100) ^ 3 ∧ (4 * 50100 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50101 : ∃ j : ℕ, j ^ 4 < (4 * 50101) ^ 3 ∧ (4 * 50101 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_50102 : ∃ j : ℕ, j ^ 4 < (4 * 50102) ^ 3 ∧ (4 * 50102 * (j + 1) + 1).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_50103 : ∃ j : ℕ, j ^ 4 < (4 * 50103) ^ 3 ∧ (4 * 50103 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50104 : ∃ j : ℕ, j ^ 4 < (4 * 50104) ^ 3 ∧ (4 * 50104 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50105 : ∃ j : ℕ, j ^ 4 < (4 * 50105) ^ 3 ∧ (4 * 50105 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50106 : ∃ j : ℕ, j ^ 4 < (4 * 50106) ^ 3 ∧ (4 * 50106 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50107 : ∃ j : ℕ, j ^ 4 < (4 * 50107) ^ 3 ∧ (4 * 50107 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50108 : ∃ j : ℕ, j ^ 4 < (4 * 50108) ^ 3 ∧ (4 * 50108 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50109 : ∃ j : ℕ, j ^ 4 < (4 * 50109) ^ 3 ∧ (4 * 50109 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50110 : ∃ j : ℕ, j ^ 4 < (4 * 50110) ^ 3 ∧ (4 * 50110 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_50111 : ∃ j : ℕ, j ^ 4 < (4 * 50111) ^ 3 ∧ (4 * 50111 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50112 : ∃ j : ℕ, j ^ 4 < (4 * 50112) ^ 3 ∧ (4 * 50112 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50113 : ∃ j : ℕ, j ^ 4 < (4 * 50113) ^ 3 ∧ (4 * 50113 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_50114 : ∃ j : ℕ, j ^ 4 < (4 * 50114) ^ 3 ∧ (4 * 50114 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_50115 : ∃ j : ℕ, j ^ 4 < (4 * 50115) ^ 3 ∧ (4 * 50115 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50116 : ∃ j : ℕ, j ^ 4 < (4 * 50116) ^ 3 ∧ (4 * 50116 * (j + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_50117 : ∃ j : ℕ, j ^ 4 < (4 * 50117) ^ 3 ∧ (4 * 50117 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50118 : ∃ j : ℕ, j ^ 4 < (4 * 50118) ^ 3 ∧ (4 * 50118 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50119 : ∃ j : ℕ, j ^ 4 < (4 * 50119) ^ 3 ∧ (4 * 50119 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50120 : ∃ j : ℕ, j ^ 4 < (4 * 50120) ^ 3 ∧ (4 * 50120 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50121 : ∃ j : ℕ, j ^ 4 < (4 * 50121) ^ 3 ∧ (4 * 50121 * (j + 1) + 1).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_50122 : ∃ j : ℕ, j ^ 4 < (4 * 50122) ^ 3 ∧ (4 * 50122 * (j + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_50123 : ∃ j : ℕ, j ^ 4 < (4 * 50123) ^ 3 ∧ (4 * 50123 * (j + 1) + 1).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_50124 : ∃ j : ℕ, j ^ 4 < (4 * 50124) ^ 3 ∧ (4 * 50124 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50125 : ∃ j : ℕ, j ^ 4 < (4 * 50125) ^ 3 ∧ (4 * 50125 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_50126 : ∃ j : ℕ, j ^ 4 < (4 * 50126) ^ 3 ∧ (4 * 50126 * (j + 1) + 1).Prime :=
  ⟨16, by norm_num, by norm_num⟩
private theorem exists_50127 : ∃ j : ℕ, j ^ 4 < (4 * 50127) ^ 3 ∧ (4 * 50127 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50128 : ∃ j : ℕ, j ^ 4 < (4 * 50128) ^ 3 ∧ (4 * 50128 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50129 : ∃ j : ℕ, j ^ 4 < (4 * 50129) ^ 3 ∧ (4 * 50129 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_50130 : ∃ j : ℕ, j ^ 4 < (4 * 50130) ^ 3 ∧ (4 * 50130 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50131 : ∃ j : ℕ, j ^ 4 < (4 * 50131) ^ 3 ∧ (4 * 50131 * (j + 1) + 1).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_50132 : ∃ j : ℕ, j ^ 4 < (4 * 50132) ^ 3 ∧ (4 * 50132 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50133 : ∃ j : ℕ, j ^ 4 < (4 * 50133) ^ 3 ∧ (4 * 50133 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_50134 : ∃ j : ℕ, j ^ 4 < (4 * 50134) ^ 3 ∧ (4 * 50134 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50135 : ∃ j : ℕ, j ^ 4 < (4 * 50135) ^ 3 ∧ (4 * 50135 * (j + 1) + 1).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_50136 : ∃ j : ℕ, j ^ 4 < (4 * 50136) ^ 3 ∧ (4 * 50136 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_50137 : ∃ j : ℕ, j ^ 4 < (4 * 50137) ^ 3 ∧ (4 * 50137 * (j + 1) + 1).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_50138 : ∃ j : ℕ, j ^ 4 < (4 * 50138) ^ 3 ∧ (4 * 50138 * (j + 1) + 1).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_50139 : ∃ j : ℕ, j ^ 4 < (4 * 50139) ^ 3 ∧ (4 * 50139 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50140 : ∃ j : ℕ, j ^ 4 < (4 * 50140) ^ 3 ∧ (4 * 50140 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50141 : ∃ j : ℕ, j ^ 4 < (4 * 50141) ^ 3 ∧ (4 * 50141 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_50142 : ∃ j : ℕ, j ^ 4 < (4 * 50142) ^ 3 ∧ (4 * 50142 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50143 : ∃ j : ℕ, j ^ 4 < (4 * 50143) ^ 3 ∧ (4 * 50143 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50144 : ∃ j : ℕ, j ^ 4 < (4 * 50144) ^ 3 ∧ (4 * 50144 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_50145 : ∃ j : ℕ, j ^ 4 < (4 * 50145) ^ 3 ∧ (4 * 50145 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_50146 : ∃ j : ℕ, j ^ 4 < (4 * 50146) ^ 3 ∧ (4 * 50146 * (j + 1) + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_50147 : ∃ j : ℕ, j ^ 4 < (4 * 50147) ^ 3 ∧ (4 * 50147 * (j + 1) + 1).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_50148 : ∃ j : ℕ, j ^ 4 < (4 * 50148) ^ 3 ∧ (4 * 50148 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_50149 : ∃ j : ℕ, j ^ 4 < (4 * 50149) ^ 3 ∧ (4 * 50149 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_50150 : ∃ j : ℕ, j ^ 4 < (4 * 50150) ^ 3 ∧ (4 * 50150 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_block_50001_50020 (m : ℕ) (hlo : 50001 ≤ m) (hhi : m ≤ 50020) :
    ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_50001
  · exact exists_50002
  · exact exists_50003
  · exact exists_50004
  · exact exists_50005
  · exact exists_50006
  · exact exists_50007
  · exact exists_50008
  · exact exists_50009
  · exact exists_50010
  · exact exists_50011
  · exact exists_50012
  · exact exists_50013
  · exact exists_50014
  · exact exists_50015
  · exact exists_50016
  · exact exists_50017
  · exact exists_50018
  · exact exists_50019
  · exact exists_50020
private theorem exists_block_50021_50040 (m : ℕ) (hlo : 50021 ≤ m) (hhi : m ≤ 50040) :
    ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_50021
  · exact exists_50022
  · exact exists_50023
  · exact exists_50024
  · exact exists_50025
  · exact exists_50026
  · exact exists_50027
  · exact exists_50028
  · exact exists_50029
  · exact exists_50030
  · exact exists_50031
  · exact exists_50032
  · exact exists_50033
  · exact exists_50034
  · exact exists_50035
  · exact exists_50036
  · exact exists_50037
  · exact exists_50038
  · exact exists_50039
  · exact exists_50040
private theorem exists_block_50041_50060 (m : ℕ) (hlo : 50041 ≤ m) (hhi : m ≤ 50060) :
    ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_50041
  · exact exists_50042
  · exact exists_50043
  · exact exists_50044
  · exact exists_50045
  · exact exists_50046
  · exact exists_50047
  · exact exists_50048
  · exact exists_50049
  · exact exists_50050
  · exact exists_50051
  · exact exists_50052
  · exact exists_50053
  · exact exists_50054
  · exact exists_50055
  · exact exists_50056
  · exact exists_50057
  · exact exists_50058
  · exact exists_50059
  · exact exists_50060
private theorem exists_block_50061_50080 (m : ℕ) (hlo : 50061 ≤ m) (hhi : m ≤ 50080) :
    ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_50061
  · exact exists_50062
  · exact exists_50063
  · exact exists_50064
  · exact exists_50065
  · exact exists_50066
  · exact exists_50067
  · exact exists_50068
  · exact exists_50069
  · exact exists_50070
  · exact exists_50071
  · exact exists_50072
  · exact exists_50073
  · exact exists_50074
  · exact exists_50075
  · exact exists_50076
  · exact exists_50077
  · exact exists_50078
  · exact exists_50079
  · exact exists_50080
private theorem exists_block_50081_50100 (m : ℕ) (hlo : 50081 ≤ m) (hhi : m ≤ 50100) :
    ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_50081
  · exact exists_50082
  · exact exists_50083
  · exact exists_50084
  · exact exists_50085
  · exact exists_50086
  · exact exists_50087
  · exact exists_50088
  · exact exists_50089
  · exact exists_50090
  · exact exists_50091
  · exact exists_50092
  · exact exists_50093
  · exact exists_50094
  · exact exists_50095
  · exact exists_50096
  · exact exists_50097
  · exact exists_50098
  · exact exists_50099
  · exact exists_50100
private theorem exists_block_50101_50120 (m : ℕ) (hlo : 50101 ≤ m) (hhi : m ≤ 50120) :
    ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_50101
  · exact exists_50102
  · exact exists_50103
  · exact exists_50104
  · exact exists_50105
  · exact exists_50106
  · exact exists_50107
  · exact exists_50108
  · exact exists_50109
  · exact exists_50110
  · exact exists_50111
  · exact exists_50112
  · exact exists_50113
  · exact exists_50114
  · exact exists_50115
  · exact exists_50116
  · exact exists_50117
  · exact exists_50118
  · exact exists_50119
  · exact exists_50120
private theorem exists_block_50121_50140 (m : ℕ) (hlo : 50121 ≤ m) (hhi : m ≤ 50140) :
    ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_50121
  · exact exists_50122
  · exact exists_50123
  · exact exists_50124
  · exact exists_50125
  · exact exists_50126
  · exact exists_50127
  · exact exists_50128
  · exact exists_50129
  · exact exists_50130
  · exact exists_50131
  · exact exists_50132
  · exact exists_50133
  · exact exists_50134
  · exact exists_50135
  · exact exists_50136
  · exact exists_50137
  · exact exists_50138
  · exact exists_50139
  · exact exists_50140
private theorem exists_block_50141_50150 (m : ℕ) (hlo : 50141 ≤ m) (hhi : m ≤ 50150) :
    ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_50141
  · exact exists_50142
  · exact exists_50143
  · exact exists_50144
  · exact exists_50145
  · exact exists_50146
  · exact exists_50147
  · exact exists_50148
  · exact exists_50149
  · exact exists_50150

private theorem exists_of_range (m : ℕ) (hn : 50000 < m) (hN : m ≤ 50150) :
    ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime := by
  rcases Nat.lt_or_ge m 50021 with h50021 | h50021
  · exact exists_block_50001_50020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h50021)
  rcases Nat.lt_or_ge m 50041 with h50041 | h50041
  · exact exists_block_50021_50040 m h50021 (Nat.lt_succ_iff.mp h50041)
  rcases Nat.lt_or_ge m 50061 with h50061 | h50061
  · exact exists_block_50041_50060 m h50041 (Nat.lt_succ_iff.mp h50061)
  rcases Nat.lt_or_ge m 50081 with h50081 | h50081
  · exact exists_block_50061_50080 m h50061 (Nat.lt_succ_iff.mp h50081)
  rcases Nat.lt_or_ge m 50101 with h50101 | h50101
  · exact exists_block_50081_50100 m h50081 (Nat.lt_succ_iff.mp h50101)
  rcases Nat.lt_or_ge m 50121 with h50121 | h50121
  · exact exists_block_50101_50120 m h50101 (Nat.lt_succ_iff.mp h50121)
  rcases Nat.lt_or_ge m 50141 with h50141 | h50141
  · exact exists_block_50121_50140 m h50121 (Nat.lt_succ_iff.mp h50141)
  exact exists_block_50141_50150 m h50141 hN

def H1 : Prop :=
  ∀ m : ℕ, 50000 < m → m ≤ 50150 → ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 50150 < m → ∃ j : ℕ, j ^ 4 < (4 * m) ^ 3 ∧ (4 * m * (j + 1) + 1).Prime

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1.H3 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 50150 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1_H3_R1
