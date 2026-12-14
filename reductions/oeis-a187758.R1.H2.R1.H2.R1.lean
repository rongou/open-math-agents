import OMAReductions.R_oeis_a187758_R1_H2_R1
import Mathlib

/-
  Every n with 1154 < n ≤ 1304 is x + y with 2x ± 3, 6y + 1 and 6y + 5 prime.
  The leftover is every n > 1304.
-/

namespace OMA.R_oeis_a187758_R1_H2_R1_H2_R1

private theorem exists_1155 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1155 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1156 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1157 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1158 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1159 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1160 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1161 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1162 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1163 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1164 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1165 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1166 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1167 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨295, 872, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1168 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1169 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1170 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1171 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1172 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨35, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1173 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1174 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1175 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1176 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1177 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1178 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1179 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1180 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1181 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1182 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨175, 1007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1183 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1184 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨88, 1096, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1185 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨178, 1007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1186 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1187 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨50, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1188 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1189 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨28, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1190 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1191 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1192 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨55, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1193 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1194 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨28, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1195 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1196 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨35, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1197 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨280, 917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1198 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1199 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1200 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨167, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1201 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨28, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1202 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨80, 1122, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1203 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1204 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1205 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1206 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1207 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨85, 1122, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1208 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1209 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1210 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨88, 1122, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1211 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1212 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1213 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1214 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1215 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1216 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨43, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1217 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1218 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1219 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨53, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1220 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1221 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1222 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨85, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1223 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1224 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1225 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1226 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1227 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1228 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨55, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1229 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1230 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨223, 1007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1231 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨80, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1232 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1233 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1234 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨97, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1235 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨28, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1236 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨35, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1237 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨115, 1122, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1238 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1239 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1240 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨67, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1241 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨80, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1242 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨35, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1243 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1244 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨43, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1245 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1246 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨80, 1166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1247 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨305, 942, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1248 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨97, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1249 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨88, 1161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1250 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1251 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1252 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨115, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1253 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1254 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1255 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨118, 1137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1256 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1257 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨50, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1258 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨85, 1173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1259 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨13, 1246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1260 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1261 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1262 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨55, 1207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1263 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1264 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1265 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨127, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1266 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1262, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1267 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1262, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1268 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨22, 1246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1269 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1262, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1270 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1262, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1271 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1272 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1273 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1274 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1275 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1276 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1277 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1278 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1279 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1262, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1280 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1281 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1282 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1283 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1284 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1285 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1286 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1287 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1288 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1289 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1290 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1291 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1292 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1293 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 1283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1294 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1295 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1296 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1292, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1297 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1292, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1298 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1299 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 1292, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1300 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨8, 1292, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1301 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨20, 1281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1302 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨4, 1298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1303 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 1298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 1304 ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 1287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1155_1174 (n : ℕ) (hlo : 1155 ≤ n) (hhi : n ≤ 1174) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
private theorem exists_block_1175_1194 (n : ℕ) (hlo : 1175 ≤ n) (hhi : n ≤ 1194) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1175
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
private theorem exists_block_1195_1214 (n : ℕ) (hlo : 1195 ≤ n) (hhi : n ≤ 1214) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
private theorem exists_block_1215_1234 (n : ℕ) (hlo : 1215 ≤ n) (hhi : n ≤ 1234) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
private theorem exists_block_1235_1254 (n : ℕ) (hlo : 1235 ≤ n) (hhi : n ≤ 1254) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
private theorem exists_block_1255_1274 (n : ℕ) (hlo : 1255 ≤ n) (hhi : n ≤ 1274) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
private theorem exists_block_1275_1294 (n : ℕ) (hlo : 1275 ≤ n) (hhi : n ≤ 1294) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1275
  · exact exists_1276
  · exact exists_1277
  · exact exists_1278
  · exact exists_1279
  · exact exists_1280
  · exact exists_1281
  · exact exists_1282
  · exact exists_1283
  · exact exists_1284
  · exact exists_1285
  · exact exists_1286
  · exact exists_1287
  · exact exists_1288
  · exact exists_1289
  · exact exists_1290
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
private theorem exists_block_1295_1304 (n : ℕ) (hlo : 1295 ≤ n) (hhi : n ≤ 1304) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304

private theorem exists_of_range (n : ℕ) (hn : 1154 < n) (hN : n ≤ 1304) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 1175 with h1175 | h1175
  · exact exists_block_1155_1174 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1175)
  rcases Nat.lt_or_ge n 1195 with h1195 | h1195
  · exact exists_block_1175_1194 n h1175 (Nat.lt_succ_iff.mp h1195)
  rcases Nat.lt_or_ge n 1215 with h1215 | h1215
  · exact exists_block_1195_1214 n h1195 (Nat.lt_succ_iff.mp h1215)
  rcases Nat.lt_or_ge n 1235 with h1235 | h1235
  · exact exists_block_1215_1234 n h1215 (Nat.lt_succ_iff.mp h1235)
  rcases Nat.lt_or_ge n 1255 with h1255 | h1255
  · exact exists_block_1235_1254 n h1235 (Nat.lt_succ_iff.mp h1255)
  rcases Nat.lt_or_ge n 1275 with h1275 | h1275
  · exact exists_block_1255_1274 n h1255 (Nat.lt_succ_iff.mp h1275)
  rcases Nat.lt_or_ge n 1295 with h1295 | h1295
  · exact exists_block_1275_1294 n h1275 (Nat.lt_succ_iff.mp h1295)
  exact exists_block_1295_1304 n h1295 hN

def H1 : Prop :=
  ∀ n : ℕ, 1154 < n → n ≤ 1304 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1304 < n → 4 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (2 * x - 3).Prime ∧ (2 * x + 3).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a187758_R1_H2_R1.H2 := by
  intro h1 h2 n h4 hl
  rcases Nat.lt_or_ge 1304 n with h | h
  · exact h2 n h h4
  · exact h1 n hl h

end OMA.R_oeis_a187758_R1_H2_R1_H2_R1
